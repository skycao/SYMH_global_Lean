/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.MeasurableDeterministicPair
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLocallyClosed

/-! # Borel graph of the deterministic pair -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal TensorProduct Topology

namespace YangMillsGlobal

local notation "UnitTimes" => Ioc (0 : ℝ) 1
local notation "Lift" => ℝ × (Fin 2 → ℝ)
local notation "SlabPath(" E ")" => C(UnitTimes × Torus2, E)
local notation "Physical" => deterministicPairPhysicalPath_internal

/-- Internal (#100; H7 deterministic pair). The horizon of the normalized slab. -/
private def pairGraphOneTime : UnitTimes := ⟨1, zero_lt_one, le_rfl⟩

local notation "OneTime" => pairGraphOneTime

/-- Internal (#100; H7 deterministic pair). The fixed positive normalized interval
is locally compact. -/
private local instance pairGraphUnitTimesLocallyCompact : LocallyCompactSpace UnitTimes :=
  isLocallyClosed_Ioc.locallyCompactSpace

/-- Internal (#100; H7 deterministic pair). One-form values over a finite-dimensional
space are finite-dimensional. -/
private local instance pairGraphFiniteOneForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : FiniteDimensional ℝ (OneFormVal E) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → E)).symm

/-- Internal (#100; H7 deterministic pair). An observable has Borel sample
evaluations and is smooth throughout the normalized positive slab. -/
private structure PairObservable (P E : Type*) [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : P → ℝ → Torus2 → E
  measurableAt : ∀ s ∈ UnitTimes, ∀ x, Measurable[_, borel E] fun p => field p s x
  smooth : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => field p z.1 (torusProj z.2))
    (UnitTimes ×ˢ univ)

namespace PairObservable

variable {P E F G : Type*} [mP : MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Internal (#100; H7 deterministic pair). Each measurable smooth path gives a
sample observable. -/
private noncomputable def ofPath [SecondCountableTopology E] [mE : MeasurableSpace E]
    [BorelSpace E] (u : P → SlabPath(E)) (hu : Measurable u)
    (hs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => Physical OneTime (u p) z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) : PairObservable P E where
  field p := Physical OneTime (u p)
  measurableAt s h x := by
    rw [← BorelSpace.measurable_eq (α := E)]
    simpa only [deterministicPairPhysicalPath_internal, pairGraphOneTime, Subtype.coe_mk,
      div_one, dite_eq_left h, Function.comp_def]
      using (ContinuousMap.measurable_eval (⟨s, h⟩, x)).comp hu
  smooth := hs

/-- Internal (#100; H7 deterministic pair). Smooth postcomposition preserves
measurable evaluations and positive-slab regularity. -/
private def map (u : PairObservable P E) (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    PairObservable P F where
  field p t x := f (u.field p t x)
  measurableAt t ht x := hf.continuous.borel_measurable.comp (u.measurableAt t ht x)
  smooth p := hf.comp_contDiffOn (u.smooth p)

/-- Internal (#100; H7 deterministic pair). A smooth binary operation preserves
the two observable properties. -/
private def map₂ [SecondCountableTopology E] [SecondCountableTopology F]
    (u : PairObservable P E) (v : PairObservable P F) (f : E → F → G)
    (hf : ContDiff ℝ (⊤ : ℕ∞) fun z : E × F => f z.1 z.2) : PairObservable P G where
  field p t x := f (u.field p t x) (v.field p t x)
  measurableAt t ht x := by
    have hB : borel (E × F) = (borel E).prod (borel F) := by
      borelize E F
      exact (BorelSpace.measurable_eq (α := E × F)).symm
    exact (hB ▸ hf.continuous.borel_measurable).comp
      ((u.measurableAt t ht x).prodMk (v.measurableAt t ht x))
  smooth p := hf.comp_contDiffOn ((u.smooth p).prodMk (v.smooth p))

/-- Internal (#100; H7 deterministic pair). The finite sum of observables is an
observable. -/
private def sum [SecondCountableTopology E] (u : Fin 2 → PairObservable P E) :
    PairObservable P E where
  field p t x := ∑ j, (u j).field p t x
  measurableAt t ht x := by
    borelize E
    exact Finset.measurable_sum _ fun j _ => (u j).measurableAt t ht x
  smooth p := ContDiffOn.sum fun j _ => (u j).smooth p

/-- Internal (#100; H7 deterministic pair). A pair of scalar components gives a
one-form observable in the prescribed ℓ² norm. -/
private def oneForm [SecondCountableTopology E] (u : Fin 2 → PairObservable P E) :
    PairObservable P (OneFormVal E) where
  field p t x := WithLp.toLp 2 fun j => (u j).field p t x
  measurableAt t ht x := by
    borelize E (OneFormVal E)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).measurable.comp
      (Measurable.of_eval fun j => (u j).measurableAt t ht x)
  smooth p := contDiffOn_piLp' 2 fun j => (u j).smooth p

/-- Internal (#100; H7 deterministic pair). Spatial differentiation preserves
observable properties by within-slab calculus and measurable spatial slopes. -/
private noncomputable def spatialPartial [SecondCountableTopology E]
    (u : PairObservable P E) (j : Fin 2) : PairObservable P E where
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

/-- Internal (#100; H7 deterministic pair). Addition of smooth observable fields. -/
private def add [SecondCountableTopology E] (u v : PairObservable P E) : PairObservable P E :=
  u.map₂ v (· + ·) (contDiff_fst.add contDiff_snd)

/-- Internal (#100; H7 deterministic pair). Subtraction of smooth observable fields. -/
private def sub [SecondCountableTopology E] (u v : PairObservable P E) : PairObservable P E :=
  u.map₂ v (· - ·) (contDiff_fst.sub contDiff_snd)

/-- Internal (#100; H7 deterministic pair). Fixed scalar multiplication of a smooth observable. -/
private def scale (u : PairObservable P E) (a : ℝ) : PairObservable P E :=
  u.map (a • ·) (contDiff_const.smul contDiff_id)

/-- Internal (#100; H7 deterministic pair). One component of a one-form observable. -/
private noncomputable def component (u : PairObservable P (OneFormVal E)) (j : Fin 2) :
    PairObservable P E :=
  u.map (· j) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff

/-- Internal (#100; H7 deterministic pair). A bilinear map applied to two finite-dimensional
observable fields gives another observable. -/
private noncomputable def bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : PairObservable P E) (v : PairObservable P F) (a : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    PairObservable P G := by
  have : SecondCountableTopology E := inferInstance
  have : SecondCountableTopology F := inferInstance
  exact u.map₂ v (fun e f => a e f)
    ((a.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd)

/-- Internal (#100; H7 deterministic pair). Covariant differentiation on observables
uses the actual connection and action. -/
private noncomputable def covariant {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] (a : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : PairObservable P (OneFormVal 𝔤)) (j : Fin 2) (u : PairObservable P E) :
    PairObservable P E := by
  have : SecondCountableTopology E := inferInstance
  exact (u.spatialPartial j).add ((B.component j).bilinear u a)

/-- Internal (#100; H7 deterministic pair). Ordered covariant derivative words of
observables supply the fields used in the continuity norms. -/
private noncomputable def covariantWord {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] (a : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : PairObservable P (OneFormVal 𝔤)) (u : PairObservable P E) :
    List (Fin 2) → PairObservable P E
  | [] => u
  | j :: w => covariant a B j (covariantWord a B u w)

/-- Internal (#100; H7 deterministic pair). The observable for an ordered word
evaluates to the frozen covariant derivative. -/
private theorem covariantWord_field {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]
    (a : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : PairObservable P (OneFormVal 𝔤)) (u : PairObservable P E)
    (w : List (Fin 2)) (p : P) (t : ℝ) :
    (covariantWord a B u w).field p t =
      covariantDerivativeWord a (B.field p t) (u.field p t) w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change covD a (B.field p t) j ((covariantWord a B u w).field p t) = _
    rw [ih, covariantDerivativeWord]

end PairObservable

section Equations

variable {P : Type*} [MeasurableSpace P] {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 deterministic pair). Observable for the component of background
curvature in two chosen directions. -/
private noncomputable def pairGraphCurvature (S : YMHSetting n 𝔤 V)
    (B : PairObservable P Conn) (i j : Fin 2) : PairObservable P 𝔤 := by
  have : SecondCountableTopology 𝔤 := inferInstance
  exact (((B.component j).spatialPartial i).sub ((B.component i).spatialPartial j)).add
    ((B.component i).bilinear (B.component j) S.bracket)

/-- Internal (#100; H7 deterministic pair). Observable for the negative curvature
divergence in the Yang–Mills equation. -/
private noncomputable def pairGraphYMRhs (S : YMHSetting n 𝔤 V)
    (B : PairObservable P Conn) : PairObservable P Conn := by
  have : SecondCountableTopology 𝔤 := inferInstance
  exact (PairObservable.oneForm fun i => (PairObservable.sum fun j =>
    PairObservable.covariant S.bracket B j (pairGraphCurvature S B j i)).map Neg.neg
      contDiff_neg).map Neg.neg contDiff_neg

/-- Internal (#100; H7 deterministic pair). Observable for the full connection
velocity in the frozen deterministic system. -/
private noncomputable def pairGraphConnectionRhs (S : YMHSetting n 𝔤 V)
    (B C : PairObservable P Conn) (H : PairObservable P V) : PairObservable P Conn := by
  have : SecondCountableTopology 𝔤 := inferInstance
  have : SecondCountableTopology Conn := inferInstance
  let D := PairObservable.covariant S.bracket B
  let Lap := PairObservable.oneForm fun i => PairObservable.sum fun j => D j (D j (C.component i))
  let Curv := PairObservable.oneForm fun i => PairObservable.sum fun j =>
    (pairGraphCurvature S B i j).bilinear (C.component j) S.bracket
  let Deturck := PairObservable.oneForm fun i => PairObservable.sum fun j =>
    ((((C.component j).bilinear (D j (C.component i)) S.bracket).scale 2).sub
      ((C.component j).bilinear (D i (C.component j)) S.bracket)).add
      ((C.component j).bilinear ((C.component j).bilinear (C.component i) S.bracket) S.bracket)
  let Current := PairObservable.oneForm fun i => H.bilinear
    (PairObservable.covariant (higgsAct S) (B.add C) i H)
    ((TensorProduct.mk ℝ V V).compr₂ (bil S))
  exact (Lap.add (Curv.scale 2)).add (Deturck.add Current)

/-- Internal (#100; H7 deterministic pair). Observable for the full Higgs velocity
in the frozen deterministic system. -/
private noncomputable def pairGraphHiggsRhs (S : YMHSetting n 𝔤 V)
    (B C : PairObservable P Conn) (H : PairObservable P V) : PairObservable P V := by
  have : SecondCountableTopology 𝔤 := inferInstance
  have : SecondCountableTopology Conn := inferInstance
  have : SecondCountableTopology V := inferInstance
  let D := PairObservable.covariant (higgsAct S) (B.add C)
  let Lap := PairObservable.sum fun j => D j (D j H)
  let Div := PairObservable.sum fun j => PairObservable.covariant S.bracket B j (C.component j)
  let Cube := H.map higgsCube ((contDiff_norm_sq ℝ).smul contDiff_id)
  exact (Lap.sub (Div.bilinear H (higgsAct S))).sub Cube

end Equations

/-- Internal (#100; H7 deterministic pair). Rescaling a reconstructed physical
slice gives the normalized slice, including the zero extension. -/
private theorem pairGraph_physicalScale {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (u : SlabPath(E)) (s : ℝ) :
    Physical T u ((T : ℝ) * s) = Physical OneTime u s := by
  funext x
  simp only [deterministicPairPhysicalPath_internal, pairGraphOneTime, div_one,
    mul_div_cancel_left₀ _ T.2.1.ne']

section TimeEquation

variable {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "InteriorTimes" => Ioo (0 : ℝ) 1

/-- Internal (#100; H7 deterministic pair). The first lifted derivative in the time
direction agrees with the actual time derivative at interior points. -/
private theorem pairGraph_hasTimeDeriv (u : PairObservable P E) (p : P) (z : Lift)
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

/-- Internal (#100; H7 deterministic pair). The time derivative of an observable
has measurable evaluations at each interior point. -/
private theorem pairGraph_measurable_timeDeriv [SecondCountableTopology E]
    (u : PairObservable P E) (z : Lift) (hz : z.1 ∈ InteriorTimes) :
    Measurable[_, borel E] fun p => deriv (fun s => u.field p s (torusProj z.2)) z.1 := by
  borelize E
  let v (p : P) (r : ℝ) := if z.1 + r ∈ UnitTimes then u.field p (z.1 + r) (torusProj z.2) else 0
  have hvm (r : ℝ) : Measurable fun p => v p r := by
    by_cases hr : z.1 + r ∈ UnitTimes
    · simpa only [v, ite_eq_left hr] using u.measurableAt _ hr _
    · simpa only [v, ite_eq_right hr] using (measurable_const (a := (0 : E)))
  have hvd (p : P) : HasDerivAt (v p) (deriv (fun s => u.field p s (torusProj z.2)) z.1) 0 := by
    have hd := pairGraph_hasTimeDeriv u p z hz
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

/-- Internal (#100; H7 deterministic pair). A time equation on the normalized slab
can be checked on a fixed countable dense subset of its lifted interior. -/
private theorem pairGraph_measurableSetEquation [SecondCountableTopology E]
    (T : P → ℝ) (hT : Measurable T) (u R : PairObservable P E) :
    MeasurableSet {p | ∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun r => u.field p r x) (T p • R.field p s x) s} := by
  borelize E
  let D := InteriorTimes ×ˢ (univ : Set (Fin 2 → ℝ))
  choose Q hQc hQU hQd using TopologicalSpace.exists_countable_dense_subset D
  let A (p : P) (z : Lift) := deriv (fun r => u.field p r (torusProj z.2)) z.1
  let F (p : P) (z : Lift) := T p • R.field p z.1 (torusProj z.2)
  have hA (p : P) : ContinuousOn (A p) D := by
    have hu : UniqueDiffOn ℝ (UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ))) :=
      (uniqueDiffOn_Ioc 0 1).prod uniqueDiffOn_univ
    have hd := ((u.smooth p).fderivWithin (m := 0) hu (by simp)).continuousOn
    have h := (ContinuousLinearMap.apply ℝ E ((1, 0) : Lift)).continuous.comp_continuousOn hd
    exact (h.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)).congr fun z hz =>
      (pairGraph_hasTimeDeriv u p z hz.1).deriv
  have hF (p : P) : ContinuousOn (F p) D :=
    (continuousOn_const.smul (R.smooth p).continuousOn).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  rw [show {p | ∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun r => u.field p r x) (T p • R.field p s x) s} =
      {p | EqOn (A p) (F p) Q} from ?_]
  · simp only [EqOn, Set.ofPred_forall]
    exact MeasurableSet.biInter hQc fun z hz => measurableSet_eq_fun
      (pairGraph_measurable_timeDeriv u z (hQU hz).1)
      (hT.smul (R.measurableAt z.1 (Ioo_subset_Ioc_self (hQU hz).1) _))
  · ext p
    constructor
    · intro hp z hz
      exact (hp z.1 (hQU hz).1 (torusProj z.2)).deriv
    · intro hp s hs x
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have he := hp.of_subset_closure (hA p) (hF p) hQU hQd
        (show (s, y) ∈ D from ⟨hs, mem_univ _⟩)
      change deriv (fun r => u.field p r (torusProj y)) s = T p • R.field p s (torusProj y) at he
      rw [← he]
      exact (pairGraph_hasTimeDeriv u p (s, y) hs).differentiableAt.hasDerivAt

/-- Internal (#100; H7 deterministic pair). Time rescaling transfers precisely the
interior classical equation with the factor given by the physical cap. -/
private theorem pairGraph_physicalEquation_iff (T : UnitTimes) (u : SlabPath(E))
    (R r : ℝ → Torus2 → E) (hR : ∀ s ∈ InteriorTimes, R ((T : ℝ) * s) = r s) :
    (∀ t ∈ interior (Ioc 0 (T : ℝ)), ∀ x : Torus2,
      HasDerivAt (fun t => Physical T u t x) (R t x) t) ↔
    (∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun s => Physical OneTime u s x) ((T : ℝ) • r s x) s) := by
  have hscale := pairGraph_physicalScale T u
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

section Norms

variable {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Internal (#100; H7 deterministic pair). A continuous field on a positive slab
has mixed essential supremum equal to its pointwise supremum through the cap. -/
private theorem pairGraph_mixedTop_eq_sup {T : ℝ} (hT : 0 < T) {f : ℝ → Torus2 → E}
    (hf : Continuous (fun q : Ioc 0 T × Torus2 => f q.1 q.2)) :
    eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) =
      ⨆ (s ∈ Ioc 0 T) (x : Torus2), ‖f s x‖ₑ := by
  let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  let inner (s : ℝ) := eLpNorm (f s) ⊤ volume
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) : inner s = ⨆ x : Torus2, ‖f s x‖ₑ := by
    have hc : Continuous (f s) := (F.curry ⟨s, hs⟩).continuous
    change eLpNorm (f s) ⊤ volume = _
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _))) ?_
    refine iSup_le fun x => ?_
    let c := eLpNormEssSup (f s) volume
    have heq : (fun y => min ‖f s y‖ₑ c) =ᵐ[volume] (fun y => ‖f s y‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f s)).mono fun _ hy => min_eq_left hy
    exact min_eq_left_iff.mp (congrFun
      ((Continuous.ae_eq_iff_eq volume (hc.enorm.min continuous_const) hc.enorm).mp heq) x)
  have htime : ContinuousOn inner (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_enorm.comp F.curry.continuous).congr fun s => by
      change ‖F.curry s‖ₑ = inner s
      rw [ContinuousMap.enorm_eq_iSup_enorm, hspace s s.property]
      rfl
  change eLpNorm inner ⊤ _ = _
  rw [eLpNorm_exponent_top (htime.aestronglyMeasurable measurableSet_Ioc)]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [enorm_eq_self, hspace s hs]
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  · refine iSup_le fun s => iSup_le fun hs => ?_
    rw [← hspace s hs]
    let c := eLpNormEssSup inner (volume.restrict (Ioc 0 T))
    have heq : (fun r => min (inner r) c) =ᵐ[volume.restrict (Ioc 0 T)] inner :=
      (ae_le_eLpNormEssSup (f := inner)).mono fun _ hr => min_eq_left (by simpa using hr)
    have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
      rw [interior_Ioc, closure_Ioo hT.ne]
      exact Ioc_subset_Icc_self
    exact min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq heq (htime.inf continuousOn_const) htime hd hs)

/-- Internal (#100; H7 deterministic pair). Weighted suprema of smooth observables
are measurable by testing the norm on a countable dense subset. -/
private theorem pairGraph_measurableWeightedSup [SecondCountableTopology E]
    (T : P → UnitTimes) (hT : Measurable T) (u : PairObservable P E) (a : ℝ) :
    Measurable (fun p => ⨆ z : UnitTimes × Torus2,
      ‖(((T p : ℝ) * (z.1 : ℝ)) ^ a) • u.field p z.1 z.2‖ₑ) := by
  borelize E
  let g (p : P) (z : UnitTimes × Torus2) :=
    ‖(((T p : ℝ) * (z.1 : ℝ)) ^ a) • u.field p z.1 z.2‖ₑ
  obtain ⟨Q, hQc, _, hQd⟩ :=
    TopologicalSpace.exists_countable_dense_subset (univ : Set (UnitTimes × Torus2))
  have hd : Dense Q := fun _ => hQd (mem_univ _)
  have hg (p : P) : Continuous (g p) := by
    have ht : Continuous (fun z : UnitTimes × Torus2 => (T p : ℝ) * (z.1 : ℝ)) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    have hw := ht.rpow_const (p := a) (fun z => Or.inl (mul_pos (T p).2.1 z.1.2.1).ne')
    exact (hw.smul (continuous_torusLift_slab (u.smooth p).continuousOn)).enorm
  have heq (p : P) : (⨆ z : UnitTimes × Torus2, g p z) = ⨆ z : Q, g p z := by
    refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun z => le_iSup (g p) z.val)
    have hc : IsClosed {z | g p z ≤ ⨆ q : Q, g p q} := isClosed_le (hg p) continuous_const
    exact hc.closure_subset_iff.mpr (fun q hq => le_iSup (fun q : Q => g p q) ⟨q, hq⟩) (hd z)
  change Measurable (fun p => ⨆ z, g p z)
  simp_rw [heq]
  have : Countable Q := hQc.to_subtype
  refine Measurable.iSup fun z => ?_
  have hw := ((measurable_subtype_coe.comp hT).mul_const (z.val.1 : ℝ)).pow_const a
  exact (hw.smul (u.measurableAt _ z.val.1.2 z.val.2)).enorm

/-- Internal (#100; H7 deterministic pair). The weighted pointwise supremum on
the physical slab can be evaluated with normalized time. -/
private theorem pairGraph_weightedSup_eq {T : UnitTimes} {f g : ℝ → Torus2 → E} (a : ℝ)
    (h : ∀ s ∈ UnitTimes, f ((T : ℝ) * s) = g s) :
    (⨆ (t ∈ Ioc 0 (T : ℝ)) (x : Torus2), ‖t ^ a • f t x‖ₑ) =
      ⨆ z : UnitTimes × Torus2, ‖(((T : ℝ) * (z.1 : ℝ)) ^ a) • g z.1 z.2‖ₑ := by
  refine le_antisymm (iSup₂_le fun t ht => iSup_le fun x => ?_) (iSup_le fun z => ?_)
  · let s : UnitTimes := ⟨t / (T : ℝ), div_pos ht.1 T.2.1, (div_le_one T.2.1).mpr ht.2⟩
    have he : (T : ℝ) * (s : ℝ) = t := by
      change (T : ℝ) * (t / (T : ℝ)) = t
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne']
    have hh := h s s.2
    rw [he] at hh
    simpa only [he, hh] using
      (le_iSup (fun z : UnitTimes × Torus2 => ‖(((T : ℝ) * (z.1 : ℝ)) ^ a) • g z.1 z.2‖ₑ)
        (s, x))
  · have ht : (T : ℝ) * (z.1 : ℝ) ∈ Ioc 0 (T : ℝ) :=
      ⟨mul_pos T.2.1 z.1.2.1, mul_le_of_le_one_right T.2.1.le z.1.2.2⟩
    rw [← h z.1 z.1.2]
    exact le_iSup_of_le _ (le_iSup_of_le ht
      (le_iSup (fun x : Torus2 => ‖(((T : ℝ) * (z.1 : ℝ)) ^ a) • f ((T : ℝ) * z.1) x‖ₑ) z.2))

/-- Internal (#100; H7 deterministic pair). Physical mixed suprema agree with the
weighted observable supremum on the normalized slab. -/
private theorem pairGraph_mixedTop_normalized (T : UnitTimes) (a : ℝ) (p : P)
    (u : PairObservable P E) (f : ℝ → Torus2 → E)
    (h : ∀ s ∈ UnitTimes, f ((T : ℝ) * s) = u.field p s) :
    eLpNorm (fun t => eLpNorm (fun x => t ^ a • f t x) ⊤ volume) ⊤
        (volume.restrict (Ioc 0 (T : ℝ))) =
      ⨆ z : UnitTimes × Torus2, ‖(((T : ℝ) * (z.1 : ℝ)) ^ a) • u.field p z.1 z.2‖ₑ := by
  let s (t : Ioc 0 (T : ℝ)) : UnitTimes :=
    ⟨(t : ℝ) / (T : ℝ), div_pos t.2.1 T.2.1, (div_le_one T.2.1).mpr t.2.2⟩
  have hs : Continuous s := (continuous_subtype_val.div_const _).subtype_mk _
  have he (t : Ioc 0 (T : ℝ)) : f t = u.field p (s t) := by
    have hh := h (s t) (s t).2
    change f ((T : ℝ) * ((t : ℝ) / (T : ℝ))) = _ at hh
    rwa [← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne'] at hh
  have hc : Continuous (fun z : Ioc 0 (T : ℝ) × Torus2 => f z.1 z.2) :=
    ((continuous_torusLift_slab (u.smooth p).continuousOn).comp (hs.prodMap continuous_id)).congr
      fun z => (congrFun (he z.1) z.2).symm
  have ht := (continuous_subtype_val.comp continuous_fst :
    Continuous (fun z : Ioc 0 (T : ℝ) × Torus2 => (z.1 : ℝ))).rpow_const
      (fun z => Or.inl z.1.2.1.ne') (p := a)
  rw [pairGraph_mixedTop_eq_sup T.2.1 (ht.smul hc)]
  exact pairGraph_weightedSup_eq a h

end Norms

section ContinuityBounds

variable {P E 𝔤 : Type*} [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- Internal (#100; H7 deterministic pair). The frozen continuity norm is
measurable for smooth observable fields reconstructed at a measurable cap. -/
private theorem pairGraph_measurableContinuityNorm
    (T : P → UnitTimes) (hT : Measurable T) (a : ℝ) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : PairObservable P (OneFormVal 𝔤)) (u : PairObservable P E)
    (Bphys : P → ℝ → Torus2 → OneFormVal 𝔤) (uphys : P → ℝ → Torus2 → E)
    (hB : ∀ p s, Bphys p ((T p : ℝ) * s) = B.field p s)
    (hu : ∀ p s, uphys p ((T p : ℝ) * s) = u.field p s) :
    Measurable (fun p => deterministicContinuityNorm act (Bphys p) (T p) a (uphys p)) := by
  have : SecondCountableTopology E := inferInstance
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm
  refine Measurable.iSup fun j => ?_
  have hword (w : List (Fin 2)) : Measurable (fun p => weightedWordMixedNorm act (Bphys p) (T p)
      ⊤ ⊤ (fun t => t ^ (((j : ℕ) + a) / 2)) (uphys p) w) := by
    let U := PairObservable.covariantWord act B u w
    have hscale (p : P) (s : ℝ) (_hs : s ∈ UnitTimes) :
        covariantDerivativeWord act (Bphys p ((T p : ℝ) * s)) (uphys p ((T p : ℝ) * s)) w =
          U.field p s := by
      rw [hB, hu, PairObservable.covariantWord_field]
    unfold weightedWordMixedNorm
    have heq (p : P) := pairGraph_mixedTop_normalized (T p) (((j : ℕ) + a) / 2) p U
      (fun s => covariantDerivativeWord act (Bphys p s) (uphys p s) w) (hscale p)
    simp_rw [heq]
    exact pairGraph_measurableWeightedSup T hT U (((j : ℕ) + a) / 2)
  generalize covariantDerivativeWords (j : ℕ) = W
  induction W with
  | nil => exact measurable_const
  | cons w W ih => exact (hword w).add ih

/-- Internal (#100; H7 deterministic pair). The weighted curvature-type pointwise
suprema are measurable at the physical cap. -/
private theorem pairGraph_measurablePhysicalWeightedSup
    (T : P → UnitTimes) (hT : Measurable T) (a : ℝ) (u : PairObservable P E)
    (f : P → ℝ → Torus2 → E) (hf : ∀ p s, f p ((T p : ℝ) * s) = u.field p s) :
    Measurable (fun p => ⨆ (t ∈ Ioc 0 (T p : ℝ)) (x : Torus2),
      ENNReal.ofReal (t ^ a) * ‖f p t x‖ₑ) := by
  have : SecondCountableTopology E := inferInstance
  have heq (p : P) : (⨆ (t ∈ Ioc 0 (T p : ℝ)) (x : Torus2),
        ENNReal.ofReal (t ^ a) * ‖f p t x‖ₑ) =
      ⨆ z : UnitTimes × Torus2, ‖(((T p : ℝ) * (z.1 : ℝ)) ^ a) • u.field p z.1 z.2‖ₑ := by
    refine Eq.trans ?_ (pairGraph_weightedSup_eq a (fun s _ => hf p s))
    refine iSup_congr fun t => iSup_congr fun ht => iSup_congr fun x => ?_
    rw [enorm_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le a)]
  simp_rw [heq]
  exact pairGraph_measurableWeightedSup T hT u a

end ContinuityBounds

section GraphConditions

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 deterministic pair). The three interior equations, with
the velocities of the frozen background and deterministic system. -/
private def PairInteriorEquations (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → Conn) (H : ℝ → Torus2 → V) : Prop :=
  (∀ t ∈ interior (Ioc 0 T), ∀ x,
    HasDerivAt (fun s => B s x) (-covDivCurvature S (B t) x) t) ∧
  (∀ t ∈ interior (Ioc 0 T), ∀ x, HasDerivAt (fun s => C s x)
    (covLapCurv S S.bracket (B t) (C t) x + deterministicConnectionForce S (B t) (C t) (H t) x)
      t) ∧
  ∀ t ∈ interior (Ioc 0 T), ∀ x, HasDerivAt (fun s => H s x)
    (deterministicHiggsOperator S (B t) (C t) (H t) x - higgsCube (H t x)) t

/-- Internal (#100; H7 deterministic pair). The background curvature bounds and
the two finite-continuity conditions needed for sealed uniqueness. -/
private def PairBounds (S : YMHSetting n 𝔤 V) (κ T : ℝ)
    (B C : ℝ → Torus2 → Conn) (H : ℝ → Torus2 → V) : Prop :=
  (⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) x 0 1‖ₑ) < ⊤ ∧
  (∑ i : Fin 2, ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (1 + κ / 2)) *
    ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ) < ⊤ ∧
  deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
  deterministicContinuityNorm (higgsAct S) B T κ H < ⊤

/-- Internal (#100; H7 deterministic pair). From the equations, bounds, and
represented traces one recovers exactly the graph's frozen predicates. -/
private theorem pairGraph_mem_iff (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (T : UnitTimes) (b c : SlabPath(Conn)) (h : SlabPath(V)) (cos sin : (Fin 2 → ℤ) → V)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical T b q.1 (torusProj q.2))
      (Ioc 0 (T : ℝ) ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical T c q.1 (torusProj q.2))
      (Ioc 0 (T : ℝ) ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical T h q.1 (torusProj q.2))
      (Ioc 0 (T : ℝ) ×ˢ univ)) :
    ((T, b, cos, sin), c, h) ∈ deterministicPairGraph_internal S κ ↔
      PairInteriorEquations S T (Physical T b) (Physical T c) (Physical T h) ∧
      PairBounds S κ T (Physical T b) (Physical T c) (Physical T h) ∧
      HasUniformZeroInitialTrace T (Physical T c) ∧
      (∃ W : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧
        ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (Physical T b t)) ∧
      ∃ W : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (Physical T h t)) ∧
        ∀ k : Fin 2 → ℤ, W 0 (trigCos k) = cos k ∧ W 0 (trigSin k) = sin k := by
  constructor
  · rintro ⟨⟨A₀, ⟨⟨_, ⟨_, hb⟩, WB, hWB, _, hBRep⟩, hF, hDF⟩⟩,
      H₀, hCoord, ⟨_, ⟨_, hc⟩, ⟨_, hh⟩, hZero, _⟩, hcN, hhN, WH, hWH, hW₀, hHRep⟩
    exact ⟨⟨hb, hc, hh⟩, ⟨hF, hDF, hcN, hhN⟩, hZero, ⟨WB, hWB, hBRep⟩,
      WH, hWH, hHRep, fun k => hW₀.symm ▸ hCoord k⟩
  · rintro ⟨⟨hb, hc, hh⟩, ⟨hF, hDF, hcN, hhN⟩, hZero, ⟨WB, hWB, hBRep⟩,
      WH, hWH, hHRep, hCoord⟩
    exact ⟨⟨WB 0, ⟨⟨T.2.1, ⟨hB, hb⟩, WB, hWB, rfl, hBRep⟩, hF, hDF⟩⟩,
      WH 0, hCoord, ⟨T.2.1, ⟨hC, hc⟩, ⟨hH, hh⟩, hZero,
        deterministicPairWeakTrace_internal hκ hκ₂ T h hWH hHRep⟩, hcN, hhN,
      WH, hWH, rfl, hHRep⟩

/-- Internal (#100; H7 deterministic pair). For smooth normalized input paths the
three equations and four finite estimates are measurable conditions. -/
private theorem pairGraph_measurableEquationsAndBounds {P : Type*} [MeasurableSpace P]
    (S : YMHSetting n 𝔤 V) (κ : ℝ) (T : P → UnitTimes) (hTm : Measurable T)
    (b c : P → SlabPath(Conn)) (h : P → SlabPath(V))
    (B C : PairObservable P Conn) (H : PairObservable P V)
    (hB : ∀ p, B.field p = Physical OneTime (b p))
    (hC : ∀ p, C.field p = Physical OneTime (c p))
    (hH : ∀ p, H.field p = Physical OneTime (h p)) :
    MeasurableSet {p | PairInteriorEquations S (T p) (Physical (T p) (b p))
        (Physical (T p) (c p)) (Physical (T p) (h p)) ∧
      PairBounds S κ (T p) (Physical (T p) (b p)) (Physical (T p) (c p))
        (Physical (T p) (h p))} := by
  have : SecondCountableTopology Conn := inferInstance
  have : SecondCountableTopology V := inferInstance
  let Bp (p : P) := Physical (T p) (b p)
  let Cp (p : P) := Physical (T p) (c p)
  let Hp (p : P) := Physical (T p) (h p)
  have hBs (p : P) (s : ℝ) : Bp p ((T p : ℝ) * s) = B.field p s := by
    change Physical (T p) (b p) ((T p : ℝ) * s) = _
    rw [pairGraph_physicalScale, hB]
  have hCs (p : P) (s : ℝ) : Cp p ((T p : ℝ) * s) = C.field p s := by
    change Physical (T p) (c p) ((T p : ℝ) * s) = _
    rw [pairGraph_physicalScale, hC]
  have hHs (p : P) (s : ℝ) : Hp p ((T p : ℝ) * s) = H.field p s := by
    change Physical (T p) (h p) ((T p : ℝ) * s) = _
    rw [pairGraph_physicalScale, hH]
  have hT := measurable_subtype_coe.comp hTm
  have hEq (p : P) : PairInteriorEquations S (T p) (Bp p) (Cp p) (Hp p) ↔
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun r => B.field p r x)
        ((T p : ℝ) • (pairGraphYMRhs S B).field p s x) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun r => C.field p r x)
        ((T p : ℝ) • (pairGraphConnectionRhs S B C H).field p s x) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun r => H.field p r x)
        ((T p : ℝ) • (pairGraphHiggsRhs S B C H).field p s x) s) := by
    unfold PairInteriorEquations
    refine and_congr ?_ (and_congr ?_ ?_)
    · simp only [hB]
      apply pairGraph_physicalEquation_iff
      intro s _
      rw [hBs]
      rfl
    · simp only [hC]
      apply pairGraph_physicalEquation_iff
      intro s _
      rw [hBs, hCs, hHs]
      rfl
    · simp only [hH]
      apply pairGraph_physicalEquation_iff
      intro s _
      rw [hBs, hCs, hHs]
      rfl
  change MeasurableSet {p | PairInteriorEquations S (T p) (Bp p) (Cp p) (Hp p) ∧
    PairBounds S κ (T p) (Bp p) (Cp p) (Hp p)}
  simp_rw [hEq, PairBounds, Set.ofPred_and]
  refine (pairGraph_measurableSetEquation _ hT B (pairGraphYMRhs S B)).inter
    ((pairGraph_measurableSetEquation _ hT C (pairGraphConnectionRhs S B C H)).inter
      (pairGraph_measurableSetEquation _ hT H (pairGraphHiggsRhs S B C H))) |>.inter ?_
  refine (measurableSet_lt ?_ measurable_const).inter ((measurableSet_lt ?_ measurable_const).inter
    ((measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)))
  · exact pairGraph_measurablePhysicalWeightedSup T hTm _ (pairGraphCurvature S B 0 1)
      (fun p t x => curvature S (Bp p t) x 0 1) (fun p s => by rw [hBs]; rfl)
  · exact Finset.measurable_sum _ fun i _ => pairGraph_measurablePhysicalWeightedSup T hTm _
      (PairObservable.covariant S.bracket B i (pairGraphCurvature S B 0 1))
      (fun p t => covD S.bracket (Bp p t) i (fun x => curvature S (Bp p t) x 0 1))
      (fun p s => by rw [hBs]; rfl)
  · exact pairGraph_measurableContinuityNorm T hTm 0 (oneFormAct S.bracket) B C Bp Cp hBs hCs
  · exact pairGraph_measurableContinuityNorm T hTm κ (higgsAct S) B H Bp Hp hBs hHs

end GraphConditions

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Modes" => Fin 2 → ℤ
local notation "PairData" => UnitTimes × SlabPath(Conn) × (Modes → V) × (Modes → V)
local notation "PairPaths" => SlabPath(Conn) × SlabPath(V)

/-- Internal (#100; H7 deterministic pair). The deterministic pair graph is Borel
on the fixed normalized carrier at every exponent in the trace range. -/
private theorem measurableSet_deterministicPairGraph_of_exponent (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) :
    MeasurableSet[borel (PairData × PairPaths)] (deterministicPairGraph_internal S κ) := by
  let Z := PairData × PairPaths
  let : MeasurableSpace Z := borel Z
  borelize Conn V
  have : SecondCountableTopology Conn := inferInstance
  have : SecondCountableTopology V := inferInstance
  let G : Set Z := {z |
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical OneTime z.1.2.1 q.1 (torusProj q.2))
        (UnitTimes ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical OneTime z.2.1 q.1 (torusProj q.2))
        (UnitTimes ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Lift => Physical OneTime z.2.2 q.1 (torusProj q.2))
        (UnitTimes ×ˢ univ)}
  have hG : MeasurableSet G :=
    (continuous_fst.snd.fst.borel_measurable measurableSet_deterministicPairSmooth_internal).inter
      ((continuous_snd.fst.borel_measurable measurableSet_deterministicPairSmooth_internal).inter
        (continuous_snd.snd.borel_measurable measurableSet_deterministicPairSmooth_internal))
  have hSub : deterministicPairGraph_internal S κ ⊆ G := by
    intro z hz
    rcases hz with ⟨⟨_, ⟨⟨_, ⟨hb, _⟩, _⟩, _⟩⟩, _, _, ⟨_, ⟨hc, _⟩, ⟨hh, _⟩, _⟩, _⟩
    exact ⟨(deterministicPairSmooth_iff_internal _ _).mp hb,
      (deterministicPairSmooth_iff_internal _ _).mp hc,
      (deterministicPairSmooth_iff_internal _ _).mp hh⟩
  let π : G → Z := Subtype.val
  have hπ : Measurable π := measurable_subtype_coe
  let T (p : G) : UnitTimes := p.val.1.1
  let b (p : G) : SlabPath(Conn) := p.val.1.2.1
  let c (p : G) : SlabPath(Conn) := p.val.2.1
  let h (p : G) : SlabPath(V) := p.val.2.2
  have hT : Measurable T := by
    rw [BorelSpace.measurable_eq (α := UnitTimes)]
    exact continuous_fst.fst.borel_measurable.comp hπ
  have hb : Measurable b := by
    rw [BorelSpace.measurable_eq (α := SlabPath(Conn))]
    exact continuous_fst.snd.fst.borel_measurable.comp hπ
  have hc : Measurable c := by
    rw [BorelSpace.measurable_eq (α := SlabPath(Conn))]
    exact continuous_snd.fst.borel_measurable.comp hπ
  have hh : Measurable h := by
    rw [BorelSpace.measurable_eq (α := SlabPath(V))]
    exact continuous_snd.snd.borel_measurable.comp hπ
  let B := PairObservable.ofPath b hb fun p => p.2.1
  let C := PairObservable.ofPath c hc fun p => p.2.2.1
  let H := PairObservable.ofPath h hh fun p => p.2.2.2
  have hEq := pairGraph_measurableEquationsAndBounds S κ T hT b c h B C H
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hZero : MeasurableSet {p : G | HasUniformZeroInitialTrace (T p) (Physical (T p) (c p))} := by
    simp_rw [deterministicPair_uniformZeroTrace_iff_internal]
    exact continuous_snd.fst.borel_measurable.comp hπ
      measurableSet_deterministicPair_uniformZeroTrace_internal
  have hBT : MeasurableSet {p : G | ∃ W : ℝ → TestDual Conn,
      IsContNegHolderOn (-κ) (Icc 0 (T p : ℝ)) W ∧
        ∀ t ∈ Ioc 0 (T p : ℝ), IsRepresentedBy (W t) (Physical (T p) (b p) t)} :=
    ((continuous_fst.fst.prodMk continuous_fst.snd.fst).borel_measurable.comp hπ)
      (measurableSet_deterministicPairStrongTrace_internal hκ hκ₂)
  have hHT : MeasurableSet {p : G | ∃ W : ℝ → TestDual V,
      IsContNegHolderOn (-κ) (Icc 0 (T p : ℝ)) W ∧
        (∀ t ∈ Ioc 0 (T p : ℝ), IsRepresentedBy (W t) (Physical (T p) (h p) t)) ∧
        ∀ k : Modes, W 0 (trigCos k) = p.val.1.2.2.1 k ∧ W 0 (trigSin k) = p.val.1.2.2.2 k} :=
    ((Continuous.borel_measurable
      (continuous_fst.fst.prodMk (continuous_snd.snd.prodMk continuous_fst.snd.snd))).comp hπ)
      (measurableSet_deterministicPairTestedTrace_internal hκ hκ₂)
  have hPre : MeasurableSet (π ⁻¹' deterministicPairGraph_internal S κ) := by
    convert hEq.inter (hZero.inter (hBT.inter hHT)) using 1
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, and_assoc]
    exact pairGraph_mem_iff S hκ hκ₂ (T p) (b p) (c p) (h p) p.val.1.2.2.1 p.val.1.2.2.2
      ((deterministicPairSmooth_iff_internal _ _).mpr p.2.1)
      ((deterministicPairSmooth_iff_internal _ _).mpr p.2.2.1)
      ((deterministicPairSmooth_iff_internal _ _).mpr p.2.2.2)
  have hImage : π '' (π ⁻¹' deterministicPairGraph_internal S κ) =
      deterministicPairGraph_internal S κ := by
    ext z
    exact ⟨fun ⟨p, hp, he⟩ => he ▸ hp, fun hz => ⟨⟨z, hSub hz⟩, hz, rfl⟩⟩
  rw [← hImage]
  exact (MeasurableEmbedding.subtype_coe hG).measurableSet_image.2 hPre

/-- Internal (#100; H7 deterministic pair). The graph used for exact-cap selection
is Borel for all sufficiently small positive parameters in the source range. -/
theorem eventually_measurableSet_deterministicPairGraph_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      MeasurableSet[borel (PairData × PairPaths)]
        (deterministicPairGraph_internal S (kappaOf ϰ)) := by
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hSmall] with ϰ hϰ hϰ₁
  exact measurableSet_deterministicPairGraph_of_exponent S
    (pow_pos (show 0 < ϰ from hϰ) _) ((pow_le_one₀ hϰ.le hϰ₁.le).trans (by norm_num))

/-- Internal (#100; H7 deterministic pair). Choose the finite-continuity deterministic
pair jointly measurably for a measurable background family at the exact cap. -/
theorem measurable_deterministicSystem_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ {X : Type*} [MeasurableSpace X] (T : X → ℝ) (B : X → ℝ → Torus2 → Conn)
          (A₀ : X → TestDual Conn) (H₀ Hrough₀ : X → TestDual V) (h₀ : X → Torus2 → V),
          Measurable T →
          (∀ x, T x ∈ Ioc 0 1 ∧ IsDeterministicBackground S κ (T x) (A₀ x) (B x) ∧
            IsHiggsDataSplit r (H₀ x) (h₀ x) (Hrough₀ x) ∧
            deterministicSmallness S C₀ κ r (T x) (B x) (h₀ x) (Hrough₀ x) ≤
              ENNReal.ofReal c₁) →
          Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) →
          (∀ φ, Measurable[_, borel V] (fun x => H₀ x φ) ∧
            Measurable[_, borel V] (fun x => Hrough₀ x φ)) →
          Measurable[_, borel V] (fun p : X × Torus2 => h₀ p.1 p.2) →
          ∃ (C : X → ℝ → Torus2 → Conn) (H : X → ℝ → Torus2 → V),
            (∀ x, IsDeterministicSystemSol S (T x) (B x) (C x) (H x) (H₀ x) ∧
              deterministicContinuityNorm (oneFormAct S.bracket) (B x) (T x) 0 (C x) < ⊤ ∧
              deterministicContinuityNorm (higgsAct S) (B x) (T x) κ (H x) < ⊤) ∧
            Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => C p.1 p.2.1 p.2.2) ∧
            Measurable[_, borel V] (fun p : X × ℝ × Torus2 => H p.1 p.2.1 p.2.2) := by
  exact measurable_deterministicSystem_of_graph_internal S
    (eventually_measurableSet_deterministicPairGraph_internal S)

end YangMillsGlobal

end
