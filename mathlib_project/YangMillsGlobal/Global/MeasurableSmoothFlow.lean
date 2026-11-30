/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom

/-! # Measurable smooth Yang–Mills flow -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

section DerivativeGraph

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set D}

/-- Internal (#100; H7 measurable preparation). Extend a continuous field on a closed
domain by zero for use with within-set differentiation. -/
private noncomputable def extendField (f : C(s, E)) : D → E := by
  classical
  exact fun x => if hx : x ∈ s then f ⟨x, hx⟩ else 0

omit [NormedSpace ℝ D] [ProperSpace D] [NormedSpace ℝ E] in
/-- Internal (#100; H7 measurable preparation). The zero extension agrees on the domain. -/
private theorem extendField_apply (f : C(s, E)) (x : s) : extendField f x = f x := by
  simp [extendField, x.2]

/-- Internal (#100; H7 measurable preparation). A continuous field of linear maps is the
within-set derivative exactly when the Taylor remainder is uniformly small on bounded sets. -/
private theorem derivative_iff_uniformRemainder (hs : IsClosed s) (hconv : Convex ℝ s)
    (f : C(s, E)) (G : C(s, D →L[ℝ] E)) :
    (∀ x : s, HasFDerivWithinAt (extendField f) (G x) s x) ↔
      ∀ n k : ℕ, ∃ m : ℕ, ∀ x y : s,
        ‖(x : D)‖ ≤ n → ‖(y : D)‖ ≤ n → ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1) →
          ‖f y - f x - G x ((y : D) - x)‖ ≤ (1 / ((k : ℝ) + 1)) * ‖(y : D) - x‖ := by
  classical
  have hGc : ContinuousOn (extendField G) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr (fun x => (extendField_apply G x).symm)
  constructor
  · intro h n k
    let K := s ∩ Metric.closedBall (0 : D) n
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_left hs
    have hGu := hK.uniformContinuousOn_of_continuous (hGc.mono inter_subset_left)
    obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.mp hGu
      (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun x y hx hy hxy => ?_⟩
    let U := K ∩ Metric.ball (x : D) δ
    have hU : Convex ℝ U := (hconv.inter (convex_closedBall _ _)).inter (convex_ball _ _)
    have hxK : (x : D) ∈ K := ⟨x.2, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
    have hxU : (x : D) ∈ U := ⟨hxK, Metric.mem_ball_self hδ⟩
    have hyU : (y : D) ∈ U :=
      ⟨⟨y.2, by simpa [Metric.mem_closedBall, dist_zero_right]⟩,
        by simpa only [Metric.mem_ball, dist_eq_norm] using hxy.trans hm⟩
    have hF (z : D) (hz : z ∈ U) : HasFDerivWithinAt
        (fun w => extendField f w - G x (w - x)) (G ⟨z, hz.1.1⟩ - G x) U z := by
      have hl := (G x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (x : D))
      rw [ContinuousLinearMap.comp_id] at hl
      have hsub : U ⊆ s := fun _ hw => hw.1.1
      exact ((h ⟨z, hz.1.1⟩).mono hsub).sub hl.hasFDerivWithinAt
    have hbound (z : D) (hz : z ∈ U) : ‖G ⟨z, hz.1.1⟩ - G x‖ ≤ 1 / ((k : ℝ) + 1) := by
      have hclose := hGδ z hz.1 x hxK hz.2
      rw [dist_eq_norm, extendField_apply G ⟨z, hz.1.1⟩, extendField_apply G x] at hclose
      exact hclose.le
    have hmv := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => extendField f w - G x (w - x))
      (f' := fun z => G (if hz : z ∈ s then ⟨z, hz⟩ else x) - G x)
      (fun z hz => by simpa only [dite_eq_left hz.1.1] using hF z hz)
      (fun z hz => by simpa only [dite_eq_left hz.1.1] using hbound z hz) hxU hyU
    rw [extendField_apply f y, extendField_apply f x, sub_self, map_zero, sub_zero,
      sub_right_comm] at hmv
    exact hmv
  · intro h x
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖(x : D)‖ + 1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h n k
    have hpos : 0 < (1 / ((m : ℝ) + 1)) := by positivity
    have hNear := Metric.ball_mem_nhds (x : D) (lt_min zero_lt_one hpos)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear, self_mem_nhdsWithin] with y hy hys
    have hy' : ‖y - (x : D)‖ < min 1 (1 / ((m : ℝ) + 1)) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hnorm : ‖y‖ ≤ n := calc
      ‖y‖ = ‖y - (x : D) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - (x : D)‖ + ‖(x : D)‖ := norm_add_le _ _
      _ ≤ n := by linarith [hy'.trans_le (min_le_left _ _)]
    have hxx : ‖(x : D)‖ ≤ n := by linarith
    have hb := hm x ⟨y, hys⟩ hxx hnorm (hy'.trans_le (min_le_right _ _))
    simpa only [extendField_apply f (⟨y, hys⟩ : s), extendField_apply f x] using
      hb.trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg (y - (x : D))))

/-- Internal (#100; H7 measurable preparation). Within-set differentiation between
continuous fields is a Borel relation on a closed convex domain. -/
private theorem measurableSet_derivativeGraph {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (hs : IsClosed s) (hconv : Convex ℝ s)
    {f : P → C(s, E)} {G : P → C(s, D →L[ℝ] E)} (hf : Continuous f) (hG : Continuous G) :
    MeasurableSet {p : P | ∀ x : s, HasFDerivWithinAt (extendField (f p)) (G p x) s x} := by
  let K (n k m : ℕ) (x y : s) : Set P :=
    {p | (‖(x : D)‖ ≤ n ∧ ‖(y : D)‖ ≤ n ∧ ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1)) →
      ‖f p y - f p x - G p x ((y : D) - x)‖ ≤ (1 / ((k : ℝ) + 1)) * ‖(y : D) - x‖}
  have hClosed (n k m : ℕ) (x y : s) : IsClosed (K n k m x y) := by
    by_cases hxy : ‖(x : D)‖ ≤ n ∧ ‖(y : D)‖ ≤ n ∧ ‖(y : D) - x‖ < 1 / ((m : ℝ) + 1)
    · simp only [K, hxy, true_and, true_implies]
      have hfx := (continuous_eval_const x).comp hf
      have hfy := (continuous_eval_const y).comp hf
      have hgx := (continuous_eval_const x).comp hG
      exact isClosed_le ((hfy.sub hfx).sub (hgx.clm_apply continuous_const)).norm continuous_const
    · simp only [K, hxy, false_implies, ofPred_true, isClosed_univ]
  have hEq : {p : P | ∀ x : s, HasFDerivWithinAt (extendField (f p)) (G p x) s x} =
      ⋂ n, ⋂ k, ⋃ m, ⋂ x, ⋂ y, K n k m x y := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, K, and_imp]
    exact derivative_iff_uniformRemainder hs hconv (f p) (G p)
  rw [hEq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun m => (isClosed_iInter fun x =>
      isClosed_iInter fun y => hClosed n k m x y).measurableSet

end DerivativeGraph

local notation "Lift" => ℝ × (Fin 2 → ℝ)
local notation "HalfSpace" => Set.prod (Ici (0 : ℝ)) (univ : Set (Fin 2 → ℝ))
local notation "HalfLine" => Ici (0 : ℝ)

/-- Internal (#100; H7 measurable preparation). The closed time half-line is locally compact. -/
private local instance halfLineLocallyCompact : LocallyCompactSpace HalfLine :=
  isClosed_Ici.locallyCompactSpace

/-- Internal (#100; H7 measurable preparation). The closed lifted half-space is locally compact. -/
private local instance halfSpaceLocallyCompact : LocallyCompactSpace HalfSpace :=
  (isClosed_Ici.prod isClosed_univ).locallyCompactSpace

/-- Internal (#100; H7 measurable preparation). Each Taylor coefficient lives in a
finite-dimensional space when the fields do. -/
private local instance taylorCoefficientFiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (Lift [×k]→L[ℝ] E) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- Internal (#100; H7 measurable preparation). Compact convergence gives a Polish
topology on continuous fields on a locally compact, second-countable domain. -/
private theorem polishSpace_continuousFields {K E : Type*} [TopologicalSpace K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [SigmaCompactSpace K]
    [NormedAddCommGroup E] [SecondCountableTopology E] [CompleteSpace E] : PolishSpace C(K, E) :=
  inferInstance

/-- Internal (#100; H7 measurable preparation). Continuous torus paths on the half-line. -/
private abbrev SmoothFlowPaths (E : Type*) [TopologicalSpace E] := C(HalfLine × Torus2, E)

local notation "Paths" => SmoothFlowPaths

section TaylorGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; H7 measurable preparation). Continuous Taylor coefficients on
the closed half-space of lifted space-time points. -/
private abbrev SmoothFlowJets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (k : ℕ) → C(HalfSpace, Lift [×k]→L[ℝ] E)

local notation "Jets" => SmoothFlowJets

/-- Internal (#100; H7 measurable preparation). A path on the half-line, extended
to negative times by its initial value. -/
private def pathFrom (f : Paths E) (t : ℝ) (y : Torus2) : E :=
  f (⟨max 0 t, le_max_left _ _⟩, y)

/-- Internal (#100; H7 measurable preparation). Interpret the continuous coefficients
as a formal Taylor series on the space-time lift. -/
private noncomputable def seriesFrom (J : Jets E) (z : Lift) : FormalMultilinearSeries ℝ Lift E :=
  fun k => extendField (J k) z

/-- Internal (#100; H7 measurable preparation). The graph pairing paths with their
space-time Taylor coefficients. -/
private def smoothTaylorGraph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (Paths E × Jets E) :=
  {p | HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
    (fun z => pathFrom p.1 z.1 (torusProj z.2)) (seriesFrom p.2) HalfSpace}

/-- Internal (#100; H7 measurable preparation). The continuous Taylor coefficients
of a continuous torus path are specified by a Borel graph. -/
private theorem measurableSet_taylorGraph [FiniteDimensional ℝ E] :
    MeasurableSet (smoothTaylorGraph E) := by
  have : SecondCountableTopology E := inferInstance
  have : SecondCountableTopology (HalfLine × Torus2) := inferInstance
  have : LocallyCompactSpace (HalfLine × Torus2) := inferInstance
  have : SecondCountableTopology (Paths E) := inferInstance
  have (k : ℕ) : SecondCountableTopology (Lift [×k]→L[ℝ] E) := inferInstance
  have (k : ℕ) : SecondCountableTopology C(HalfSpace, Lift [×k]→L[ℝ] E) :=
    inferInstance
  have : SecondCountableTopology (Jets E) := inferInstance
  have : OpensMeasurableSpace (Paths E × Jets E) := inferInstance
  rw [show smoothTaylorGraph E =
      {p | (∀ z : HalfSpace, (p.2 0 z).curry0 = pathFrom p.1 z.1.1 (torusProj z.1.2)) ∧
        (∀ k (z : HalfSpace), HasFDerivWithinAt (extendField (p.2 k))
          (p.2 (k + 1) z).curryLeft HalfSpace z)} from by
    ext p
    change HasFTaylorSeriesUpToOn _ _ _ _ ↔ _
    rw [hasFTaylorSeriesUpToOn_top_iff' le_rfl]
    constructor
    · rintro ⟨h₀, hD⟩
      refine ⟨fun ⟨z, hz⟩ => ?_, fun k ⟨z, hz⟩ => ?_⟩
      · simpa only [seriesFrom, extendField_apply _ (⟨z, hz⟩ : HalfSpace)] using h₀ z hz
      · simpa only [seriesFrom, extendField_apply _ (⟨z, hz⟩ : HalfSpace)] using hD k z hz
    · rintro ⟨h₀, hD⟩
      refine ⟨fun z hz => ?_, fun k z hz => ?_⟩
      · simpa only [seriesFrom, extendField_apply _ (⟨z, hz⟩ : HalfSpace)] using h₀ ⟨z, hz⟩
      · simpa only [seriesFrom, extendField_apply _ (⟨z, hz⟩ : HalfSpace)] using hD k ⟨z, hz⟩]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (IsClosed.measurableSet ?_) ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_eq ?_ ?_
    · exact (continuousMultilinearCurryFin0 ℝ Lift E).continuous.comp
        ((continuous_eval_const z).comp ((continuous_apply 0).comp continuous_snd))
    · exact (continuous_eval_const _).comp continuous_fst
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Lift) E
    let f : C(Lift [×(k + 1)]→L[ℝ] E, Lift →L[ℝ] (Lift [×k]→L[ℝ] E)) :=
      ⟨ContinuousMultilinearMap.curryLeft, c.continuous⟩
    have hc : Continuous (fun p : Paths E × Jets E => f.comp (p.2 (k + 1))) :=
      (ContinuousMap.continuous_postcomp f).comp ((continuous_apply (k + 1)).comp continuous_snd)
    have hd := measurableSet_derivativeGraph (isClosed_Ici.prod isClosed_univ)
      ((convex_Ici _).prod convex_univ) ((continuous_apply k).comp continuous_snd) hc
    have hEval (p : Paths E × Jets E) (z : HalfSpace) :
        (f.comp (p.2 (k + 1))) z = (p.2 (k + 1) z).curryLeft := rfl
    simpa only [Set.ofPred_forall, Function.comp_def, hEval] using hd

end TaylorGraph

/-- Internal (#100; H7 measurable preparation). The first Taylor coefficient gives
the classical time derivative at every positive time. -/
private theorem hasDerivAt_pathFrom_taylor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : smoothTaylorGraph E) (z : Lift) (hz : 0 < z.1) :
    HasDerivAt (fun t => pathFrom p.val.1 t (torusProj z.2))
      (seriesFrom p.val.2 z 1 (fun _ => (1, 0))) z.1 := by
  have hzO : z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hz, mem_univ _⟩
  have ht : HalfSpace ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds hzO)
      (prod_mono (Ioi_subset_Ici_self) Subset.rfl)
  have hd := p.property.hasFDerivWithinAt (by simp) ⟨hz.le, mem_univ _⟩
  have hline : HasDerivAt (fun t : ℝ => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  have heq : Fin.snoc 0 ((1, 0) : Lift) = (fun _ : Fin 1 => ((1, 0) : Lift)) := by
    funext i
    fin_cases i
    rfl
  simpa only [continuousMultilinearCurryFin1_apply, heq, Function.comp_def] using
    (hd.hasFDerivAt ht).comp_hasDerivAt z.1 hline

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 measurable preparation). At each positive space-time point
the Yang–Mills equation is a measurable test on the Taylor graph. -/
private theorem measurableSet_smoothYMEquationAt (S : YMHSetting n 𝔤 V)
    (z : Lift) (hz : 0 < z.1) :
    MeasurableSet {p : smoothTaylorGraph Conn |
      seriesFrom p.val.2 z 1 (fun _ => (1, 0)) =
        -covDivCurvature S (pathFrom p.val.1 z.1) (torusProj z.2)} := by
  borelize 𝔤 Conn
  have hjet : Measurable (fun p : smoothTaylorGraph Conn =>
      seriesFrom p.val.2 z 1 (fun _ => (1, 0))) := by
    have hmem : z ∈ HalfSpace := ⟨hz.le, mem_univ _⟩
    have hc : Continuous (fun f : C(HalfSpace, Lift [×1]→L[ℝ] Conn) =>
        f (⟨z, hmem⟩ : HalfSpace) (fun _ => (1, 0))) :=
      (continuous_eval_const _).comp (continuous_eval_const _)
    have hm : Measurable (fun p : smoothTaylorGraph Conn => p.val.2 1) :=
      (measurable_pi_apply 1).comp (measurable_snd.comp measurable_subtype_coe)
    simpa only [seriesFrom, extendField_apply _ (⟨z, hmem⟩ : HalfSpace), Function.comp_def] using
      hc.measurable.comp hm
  have hA (y : Torus2) (i : Fin 2) : Measurable (fun p : smoothTaylorGraph Conn =>
      pathFrom p.val.1 z.1 y i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.measurable.comp
      ((ContinuousMap.measurable_eval _).comp (measurable_fst.comp measurable_subtype_coe))
  have hSmooth (p : smoothTaylorGraph Conn) :
      ContDiff ℝ 2 (pathFrom p.val.1 z.1 ∘ torusProj) :=
    (contDiff_torusLift_slice p.property.contDiffOn hz.le).of_le (by simp)
  have hCov (i j : Fin 2) : Measurable (fun p : smoothTaylorGraph Conn =>
      covD S.bracket (pathFrom p.val.1 z.1) j
        (fun y => curvature S (pathFrom p.val.1 z.1) y j i) (torusProj z.2)) :=
    measurable_covDTwoForm_curvature_apply S hA hSmooth j (torusProj z.2) j i
  have hRhs : Measurable (fun p : smoothTaylorGraph Conn =>
      covDivCurvature S (pathFrom p.val.1 z.1) (torusProj z.2)) := by
    unfold covDivCurvature
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).measurable.comp
      (Measurable.of_eval fun i => (Finset.measurable_sum Finset.univ fun j _ => hCov i j).neg)
  exact measurableSet_eq_fun hjet hRhs.neg

/-- Internal (#100; H7 measurable preparation). The curvature divergence is continuous
on each bounded lifted slab of a smooth torus path. -/
private theorem continuousOn_covDivCurvature_lift (S : YMHSetting n 𝔤 V)
    {b : ℝ} (hb : 0 < b) {B : ℝ → Torus2 → Conn}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => B z.1 (torusProj z.2)) HalfSpace) :
    ContinuousOn (fun z : Lift => covDivCurvature S (B z.1) (torusProj z.2))
      (Icc 0 b ×ˢ univ) := by
  have hSlab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => B z.1 (torusProj z.2))
      (Icc 0 b ×ˢ univ) := hB.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hCov (i j : Fin 2) : ContinuousOn (fun z : Lift =>
      covD S.bracket (B z.1) j (fun y => curvature S (B z.1) y j i) (torusProj z.2))
      (Icc 0 b ×ˢ univ) := by
    have hF := Proofs.contDiffOn_curvature_torusLift S hb (m := (⊤ : ℕ∞))
      (by simpa using hSlab) j i
    exact (Proofs.contDiffOn_covD_torusLift S.bracket hb (m := (⊤ : ℕ∞)) hSlab
      (u := fun t y => curvature S (B t) y j i) (by simpa using hF) j).continuousOn
  unfold covDivCurvature
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp_continuousOn
    (continuousOn_pi.mpr fun i => (continuousOn_finsetSum _ fun j _ => hCov i j).neg)

/-- Internal (#100; H7 measurable preparation). The smooth Yang–Mills equation defines
a Borel subset of the graph of continuous Taylor coefficients. -/
private theorem measurableSet_smoothYMFlowGraph (S : YMHSetting n 𝔤 V) :
    MeasurableSet {p : smoothTaylorGraph Conn | IsYMFlowOn S (Ici 0) (pathFrom p.val.1)} := by
  let U (k : ℕ) : Set Lift := Ioo 0 ((k : ℝ) + 1) ×ˢ univ
  choose Q hQc hQU hQd using fun k => TopologicalSpace.exists_countable_dense_subset (U k)
  have hTest (p : smoothTaylorGraph Conn) :
      IsYMFlowOn S (Ici 0) (pathFrom p.val.1) ↔ ∀ k, Set.EqOn
        (fun z : Lift => seriesFrom p.val.2 z 1 (fun _ => (1, 0)))
        (fun z : Lift => -covDivCurvature S (pathFrom p.val.1 z.1) (torusProj z.2)) (Q k) := by
    constructor
    · intro hp k z hz
      have ht : 0 < z.1 := (hQU k hz).1.1
      exact (hasDerivAt_pathFrom_taylor p z ht).unique
        (hp.2 z.1 (by rwa [interior_Ici]) (torusProj z.2))
    · intro hp
      refine ⟨p.property.contDiffOn, fun t ht y => ?_⟩
      have ht' : 0 < t := by rwa [interior_Ici] at ht
      obtain ⟨x, rfl⟩ := torusProj_surjective y
      obtain ⟨k, hk⟩ := exists_nat_gt t
      have hb : 0 < (k : ℝ) + 1 := by positivity
      have hSub : U k ⊆ HalfSpace := fun _ hz => ⟨hz.1.1.le, hz.2⟩
      have hJet : ContinuousOn (fun z : Lift => seriesFrom p.val.2 z 1 (fun _ => (1, 0))) (U k) :=
        (continuous_eval_const _).comp_continuousOn ((p.property.cont 1 (by simp)).mono hSub)
      have hRhs := (continuousOn_covDivCurvature_lift S hb p.property.contDiffOn).neg.mono
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
      have heq := (hp k).of_subset_closure hJet hRhs (hQU k) (hQd k)
        (show (t, x) ∈ U k from ⟨⟨ht', by linarith⟩, mem_univ _⟩)
      change seriesFrom p.val.2 (t, x) 1 (fun _ => (1, 0)) =
        -covDivCurvature S (pathFrom p.val.1 t) (torusProj x) at heq
      rw [← heq]
      exact hasDerivAt_pathFrom_taylor p (t, x) ht'
  simp_rw [hTest, EqOn, Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.biInter (hQc k) fun z hz => ?_
  exact measurableSet_smoothYMEquationAt S z (hQU k hz).1.1

/-- Internal (#100; H7 measurable preparation). The initial slice of the encoded path. -/
private noncomputable def initialSmoothPath (p : smoothTaylorGraph Conn) : C(Torus2, Conn) :=
  ⟨pathFrom p.val.1 0, p.val.1.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Internal (#100; H7 measurable preparation). A smooth Yang–Mills flow gives an
element of the graph over its initial slice. -/
private theorem exists_smoothYMFlowGraph (S : YMHSetting n 𝔤 V) (a : C(Torus2, Conn))
    (ha : ContDiff ℝ (⊤ : ℕ∞) (a ∘ torusProj)) :
    ∃ p : smoothTaylorGraph Conn, IsYMFlowOn S (Ici 0) (pathFrom p.val.1) ∧
      initialSmoothPath p = a := by
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S ha).1
  let f : Paths Conn := ⟨fun z => B z.1 z.2, continuous_torusLift_slab hB.1.1.continuousOn⟩
  have heq (t : ℝ) (ht : 0 ≤ t) (y : Torus2) : pathFrom f t y = B t y := by
    change B (max 0 t) y = B t y
    rw [max_eq_right ht]
  let g (z : Lift) := pathFrom f z.1 (torusProj z.2)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g HalfSpace :=
    hB.1.1.congr (fun z hz => heq z.1 hz.1 _)
  have htay := hg.ftaylorSeriesWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
  let J : SmoothFlowJets Conn := fun k =>
    ⟨fun z => ftaylorSeriesWithin ℝ g HalfSpace z k,
      continuousOn_iff_continuous_domRestrict.mp (htay.cont k (by simp))⟩
  have hmem : (f, J) ∈ smoothTaylorGraph Conn :=
    htay.congr_series fun k _ z hz => (extendField_apply (J k) ⟨z, hz⟩).symm
  let p : smoothTaylorGraph Conn := ⟨(f, J), hmem⟩
  refine ⟨p, ⟨hg, ?_⟩, ContinuousMap.ext fun y => (heq 0 le_rfl y).trans (congrFun hB.2 y)⟩
  intro t ht y
  have ht' : 0 < t := by rwa [interior_Ici] at ht
  rw [show pathFrom f t = B t from funext (heq t ht'.le)]
  refine (hB.1.2 t ht y).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht'] with s hs using heq s hs.le y

/-- Internal (#100; H7 measurable preparation). The initial-slice projection is
injective on the smooth Yang–Mills graph, including its Taylor coefficients. -/
private theorem injOn_initialSmoothPath (S : YMHSetting n 𝔤 V) :
    InjOn (initialSmoothPath (𝔤 := 𝔤))
      {p | IsYMFlowOn S (Ici 0) (pathFrom p.val.1)} := by
  intro p hp q hq heq
  have hinit : pathFrom q.val.1 0 = pathFrom p.val.1 0 := by
    funext y
    exact congrFun (congrArg DFunLike.coe heq.symm) y
  have hzero := contDiff_torusLift_slice p.property.contDiffOn (t := 0) (show 0 ∈ Ici 0 from le_rfl)
  have huniq := (existsUnique_isSmoothYMFlowFrom S hzero).2 _ _ ⟨hp, rfl⟩ ⟨hq, hinit⟩
  have hpath : p.val.1 = q.val.1 := ContinuousMap.ext fun ⟨t, y⟩ => by
    have h := congrFun (huniq t t.2) y
    simpa [pathFrom, max_eq_right t.2] using h
  apply Subtype.ext
  refine Prod.ext hpath (funext fun k => ContinuousMap.ext fun z => ?_)
  have hd : UniqueDiffOn ℝ HalfSpace := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hP := p.property.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp) hd z.2
  have hQ := q.property.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp) hd z.2
  rw [hpath] at hP
  exact (extendField_apply (p.val.2 k) z).symm.trans (hP.trans
    (hQ.symm.trans (extendField_apply (q.val.2 k) z)))

/-- Internal (#100; H7 measurable preparation). Choose the smooth flow jointly in the
measurable smooth initial data. -/
theorem measurable_smoothYMFlow_internal (S : YMHSetting n 𝔤 V) :
    ∀ {X : Type*} [MeasurableSpace X] (A : X → Torus2 → Conn),
      (∀ x, ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj)) →
      (∀ y, Measurable[_, borel Conn] (fun x => A x y)) →
      ∃ B : X → ℝ → Torus2 → Conn, (∀ x, IsSmoothYMFlowFrom S (A x) (B x)) ∧
        Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) := by
  intro X _ A hA hAm
  borelize Conn
  have : SecondCountableTopology Torus2 := inferInstance
  have : LocallyCompactSpace Torus2 := inferInstance
  have : FiniteDimensional ℝ Conn :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm
  have : SecondCountableTopology Conn := inferInstance
  have : CompleteSpace Conn := inferInstance
  have : SigmaCompactSpace HalfLine := isClosed_Ici.sigmaCompactSpace
  have : SigmaCompactSpace HalfSpace := (isClosed_Ici.prod isClosed_univ).sigmaCompactSpace
  have : PolishSpace (Paths Conn) := polishSpace_continuousFields
  have (k : ℕ) : FiniteDimensional ℝ (Lift [×k]→L[ℝ] Conn) :=
    taylorCoefficientFiniteDimensional k
  have hProper (k : ℕ) : ProperSpace (Lift [×k]→L[ℝ] Conn) :=
    FiniteDimensional.proper ℝ (Lift [×k]→L[ℝ] Conn)
  have (k : ℕ) : SecondCountableTopology (Lift [×k]→L[ℝ] Conn) :=
    @secondCountable_of_proper (Lift [×k]→L[ℝ] Conn) inferInstance (hProper k)
  have (k : ℕ) : CompleteSpace (Lift [×k]→L[ℝ] Conn) := inferInstance
  have (k : ℕ) : PolishSpace C(HalfSpace, Lift [×k]→L[ℝ] Conn) :=
    polishSpace_continuousFields (K := HalfSpace) (E := (Lift [×k]→L[ℝ] Conn))
  have : StandardBorelSpace (smoothTaylorGraph Conn) :=
    (measurableSet_taylorGraph (E := Conn)).standardBorel
  let a (x : X) : C(Torus2, Conn) :=
    ⟨A x, continuous_of_continuous_comp_torusProj (hA x).continuous⟩
  have ha : Measurable a := ContinuousMap.measurable_iff_eval.2 hAm
  choose p hp hpa using fun x => exists_smoothYMFlowGraph S (a x) (hA x)
  let G : Set (smoothTaylorGraph Conn) :=
    {z | IsYMFlowOn S (Ici 0) (pathFrom z.val.1)}
  have hinit : Measurable (initialSmoothPath (𝔤 := 𝔤)) := by
    refine ContinuousMap.measurable_iff_eval.2 fun y => ?_
    exact (ContinuousMap.measurable_eval (Y := Conn) ((⟨max 0 0, le_max_left _ _⟩ : HalfLine), y))
      |>.comp (measurable_fst.comp measurable_subtype_coe)
  have : SecondCountableTopology C(Torus2, Conn) := inferInstance
  have : MeasurableSpace.CountablyGenerated C(Torus2, Conn) := inferInstance
  have : MeasurableSpace.CountablySeparated C(Torus2, Conn) := inferInstance
  have hpm : Measurable p := by
    intro U hU
    have hImage := ((measurableSet_smoothYMFlowGraph S).inter hU).image_of_measurable_injOn
      hinit ((injOn_initialSmoothPath S).mono (inter_subset_left : G ∩ U ⊆ G))
    have hPre : p ⁻¹' U = a ⁻¹' (initialSmoothPath '' (G ∩ U)) := by
      ext x
      constructor
      · intro hx
        exact ⟨p x, ⟨hp x, hx⟩, hpa x⟩
      · rintro ⟨z, ⟨hzG, hzU⟩, hz⟩
        change p x ∈ U
        exact (injOn_initialSmoothPath S hzG (hp x) (hz.trans (hpa x).symm)) ▸ hzU
    exact hPre ▸ ha hImage
  refine ⟨fun x => pathFrom (p x).val.1, fun x => ⟨hp x, ?_⟩, ?_⟩
  · exact congrArg DFunLike.coe (hpa x)
  · have hm : Measurable (fun z : X × ℝ × Torus2 => (p z.1).val.1) :=
      measurable_fst.comp (measurable_subtype_coe.comp (hpm.comp measurable_fst))
    have ht : Continuous (fun t : ℝ => (⟨max 0 t, le_max_left _ _⟩ : HalfLine)) :=
      (continuous_const.max continuous_id).subtype_mk _
    have hz : Measurable (fun z : X × ℝ × Torus2 =>
        ((⟨max 0 z.2.1, le_max_left _ _⟩ : HalfLine), z.2.2)) :=
      (ht.measurable.comp measurable_snd.fst).prodMk measurable_snd.snd
    have hc : Continuous (fun w : Paths Conn × (HalfLine × Torus2) => w.1 w.2) :=
      continuous_eval
    exact hc.measurable.comp (hm.prodMk hz)

/-- Internal (#100; H7 measurable preparation). Recover the exact second time scale
from a measurable smooth flow. -/
theorem measurable_timeScale2_of_smooth_family_internal (S : YMHSetting n 𝔤 V) :
    ∀ {X : Type*} [MeasurableSpace X] (ε : ℝ) (_hε : 0 ≤ ε)
      (A : X → Torus2 → Conn) (B : X → ℝ → Torus2 → Conn),
      (∀ x, IsSmoothYMFlowFrom S (A x) (B x)) →
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) →
      Measurable (fun x => timeScale2 S ε (A x)) := by
  intro X _ ε hε A B hB hBm
  borelize Conn
  let τ (t : ℝ) : ℝ := if 0 < t then t else 1
  have hτ : Measurable τ := measurable_id.ite measurableSet_Ioi measurable_const
  have hτpos (t : ℝ) : τ t ∈ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]
    dsimp [τ]
    split <;> simp_all
  let u (p : (X × ℝ) × Torus2) (r : ℝ) := B p.1.1 (τ p.1.2 + r) p.2
  have hu (r : ℝ) : Measurable (fun p => u p r) :=
    hBm.comp (measurable_fst.fst.prodMk
      (((hτ.comp measurable_fst.snd).add_const r).prodMk measurable_snd))
  have hDeriv (p : (X × ℝ) × Torus2) :
      HasDerivAt (u p) (-covDivCurvature S (B p.1.1 (τ p.1.2)) p.2) 0 := by
    have hd := (hB p.1.1).1.2 _ (hτpos p.1.2) p.2
    have hd' : HasDerivAt (fun s => B p.1.1 s p.2)
        (-covDivCurvature S (B p.1.1 (τ p.1.2)) p.2) (τ p.1.2 + 0) := by
      simpa only [add_zero] using hd
    exact hd'.comp_const_add (τ p.1.2) 0
  have hDm : Measurable (fun p : (X × ℝ) × Torus2 => ‖deriv (u p) 0‖ₑ ^ 2) :=
    (measurable_deriv_zero_of_differentiableAt hu
      (fun p => (hDeriv p).differentiableAt)).enorm.pow_const 2
  refine measurable_timeScale2_of_dissipation_internal S ε hε A B hB fun q => ?_
  let f (p : (X × ℝ) × Torus2) : ℝ≥0∞ := ‖deriv (u p) 0‖ₑ ^ 2
  have hEq (x : X) :
      (∫⁻ t in Icc (0 : ℝ) (q : ℝ), ∫⁻ y, ‖covDivCurvature S (B x t) y‖ₑ ^ 2) =
        ∫⁻ t in Ioc (0 : ℝ) (q : ℝ), ∫⁻ y, f ((x, t), y) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    apply lintegral_congr
    intro y
    have htd : τ t = t := ite_eq_left ht.1
    change ‖covDivCurvature S (B x t) y‖ₑ ^ 2 = ‖deriv (u ((x, t), y)) 0‖ₑ ^ 2
    rw [(hDeriv ((x, t), y)).deriv]
    change _ = ‖-covDivCurvature S (B x (τ t)) y‖ₑ ^ 2
    rw [htd, enorm_neg]
  simp_rw [hEq]
  exact (hDm.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
    (ν := volume.restrict (Ioc 0 (q : ℝ)))

end YangMillsGlobal

end
