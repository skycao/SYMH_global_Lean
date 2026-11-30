/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.Heat.StationaryMehlerLocalized
public import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity
public import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.Heat.ParametrixInitialTrace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc

/-! # Weak initial trace of the localized Mehler remainder

Compactly supported plane tests descend continuously through the centred-cell lift.
Their descended torus integrals agree with the plane integrals. The actual transported
curvature column and the stationary model have the same weak initial trace on these tests. -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

/-- A continuous plane test supported near the centre of the cell descends to the torus. -/
theorem continuous_comp_centredCellLift_sub {F : Type*} [TopologicalSpace F] [Zero F]
    (y : Fin 2 → ℝ) {f : (Fin 2 → ℝ) → F} (hf : Continuous f)
    (hsupp : tsupport f ⊆ Metric.closedBall 0 (1 / 10)) :
    Continuous (fun θ : Torus2 => f (centredCellLift y θ - y)) := by
  apply torusProj_isOpenQuotientMap.continuous_comp_iff.mp
  change Continuous (fun x : Fin 2 → ℝ => f (centredCellLift y (torusProj x) - y))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 1 / 10 < ‖torusProj x - torusProj y‖
  · have hd : Continuous (fun z : Fin 2 → ℝ => ‖torusProj z - torusProj y‖) :=
      (torusProj_isOpenQuotientMap.continuous.sub continuous_const).norm
    apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq
    filter_upwards [(hd.tendsto x).eventually (lt_mem_nhds hx)] with z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hb := mem_closedBall_zero_iff.mp (hsupp hm)
    rw [norm_centredCellLift_sub] at hb
    exact (not_lt_of_ge hb) hz
  · let x' := centredCellLift y (torusProj x)
    have hn : ‖x' - y‖ ≤ 1 / 10 := by
      dsimp only [x']
      rw [norm_centredCellLift_sub]
      exact not_lt.mp hx
    have hδ : ∀ i, |(x' - y) i| < Real.pi := fun i =>
      calc |(x' - y) i| = ‖(x' - y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x' - y‖ := norm_le_pi_norm _ i
        _ ≤ 1 / 10 := hn
        _ < Real.pi := by linarith [Real.pi_gt_three]
    have hloc := eventually_centredCellLift_torusProj (y := y) hδ
    rw [show y + (x' - y) = x' by simp] at hloc
    have hproj : torusProj x' = torusProj x := torusProj_centredCellLift y _
    have hshift : Tendsto (fun z : Fin 2 → ℝ => z - (x - x')) (𝓝 x) (𝓝 x') :=
      (continuous_id.sub continuous_const).tendsto' x x' (sub_sub_cancel _ _)
    have haff : Continuous (fun z : Fin 2 → ℝ => z - (x - x') - y) :=
      (continuous_id.sub continuous_const).sub continuous_const
    apply (hf.comp haff).continuousAt.congr_of_eventuallyEq
    filter_upwards [hshift.eventually hloc] with z hz
    have hz' : centredCellLift y (torusProj z) = z - (x - x') := by
      rw [← torusProj_sub_sub_of_eq hproj z]
      exact hz
    simp only [Function.comp_apply, hz']

/-- Descent of a jointly continuous family is continuous in the topology of uniform convergence
on the compact torus. -/
theorem continuous_centredCellLift_tests {A F : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace F] [Zero F] (y : Fin 2 → ℝ)
    {f : A → (Fin 2 → ℝ) → F} (hf : Continuous (Function.uncurry f))
    (hsupp : ∀ a, tsupport (f a) ⊆ Metric.closedBall 0 (1 / 10)) :
    Continuous (fun a : A => (⟨fun θ : Torus2 => f a (centredCellLift y θ - y),
      continuous_comp_centredCellLift_sub y
        (hf.comp (continuous_const.prodMk continuous_id)) (hsupp a)⟩ : C(Torus2, F))) := by
  let G : C((Fin 2 → ℝ), C(A, F)) :=
    (⟨fun p => f p.2 p.1, hf.comp continuous_swap⟩ : C((Fin 2 → ℝ) × A, F)).curry
  have hG : tsupport (G : (Fin 2 → ℝ) → C(A, F)) ⊆ Metric.closedBall 0 (1 / 10) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hn
    have hzero : G z = 0 := by
      apply ContinuousMap.ext
      intro a
      change f a z = 0
      exact image_eq_zero_of_notMem_tsupport (fun h => hn (hsupp a h))
    exact hz hzero
  let H : C(Torus2, C(A, F)) :=
    ⟨fun θ => G (centredCellLift y θ - y), continuous_comp_centredCellLift_sub y G.continuous hG⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact H.uncurry.continuous.comp continuous_swap

/-- Translated period cell: the covering map sends volume on the cell centred at `y`
to the volume of the torus. -/
theorem measurePreserving_torusProj_centredCell (y : Fin 2 → ℝ) :
    MeasurePreserving torusProj
      ((volume : Measure (Fin 2 → ℝ)).restrict
        (Set.univ.pi fun i => Ioc (y i - Real.pi) (y i - Real.pi + 2 * Real.pi)))
      (volume : Measure Torus2) := by
  let P : ℝ := 2 * Real.pi
  let _ : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩
  have h :=
    measurePreserving_pi
      (fun i : Fin 2 => (volume : Measure ℝ).restrict (Ioc (y i - Real.pi) (y i - Real.pi + P)))
      (fun _ : Fin 2 => (volume : Measure (AddCircle P)))
      (f := fun _ x => (x : AddCircle P))
      (fun i => AddCircle.measurePreserving_mk P (y i - Real.pi))
  rw [← Measure.restrict_pi_pi] at h
  exact h

/-- On the cell `|zᵢ| ≤ π` the plane sup-norm is controlled by the torus sup-norm. -/
private theorem norm_le_of_norm_torusProj_le {z : Fin 2 → ℝ} (hz : ∀ i, |z i| ≤ Real.pi)
    (h : ‖torusProj z‖ ≤ 1 / 10) : ‖z‖ ≤ 1 / 10 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  have h1 : ‖(z i : AddCircle (2 * Real.pi))‖ ≤ 1 / 10 := (norm_le_pi_norm (torusProj z) i).trans h
  have h2 : ‖(z i : AddCircle (2 * Real.pi))‖ = |z i| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [hz i])
  simpa only [Real.norm_eq_abs, ← h2] using h1

/-- **Torus-to-plane descent.** The torus integral of a continuous function supported in the
small torus ball around `torusProj y` is the plane integral of its lift over the closed ball
of radius `1/10` around `0`. -/
theorem integral_torus_eq_integral_closedBall_lift {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Fin 2 → ℝ) {g : Torus2 → F} (hg : Continuous g)
    (hsupp : ∀ θ : Torus2, 1 / 10 < ‖θ - torusProj y‖ → g θ = 0) :
    ∫ θ : Torus2, g θ =
      ∫ z in Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10), g (torusProj (y + z)) := by
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i => Ioc (y i - Real.pi) (y i - Real.pi + 2 * Real.pi)
  have hcell := measurePreserving_torusProj_centredCell y
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have h1 : (∫ θ : Torus2, g θ) = ∫ x in box, g (torusProj x) := by
    calc (∫ θ : Torus2, g θ)
        = ∫ θ, g θ ∂(Measure.map torusProj ((volume : Measure (Fin 2 → ℝ)).restrict box)) := by
          rw [hcell.map_eq]
      _ = ∫ x, g (torusProj x) ∂((volume : Measure (Fin 2 → ℝ)).restrict box) :=
          integral_map hcell.measurable.aemeasurable hg.aestronglyMeasurable
  have hadd : MeasurePreserving (fun z : Fin 2 → ℝ => y + z) volume volume :=
    measurePreserving_add_left volume y
  have hemb : MeasurableEmbedding (fun z : Fin 2 → ℝ => y + z) :=
    (MeasurableEquiv.addLeft y).measurableEmbedding
  have h2 : (∫ x in box, g (torusProj x)) =
      ∫ z in (fun z : Fin 2 → ℝ => y + z) ⁻¹' box, g (torusProj (y + z)) :=
    (hadd.setIntegral_preimage_emb hemb (fun x => g (torusProj x)) box).symm
  have hball : Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10) ⊆
      (fun z : Fin 2 → ℝ => y + z) ⁻¹' box := by
    intro z hz i _
    have hzi : |z i| ≤ 1 / 10 := by
      have := (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
      rwa [Real.norm_eq_abs] at this
    have := abs_le.mp hzi
    simp only [Pi.add_apply]
    constructor <;> linarith [Real.pi_gt_three]
  have h3 : (∫ z in (fun z : Fin 2 → ℝ => y + z) ⁻¹' box, g (torusProj (y + z))) =
      ∫ z in Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10), g (torusProj (y + z)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hbox.preimage hemb.measurable)
      hball fun z hz => ?_
    obtain ⟨hzb, hzn⟩ := hz
    apply hsupp
    by_contra hle
    apply hzn
    rw [mem_closedBall_zero_iff]
    have hsub : torusProj (y + z) - torusProj y = torusProj z := by
      ext i
      change ((y i + z i : ℝ) : AddCircle (2 * Real.pi)) - (y i : AddCircle (2 * Real.pi)) =
        (z i : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_add]; abel
    rw [hsub] at hle
    refine norm_le_of_norm_torusProj_le (fun i => ?_) (not_lt.mp hle)
    have hi := hzb i (mem_univ _)
    simp only [Pi.add_apply] at hi
    rw [abs_le]
    constructor <;> linarith [hi.1, hi.2]
  rw [h1, h2, h3]

/-- Integrating a supported plane test after centred-cell descent recovers its plane integral. -/
theorem integral_torus_comp_centredCellLift_sub {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Fin 2 → ℝ) {f : (Fin 2 → ℝ) → F} (hf : Continuous f)
    (hsupp : tsupport f ⊆ Metric.closedBall 0 (1 / 10)) :
    (∫ θ : Torus2, f (centredCellLift y θ - y)) = ∫ z, f z := by
  let g (θ : Torus2) := f (centredCellLift y θ - y)
  have hg : Continuous g := continuous_comp_centredCellLift_sub y hf hsupp
  have hg0 (θ : Torus2) (hθ : 1 / 10 < ‖θ - torusProj y‖) : g θ = 0 := by
    change f (centredCellLift y θ - y) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hb := mem_closedBall_zero_iff.mp (hsupp hm)
    rw [norm_centredCellLift_sub] at hb
    exact (not_lt_of_ge hb) hθ
  rw [show (fun θ : Torus2 => f (centredCellLift y θ - y)) = g from rfl,
    integral_torus_eq_integral_closedBall_lift y hg hg0]
  refine (setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hz' => hz (hsupp hz'))
  have hzπ (i : Fin 2) : |z i| < Real.pi :=
    calc |z i| = ‖z i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z‖ := norm_le_pi_norm z i
      _ ≤ 1 / 10 := mem_closedBall_zero_iff.mp hz
      _ < Real.pi := by linarith [Real.pi_gt_three]
  have hlift : centredCellLift y (torusProj (y + z)) = y + z := by
    apply centredCellLift_torusProj
    intro i
    have h := abs_lt.mp (hzπ i)
    simp only [Pi.add_apply]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [g, hlift, add_sub_cancel_left]

section TimeZero

/-- Extend the descended family off the closed time slab by projection onto the slab. -/
private theorem exists_continuous_centredCellTest_extension {F : Type*}
    [TopologicalSpace F] [Zero F] (y : Fin 2 → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {Φ : ℝ → (Fin 2 → ℝ) → F} (hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ))
    (hΦs : ∀ t, tsupport (Φ t) ⊆ Metric.closedBall 0 (1 / 10)) :
    ∃ f : ℝ → C(Torus2, F), Continuous f ∧
      ∀ t ∈ Icc 0 T, ∀ x : Torus2, f t x = Φ t (centredCellLift y x - y) := by
  let I := Icc (0 : ℝ) T
  have hΦI : Continuous (Function.uncurry fun (t : I) z => Φ (t : ℝ) z) :=
    hΦ.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  let F₀ (t : I) : C(Torus2, F) :=
    ⟨fun x => Φ (t : ℝ) (centredCellLift y x - y), continuous_comp_centredCellLift_sub y
      (hΦI.comp (continuous_const.prodMk continuous_id)) (hΦs t)⟩
  have hF₀ : Continuous F₀ := continuous_centredCellLift_tests y hΦI (fun t => hΦs t)
  refine ⟨fun t => F₀ (projIcc 0 T hT t), hF₀.comp continuous_projIcc, fun t ht x => ?_⟩
  change Φ (projIcc 0 T hT t : ℝ) (centredCellLift y x - y) = _
  rw [projIcc_of_mem hT ht]

private theorem continuous_timeSlice {F : Type*} [TopologicalSpace F]
    {Φ : ℝ → (Fin 2 → ℝ) → F} {I : Set ℝ} {t : ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (I ×ˢ univ)) (ht : t ∈ I) :
    Continuous (Φ t) :=
  hΦ.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuousOn_timeZeroLocalizedRayTransport
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
        (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y
        p.1 (torusProj p.2)) (Icc 0 T ×ˢ univ) := by
  apply continuousOn_clm_apply.mpr
  intro w
  simpa only [localizedRayTransportOperator, localizedRayTransportField, smul_apply, sub_zero]
    using continuousOn_localizedRayTransportField_torusProj_lagWalls
      (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1 y hT w hψ hρ hψρ

private theorem localizedRayTransportOperator_timeZero_pole_apply
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ0 : ψ 0 = 1) (w : OneFormVal 𝔤) :
    localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y 0
      (torusProj y) w = w := by
  have hy : centredCellLift y (torusProj y) = y := centredCellLift_torusProj fun i =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [localizedRayTransportOperator, hy, sub_self, hψ0, one_smul]
  obtain ⟨M, -, hM⟩ := exists_norm_transportAlongRay_apply_sub_self_le
    (oneFormDiagonalAction S.bracket)
    (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn
  have hzero : (0 : ℝ) ∈ Icc 0 (T - 0) := by simp only [sub_zero]; exact ⟨le_rfl, hT.le⟩
  have h := hM y 0 hzero w
  simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, zero_mul, norm_le_zero_iff,
    sub_eq_zero] using h

/-- The actual transported time-zero curvature column pairs with a moving plane test
asymptotically by evaluating its time-zero value at the pole. The cutoff makes the
pairings on the positive slab integrable. -/
theorem integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace_moving
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hχ0 : χ 0 = 1) {φ : ℝ → (Fin 2 → ℝ) → OneFormVal 𝔤}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    Tendsto (fun t => ∫ z, inner ℝ (φ t z) (χ z • v t z)) (𝓝[>] 0) (𝓝 (inner ℝ (φ 0 0) e)) ∧
      ∀ t ∈ Ioc 0 T, Integrable (fun z => inner ℝ (φ t z) (χ z • v t z)) volume := by
  intro _ P v
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z • φ t z
  let Φ (t : ℝ) (z : Fin 2 → ℝ) := P t (torusProj (y + z)) (g t z)
  have hP := continuousOn_timeZeroLocalizedRayTransport S hT hB y hψ hρ hψρ
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2)) :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hmaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2))
        (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
    exact (hP.comp hmap.continuousOn hmaps).clm_apply
      ((hχ.comp continuous_snd).continuousOn.smul hφ)
  have hΦs (t : ℝ) : tsupport (Φ t) ⊆ Metric.closedBall 0 (1 / 10) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hn
    have hzχ : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hχs h))
    exact hz (by simp only [Φ, g, hzχ, zero_smul, map_zero])
  obtain ⟨f, hfc, hfEq⟩ := exists_continuous_centredCellTest_extension y hT.le hΦ hΦs
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hfc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy : centredCellLift y (torusProj y) = y := centredCellLift_torusProj fun i =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf0 : f 0 (torusProj y) = φ 0 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [hfEq 0 h0, hy, sub_self]
    simp only [Φ, g, hχ0, one_smul, add_zero]
    exact localizedRayTransportOperator_timeZero_pole_apply S hT hB y hψ0 (φ 0 0)
  let Q (t : ℝ) (z : Fin 2 → ℝ) :=
    Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e
  let A (t : ℝ) (z : Fin 2 → ℝ) := inner ℝ (Φ t z) (Q t z)
  have hPair (t : ℝ) (z : Fin 2 → ℝ) : inner ℝ (φ t z) (χ z • v t z) = A t z := by
    simp only [v, A, Φ, g, Q, real_inner_smul_right, map_smul, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right]
  have hAs (t : ℝ) : tsupport (A t) ⊆ Metric.closedBall 0 (1 / 10) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hn
    have hzΦ : Φ t z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hΦs t h))
    exact hz (by simp only [A, hzΦ, inner_zero_left])
  have hAc (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (A t) := by
    have hQ : Continuous (Q t) :=
      (((Proofs.contDiff_curvatureKernelTimeZeroTrace S hB hq ht).continuous).comp
        (continuous_const.prodMk (continuous_const.add continuous_id))).clm_apply continuous_const
    have hΦt := continuous_timeSlice hΦ (Ioc_subset_Icc_self ht)
    exact hΦt.inner hQ
  refine ⟨?_, fun t ht => ?_⟩
  · have h := Proofs.tendsto_integral_inner_curvatureKernelTimeZeroTrace S hT hB hq hf
        (torusProj y) e
    rw [hf0] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    have hp (x : Torus2) : torusProj (y + (centredCellLift y x - y)) = x := by
      rw [add_sub_cancel, torusProj_centredCellLift]
    calc
      _ = ∫ x : Torus2, A t (centredCellLift y x - y) :=
        integral_congr_ae (Eventually.of_forall fun x => by
          rw [hfEq t (Ioc_subset_Icc_self ht) x]
          simp only [A, Q, hp])
      _ = ∫ z, A t z := integral_torus_comp_centredCellLift_sub y (hAc t ht) (hAs t)
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => (hPair t z).symm)
  · have hcompact : HasCompactSupport (A t) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hAs t)
    simpa only [hPair] using (hAc t ht).integrable_of_hasCompactSupport hcompact

/-- The fixed-test form of the transported time-zero curvature column trace. -/
theorem integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hχ0 : χ 0 = 1) {φ : (Fin 2 → ℝ) → OneFormVal 𝔤} (hφ : Continuous φ) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    Tendsto (fun t => ∫ z, inner ℝ (φ z) (χ z • v t z)) (𝓝[>] 0) (𝓝 (inner ℝ (φ 0) e)) ∧
      ∀ t ∈ Ioc 0 T, Integrable (fun z => inner ℝ (φ z) (χ z • v t z)) volume :=
  integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace_moving
    S hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 (φ := fun _ z => φ z)
    (hφ.comp continuous_snd).continuousOn

/-- The actual localized Mehler remainder has zero weak initial trace. The transported
time-zero curvature column and the symmetric zero-pole model have the same weak trace
against every compactly supported continuous plane test (L5705–5723 and L5965–5973). -/
theorem tendsto_integral_inner_cutoff_transportConjugated_sub_stationaryMehlerF_zero
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hχ0 : χ 0 = 1) {φ : (Fin 2 → ℝ) → OneFormVal 𝔤} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    let X := curvature S (B 0) (torusProj y) 0 1
    Tendsto (fun t => ∫ z, inner ℝ (φ z)
        (χ z • (v t z - stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z e)))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ P v X
  let M (t : ℝ) (z : Fin 2 → ℝ) := stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z • M t z (φ z)
  have hg (t : ℝ) : Integrable (g t) volume := by
    have hM : Continuous (M t) :=
      continuous_clm_apply.mpr fun w => (contDiff_stationaryMehlerF_column
        (S.inner_bracket_left X) t w).continuous
    have hgs : HasCompactSupport (g t) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        ((tsupport_smul_subset_left χ (fun z => M t z (φ z))).trans hχs)
    exact (hχ.smul (hM.clm_apply hφ)).integrable_of_hasCompactSupport hgs
  have hPair (t : ℝ) (z : Fin 2 → ℝ) :
      inner ℝ e (g t z) = inner ℝ (φ z) (χ z • M t z e) := by
    simp only [g, real_inner_smul_right]
    rw [← real_inner_comm e (M t z (φ z)), ← inner_stationaryMehlerF_comm
      (S.inner_bracket_left X) t z (φ z) e]
  have hModelInt (t : ℝ) : Integrable (fun z => inner ℝ (φ z) (χ z • M t z e)) volume :=
    ((hg t).const_inner e).congr (Eventually.of_forall (hPair t))
  have hModel : Tendsto (fun t => ∫ z, inner ℝ (φ z) (χ z • M t z e))
      (𝓝[>] 0) (𝓝 (inner ℝ (φ 0) e)) := by
    have hInner : Continuous (fun w : OneFormVal 𝔤 => inner ℝ e w) :=
      continuous_const.inner continuous_id
    rw [← real_inner_comm (φ 0) e]
    refine ((hInner.tendsto (φ 0)).comp
      (tendsto_integral_cutoff_stationaryMehlerF (S.inner_bracket_left X) hχ hχ0 hφ hφc)).congr' ?_
    refine Eventually.of_forall fun t => ?_
    change inner ℝ e (∫ z, g t z) = _
    rw [← integral_inner (hg t) e]
    exact integral_congr_ae (Eventually.of_forall (hPair t))
  obtain ⟨hActual, hActualInt⟩ :=
    integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace
      S hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hφ
  have hDiff := hActual.sub hModel
  rw [sub_self] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  change (∫ z, inner ℝ (φ z) (χ z • v t z)) -
    (∫ z, inner ℝ (φ z) (χ z • M t z e)) = _
  rw [← integral_sub (hActualInt t ht) (hModelInt t)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [v, P, M, smul_sub, inner_sub_right])

/-- Uniform continuity at the lower endpoint for a family supported in the centred ball. -/
private theorem exists_continuousTest_uniform_error {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {g : ℝ → (Fin 2 → ℝ) → E}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ))
    (hgs : ∀ t, tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10)) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Icc 0 T, ∀ z, ‖g t z - g 0 z‖ ≤ δ t := by
  obtain ⟨F, hF, hEq⟩ := exists_continuous_centredCellTest_extension 0 hT hg hgs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨fun t => ‖F t - F 0‖, ?_, fun t ht z => ?_⟩
  · have hC : Continuous (fun t => ‖F t - F 0‖) := (hF.sub continuous_const).norm
    have h : Tendsto (fun t => ‖F t - F 0‖) (𝓝[>] 0) (𝓝 ‖F 0 - F 0‖) :=
      (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_self, norm_zero] using h
  · by_cases hz : z ∈ Metric.closedBall 0 (1 / 10)
    · have hnorm (i : Fin 2) : |z i| ≤ 1 / 10 :=
        (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
      have hw : centredCellLift 0 (torusProj z) = z := by
        apply centredCellLift_torusProj
        intro i
        have hi := abs_le.mp (hnorm i)
        simp only [Pi.zero_apply, zero_add, zero_sub]
        exact ⟨by linarith [Real.pi_gt_three, hi.1], by linarith [Real.pi_gt_three, hi.2]⟩
      simpa only [ContinuousMap.sub_apply, hEq t ht, hEq 0 h0, hw, sub_zero] using
        ContinuousMap.norm_coe_le_norm (F t - F 0) (torusProj z)
    · have hzero (s : ℝ) : g s z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hz (hgs s hs))
      simp only [hzero, sub_self, norm_zero, norm_nonneg]

private theorem integrable_stationaryMehlerF_apply_supported
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    (t : ℝ) {g : (Fin 2 → ℝ) → OneFormVal E} (hg : Continuous g)
    (hgs : tsupport g ⊆ Metric.closedBall 0 (1 / 10)) :
    Integrable (fun z => stationaryMehlerF X hX t z (g z)) volume := by
  have hM : Continuous (stationaryMehlerF X hX t) :=
    continuous_clm_apply.mpr fun w => (contDiff_stationaryMehlerF_column hX t w).continuous
  refine (hM.clm_apply hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)) fun z hz => ?_)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hgs h)), map_zero]

/-- The stationary model also has its Dirac trace against moving supported tests.
The norm difference is bounded using the scalar Gaussian majorant and its mass. -/
private theorem tendsto_integral_stationaryMehlerF_moving
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    {T : ℝ} (hT : 0 < T) {g : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ))
    (hgs : ∀ t, tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10)) :
    Tendsto (fun t => ∫ z, stationaryMehlerF X hX t z (g t z)) (𝓝[>] 0) (𝓝 (g 0 0)) := by
  let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let M := stationaryMehlerF X hX
  let amp (t : ℝ) := Real.exp (2 * ‖X.toContinuousLinearMap‖ * t)
  let H (t : ℝ) := ∫ z, M t z (g t z)
  let H₀ (t : ℝ) := ∫ z, M t z (g 0 z)
  obtain ⟨δ, hδ, hδbound⟩ := exists_continuousTest_uniform_error hT.le hg hgs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hgc : HasCompactSupport (g 0) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hgs 0)
  have hFixed : Tendsto H₀ (𝓝[>] 0) (𝓝 (g 0 0)) :=
    tendsto_integral_stationaryMehlerF hX (continuous_timeSlice hg h0) hgc
  have hMass : Tendsto (fun t => ∫ z, mehlerKernel 0 t z) (𝓝[>] 0) (𝓝 1) := by
    simpa only [smul_eq_mul, mul_one] using tendsto_integral_mehlerKernel_smul 0
      (g := fun _ => (1 : ℝ)) continuous_const (M := 1) (fun _ => by simp)
  have hAmp : Tendsto amp (𝓝[>] 0) (𝓝 1) := by
    have ha : Continuous amp := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa only [amp, mul_zero, Real.exp_zero] using (ha.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hBound : Tendsto (fun t => (amp t * δ t) * ∫ z, mehlerKernel 0 t z)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hAmp.mul hδ).mul hMass
  have hError : Tendsto (fun t => H t - H₀ t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hBound
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    have hti := Ioc_subset_Icc_self ht
    have htInt := integrable_stationaryMehlerF_apply_supported hX t
      (continuous_timeSlice hg hti) (hgs t)
    have h0Int := integrable_stationaryMehlerF_apply_supported hX t
      (continuous_timeSlice hg h0) (hgs 0)
    have hHeat : Integrable (mehlerKernel 0 t) := by
      simpa only [smul_eq_mul, mul_one] using integrable_mehlerKernel_smul 0 ht.1
        (g := fun _ => (1 : ℝ)) continuous_const (M := 1) (fun _ => by simp)
    change ‖(∫ z, M t z (g t z)) - ∫ z, M t z (g 0 z)‖ ≤ _
    rw [← integral_sub htInt h0Int]
    simp only [← map_sub]
    calc
      _ ≤ ∫ z, ‖M t z (g t z - g 0 z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (amp t * δ t) * mehlerKernel 0 t z := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (hHeat.const_mul _) (Eventually.of_forall fun z => ?_)
        change ‖M t z (g t z - g 0 z)‖ ≤ (amp t * δ t) * mehlerKernel 0 t z
        rw [mul_right_comm (amp t)]
        exact (((M t z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (norm_stationaryMehlerF_le hX ht.1 z) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hδbound t hti z)
            (mul_nonneg (Real.exp_nonneg _) (mehlerKernel_pos 0 ht.1 z).le))
      _ = _ := integral_const_mul _ _
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, H, M] using hError.add hFixed

/-- The actual localized Mehler remainder has zero lower trace against every jointly
continuous moving plane test on the closed slab. The spatial cutoff restricts the
pairing to one compact set (L5969–5973). -/
theorem tendsto_integral_inner_cutoff_transportConjugated_sub_stationaryMehlerF_zero_moving
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hχ0 : χ 0 = 1) {φ : ℝ → (Fin 2 → ℝ) → OneFormVal 𝔤}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    let X := curvature S (B 0) (torusProj y) 0 1
    Tendsto (fun t => ∫ z, inner ℝ (φ t z)
        (χ z • (v t z - stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z e)))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ P v X
  let M := stationaryMehlerF (S.bracket X) (S.inner_bracket_left X)
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z • φ t z
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ) :=
    (hχ.comp continuous_snd).continuousOn.smul hφ
  have hgs (t : ℝ) : tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10) :=
    (tsupport_smul_subset_left χ (φ t)).trans hχs
  have hInt (t : ℝ) (ht : t ∈ Ioc 0 T) : Integrable (fun z => M t z (g t z)) volume :=
    integrable_stationaryMehlerF_apply_supported (S.inner_bracket_left X) t
      (continuous_timeSlice hg (Ioc_subset_Icc_self ht)) (hgs t)
  have hPair (t : ℝ) (z : Fin 2 → ℝ) :
      inner ℝ e (M t z (g t z)) = inner ℝ (φ t z) (χ z • M t z e) := by
    simp only [g, map_smul, real_inner_smul_right]
    rw [← real_inner_comm e (M t z (φ t z)), ← inner_stationaryMehlerF_comm
      (S.inner_bracket_left X) t z (φ t z) e]
  have hModelInt (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (fun z => inner ℝ (φ t z) (χ z • M t z e)) volume :=
    ((hInt t ht).const_inner e).congr (Eventually.of_forall (hPair t))
  have hModel : Tendsto (fun t => ∫ z, inner ℝ (φ t z) (χ z • M t z e))
      (𝓝[>] 0) (𝓝 (inner ℝ (φ 0 0) e)) := by
    have hInner : Continuous (fun w : OneFormVal 𝔤 => inner ℝ e w) :=
      continuous_const.inner continuous_id
    rw [← real_inner_comm (φ 0 0) e]
    have h := (hInner.tendsto (g 0 0)).comp
      (tendsto_integral_stationaryMehlerF_moving (S.inner_bracket_left X) hT hg hgs)
    simp only [g, hχ0, one_smul] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    change inner ℝ e (∫ z, M t z (g t z)) = _
    rw [← integral_inner (hInt t ht) e]
    exact integral_congr_ae (Eventually.of_forall (hPair t))
  obtain ⟨hActual, hActualInt⟩ :=
    integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace_moving
      S hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hφ
  have hDiff := hActual.sub hModel
  rw [sub_self] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  change (∫ z, inner ℝ (φ t z) (χ z • v t z)) -
    (∫ z, inner ℝ (φ t z) (χ z • M t z e)) = _
  rw [← integral_sub (hActualInt t ht) (hModelInt t ht)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [v, P, M, smul_sub, inner_sub_right])

private theorem continuousOn_mehlerKernel_positive (ν : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => mehlerKernel ν p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have ha : ContinuousOn (mehlerAmp ν) (Ioi 0) := fun _ ht =>
    (hasDerivAt_mehlerAmp ν ht).continuousAt.continuousWithinAt
  have hb : ContinuousOn (mehlerRate ν) (Ioi 0) := fun _ ht =>
    (hasDerivAt_mehlerRate ν ht).continuousAt.continuousWithinAt
  have htime : MapsTo (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ) (Ioi 0 ×ˢ univ) (Ioi 0) :=
    fun _ hp => hp.1
  have hrate := hb.comp continuous_fst.continuousOn htime
  have hspace : Continuous (fun p : ℝ × (Fin 2 → ℝ) => planeSq p.2) :=
    continuous_planeSq.comp continuous_snd
  exact (ha.comp continuous_fst.continuousOn htime).mul
    (Real.continuous_exp.comp_continuousOn (hrate.mul hspace.continuousOn).neg)

private theorem continuousOn_stationaryMehlerFTheta_backward_test
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    (b : ℝ) (x₁ : Fin 2 → ℝ) (w : OneFormVal E) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => stationaryMehlerFTheta X hX p.1 x₁ b p.2 w)
      (Iio b ×ˢ univ) := by
  simp only [stationaryMehlerFTheta_apply]
  refine continuousOn_finsetSum _ fun i _ => ?_
  let ν := rotEigVal X hX i
  let e := rotEigBasis X hX i
  have hLag : Continuous (fun p : ℝ × (Fin 2 → ℝ) => b - p.1) :=
    continuous_const.sub continuous_fst
  have hArg : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x₁)) :=
    hLag.prodMk (continuous_snd.sub continuous_const)
  have hMaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x₁))
      (Iio b ×ˢ univ) (Ioi 0 ×ˢ univ) := fun _ h => ⟨sub_pos.mpr h.1, mem_univ _⟩
  have hKernel := (continuousOn_mehlerKernel_positive ν).comp hArg.continuousOn hMaps
  have hExp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => Real.exp (2 * ν * (b - p.1))) :=
    Real.continuous_exp.comp (continuous_const.mul hLag)
  let ang (p : ℝ × (Fin 2 → ℝ)) := ν / 2 * (p.2 0 * x₁ 1 - p.2 1 * x₁ 0)
  have hAng : Continuous ang := continuous_const.mul
    ((((continuous_apply (0 : Fin 2)).comp continuous_snd).mul continuous_const).sub
      (((continuous_apply (1 : Fin 2)).comp continuous_snd).mul continuous_const))
  have hc : Continuous (fun p => Real.cos (ang p) • e) :=
    (Real.continuous_cos.comp hAng).smul (continuous_const (y := e))
  have hs : Continuous (fun p => Real.sin (ang p) • blockJ e) :=
    (Real.continuous_sin.comp hAng).smul (continuous_const (y := blockJ e))
  have hPhase : Continuous (fun p => inner ℝ e w •
      (Real.cos (ang p) • e - Real.sin (ang p) • blockJ e)) :=
    (continuous_const (y := inner ℝ e w)).smul (hc.sub hs)
  exact (hExp.continuousOn.mul hKernel).smul hPhase.continuousOn

private theorem continuous_stationaryMehlerFTheta_clamped_test
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    {b : ℝ} (hb : 0 < b) (x₁ : Fin 2 → ℝ) (w : OneFormVal E) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryMehlerFTheta X hX (min p.1 (b / 2)) x₁ b p.2 w) := by
  let f (p : ℝ × (Fin 2 → ℝ)) := (min p.1 (b / 2), p.2)
  have hf : Continuous f := (continuous_fst.min continuous_const).prodMk continuous_snd
  have hmaps (p : ℝ × (Fin 2 → ℝ)) : f p ∈ Iio b ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨(min_le_right p.1 (b / 2)).trans_lt (half_lt_self hb), mem_univ _⟩
  have h := (continuousOn_stationaryMehlerFTheta_backward_test hX b x₁ w).comp_continuous hf hmaps
  simpa only [Function.comp_def, f] using h

/-- The lower boundary term in the phased Mehler Duhamel pairing vanishes.
The backward test is continuous with positive lag on a closed lower time slab. -/
theorem tendsto_integral_inner_phased_test_localizedMehlerRemainder_zero
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hχ0 : χ 0 = 1) {b : ℝ} (hb : 0 < b) (x₁ : Fin 2 → ℝ) (w : OneFormVal 𝔤) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    let X := curvature S (B 0) (torusProj y) 0 1
    Tendsto (fun t => ∫ z,
        inner ℝ (stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) t x₁ b z w)
          (χ z • (v t z - stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z e)))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ P v X
  let φ (t : ℝ) (z : Fin 2 → ℝ) :=
    stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) (min t (b / 2)) x₁ b z w
  have hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) :=
    (continuous_stationaryMehlerFTheta_clamped_test
      (S.inner_bracket_left X) hb x₁ w).continuousOn
  have h : Tendsto (fun t => ∫ z, inner ℝ (φ t z)
        (χ z • (v t z - stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z e)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_inner_cutoff_transportConjugated_sub_stationaryMehlerF_zero_moving
      S hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hφ
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with t ht
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [φ, min_eq_left ht.2])

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuousOn_timeZeroLocalizedRayTransportSkew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportOperator (oneFormDiagonalAction act)
        (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y
        p.1 (torusProj p.2)) (Icc 0 T ×ˢ univ) := by
  apply continuousOn_clm_apply.mpr
  intro w
  simpa only [localizedRayTransportOperator, localizedRayTransportField, smul_apply, sub_zero]
    using continuousOn_localizedRayTransportField_torusProj_lagWalls
      (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew)
      hB.1 y hT w hψ hρ hψρ

private theorem localizedRayTransportOperator_timeZero_pole_apply_skew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ0 : ψ 0 = 1) (w : OneFormVal E) :
    localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y 0
      (torusProj y) w = w := by
  have hy : centredCellLift y (torusProj y) = y := centredCellLift_torusProj fun i =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [localizedRayTransportOperator, hy, sub_self, hψ0, one_smul]
  obtain ⟨M, -, hM⟩ := exists_norm_transportAlongRay_apply_sub_self_le
    (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn
  have hzero : (0 : ℝ) ∈ Icc 0 (T - 0) := by simp only [sub_zero]; exact ⟨le_rfl, hT.le⟩
  have h := hM y 0 hzero w
  simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, zero_mul,
    norm_le_zero_iff, sub_eq_zero] using h

theorem integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace_movingSkew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) (hψ0 : ψ 0 = 1)
    (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {φ : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    Tendsto (fun t => ∫ z, inner ℝ (φ t z) (χ z • v t z)) (𝓝[>] 0)
      (𝓝 (inner ℝ (φ 0 0) e)) ∧
      ∀ t ∈ Ioc 0 T, Integrable (fun z => inner ℝ (φ t z) (χ z • v t z)) volume := by
  intro _ P v
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z • φ t z
  let Φ (t : ℝ) (z : Fin 2 → ℝ) := P t (torusProj (y + z)) (g t z)
  have hP := continuousOn_timeZeroLocalizedRayTransportSkew S act hskew hT hB y hψ hρ hψρ
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2)) :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hmaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2))
        (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
    exact (hP.comp hmap.continuousOn hmaps).clm_apply
      ((hχ.comp continuous_snd).continuousOn.smul hφ)
  have hΦs (t : ℝ) : tsupport (Φ t) ⊆ Metric.closedBall 0 (1 / 10) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hn
    have hzχ : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hχs h))
    exact hz (by simp only [Φ, g, hzχ, zero_smul, map_zero])
  obtain ⟨f, hfc, hfEq⟩ := exists_continuous_centredCellTest_extension y hT.le hΦ hΦs
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hfc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy : centredCellLift y (torusProj y) = y := centredCellLift_torusProj fun i =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf0 : f 0 (torusProj y) = φ 0 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [hfEq 0 h0, hy, sub_self]
    simp only [Φ, g, hχ0, one_smul, add_zero]
    exact localizedRayTransportOperator_timeZero_pole_apply_skew S act hskew hT hB y hψ0
      (φ 0 0)
  let Q (t : ℝ) (z : Fin 2 → ℝ) :=
    Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e
  let A (t : ℝ) (z : Fin 2 → ℝ) := inner ℝ (Φ t z) (Q t z)
  have hPair (t : ℝ) (z : Fin 2 → ℝ) : inner ℝ (φ t z) (χ z • v t z) = A t z := by
    simp only [v, A, Φ, g, Q, real_inner_smul_right, map_smul, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right]
  have hAs (t : ℝ) : tsupport (A t) ⊆ Metric.closedBall 0 (1 / 10) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hn
    have hzΦ : Φ t z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hΦs t h))
    exact hz (by simp only [A, hzΦ, inner_zero_left])
  have hAc (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (A t) := by
    have hTrace := Proofs.contDiff_curvatureKernelTimeZeroTrace_of_skewAction S act hskew hB hq ht
    have hQ : Continuous (Q t) :=
      (hTrace.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))).clm_apply continuous_const
    have hΦt := continuous_timeSlice hΦ (Ioc_subset_Icc_self ht)
    exact hΦt.inner hQ
  refine ⟨?_, fun t ht => ?_⟩
  · have h := Proofs.tendsto_integral_inner_curvatureKernelTimeZeroTrace_of_skewAction
        S act hskew hT hB hq hf (torusProj y) e
    rw [hf0] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    have hp (x : Torus2) : torusProj (y + (centredCellLift y x - y)) = x := by
      rw [add_sub_cancel, torusProj_centredCellLift]
    calc
      _ = ∫ x : Torus2, A t (centredCellLift y x - y) :=
        integral_congr_ae (Eventually.of_forall fun x => by
          rw [hfEq t (Ioc_subset_Icc_self ht) x]
          simp only [A, Q, hp])
      _ = ∫ z, A t z := integral_torus_comp_centredCellLift_sub y (hAc t ht) (hAs t)
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => (hPair t z).symm)
  · have hcompact : HasCompactSupport (A t) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hAs t)
    simpa only [hPair] using (hAc t ht).integrable_of_hasCompactSupport hcompact

private theorem exists_continuousTest_uniform_error_skew {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} (hT : 0 ≤ T) {g : ℝ → (Fin 2 → ℝ) → F}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ))
    (hgs : ∀ t, tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10)) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Icc 0 T, ∀ z, ‖g t z - g 0 z‖ ≤ δ t := by
  obtain ⟨F₀, hF₀, hEq⟩ := exists_continuous_centredCellTest_extension 0 hT hg hgs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨fun t => ‖F₀ t - F₀ 0‖, ?_, fun t ht z => ?_⟩
  · have hC : Continuous (fun t => ‖F₀ t - F₀ 0‖) := (hF₀.sub continuous_const).norm
    have h : Tendsto (fun t => ‖F₀ t - F₀ 0‖) (𝓝[>] 0) (𝓝 ‖F₀ 0 - F₀ 0‖) :=
      (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_self, norm_zero] using h
  · by_cases hz : z ∈ Metric.closedBall 0 (1 / 10)
    · have hnorm (i : Fin 2) : |z i| ≤ 1 / 10 :=
        (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
      have hw : centredCellLift 0 (torusProj z) = z := by
        apply centredCellLift_torusProj
        intro i
        have hi := abs_le.mp (hnorm i)
        simp only [Pi.zero_apply, zero_add, zero_sub]
        exact ⟨by linarith [Real.pi_gt_three, hi.1], by linarith [Real.pi_gt_three, hi.2]⟩
      simpa only [ContinuousMap.sub_apply, hEq t ht, hEq 0 h0, hw, sub_zero] using
        ContinuousMap.norm_coe_le_norm (F₀ t - F₀ 0) (torusProj z)
    · have hzero (s : ℝ) : g s z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hz (hgs s hs))
      simp only [hzero, sub_self, norm_zero, norm_nonneg]

private theorem integrable_stationaryMehlerF_apply_supported_skew
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    (t : ℝ) {g : (Fin 2 → ℝ) → OneFormVal E} (hg : Continuous g)
    (hgs : tsupport g ⊆ Metric.closedBall 0 (1 / 10)) :
    Integrable (fun z => stationaryMehlerF X hX t z (g z)) volume := by
  have hM : Continuous (stationaryMehlerF X hX t) :=
    continuous_clm_apply.mpr fun w => (contDiff_stationaryMehlerF_column hX t w).continuous
  refine (hM.clm_apply hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)) fun z hz => ?_)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hgs h)), map_zero]

private theorem tendsto_integral_stationaryMehlerF_moving_skew
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    {T : ℝ} (hT : 0 < T) {g : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ))
    (hgs : ∀ t, tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10)) :
    Tendsto (fun t => ∫ z, stationaryMehlerF X hX t z (g t z)) (𝓝[>] 0) (𝓝 (g 0 0)) := by
  let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let M := stationaryMehlerF X hX
  let amp (t : ℝ) := Real.exp (2 * ‖X.toContinuousLinearMap‖ * t)
  let H (t : ℝ) := ∫ z, M t z (g t z)
  let H₀ (t : ℝ) := ∫ z, M t z (g 0 z)
  obtain ⟨δ, hδ, hδbound⟩ := exists_continuousTest_uniform_error_skew hT.le hg hgs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hgc : HasCompactSupport (g 0) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hgs 0)
  have hFixed : Tendsto H₀ (𝓝[>] 0) (𝓝 (g 0 0)) :=
    tendsto_integral_stationaryMehlerF hX (continuous_timeSlice hg h0) hgc
  have hMass : Tendsto (fun t => ∫ z, mehlerKernel 0 t z) (𝓝[>] 0) (𝓝 1) := by
    simpa only [smul_eq_mul, mul_one] using tendsto_integral_mehlerKernel_smul 0
      (g := fun _ => (1 : ℝ)) continuous_const (M := 1) (fun _ => by simp)
  have hAmp : Tendsto amp (𝓝[>] 0) (𝓝 1) := by
    have ha : Continuous amp := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa only [amp, mul_zero, Real.exp_zero] using (ha.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hBound : Tendsto (fun t => (amp t * δ t) * ∫ z, mehlerKernel 0 t z)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hAmp.mul hδ).mul hMass
  have hError : Tendsto (fun t => H t - H₀ t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hBound
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    have hti := Ioc_subset_Icc_self ht
    have htInt := integrable_stationaryMehlerF_apply_supported_skew hX t
      (continuous_timeSlice hg hti) (hgs t)
    have h0Int := integrable_stationaryMehlerF_apply_supported_skew hX t
      (continuous_timeSlice hg h0) (hgs 0)
    have hHeat : Integrable (mehlerKernel 0 t) := by
      simpa only [smul_eq_mul, mul_one] using integrable_mehlerKernel_smul 0 ht.1
        (g := fun _ => (1 : ℝ)) continuous_const (M := 1) (fun _ => by simp)
    change ‖(∫ z, M t z (g t z)) - ∫ z, M t z (g 0 z)‖ ≤ _
    rw [← integral_sub htInt h0Int]
    simp only [← map_sub]
    calc
      _ ≤ ∫ z, ‖M t z (g t z - g 0 z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (amp t * δ t) * mehlerKernel 0 t z := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (hHeat.const_mul _) (Eventually.of_forall fun z => ?_)
        change ‖M t z (g t z - g 0 z)‖ ≤ (amp t * δ t) * mehlerKernel 0 t z
        rw [mul_right_comm (amp t)]
        exact (((M t z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (norm_stationaryMehlerF_le hX ht.1 z) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hδbound t hti z)
            (mul_nonneg (Real.exp_nonneg _) (mehlerKernel_pos 0 ht.1 z).le))
      _ = _ := integral_const_mul _ _
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, H, M] using hError.add hFixed

theorem tendsto_integral_inner_cutoff_transportConjugated_sub_stationaryMehlerF_zero_movingSkew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) (hψ0 : ψ 0 = 1)
    (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {φ : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    Tendsto (fun t => ∫ z,
      inner ℝ (φ t z) (χ z • (v t z - stationaryMehlerF (act X₀) (hskew X₀) t z e)))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ P v X₀
  let M := stationaryMehlerF (act X₀) (hskew X₀)
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z • φ t z
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ) :=
    (hχ.comp continuous_snd).continuousOn.smul hφ
  have hgs (t : ℝ) : tsupport (g t) ⊆ Metric.closedBall 0 (1 / 10) :=
    (tsupport_smul_subset_left χ (φ t)).trans hχs
  have hInt (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (fun z => M t z (g t z)) volume :=
    integrable_stationaryMehlerF_apply_supported_skew (hskew X₀) t
      (continuous_timeSlice hg (Ioc_subset_Icc_self ht)) (hgs t)
  have hPair (t : ℝ) (z : Fin 2 → ℝ) :
      inner ℝ e (M t z (g t z)) = inner ℝ (φ t z) (χ z • M t z e) := by
    simp only [g, map_smul, real_inner_smul_right]
    rw [← real_inner_comm e (M t z (φ t z)), ← inner_stationaryMehlerF_comm
      (hskew X₀) t z (φ t z) e]
  have hModelInt (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (fun z => inner ℝ (φ t z) (χ z • M t z e)) volume :=
    ((hInt t ht).const_inner e).congr (Eventually.of_forall (hPair t))
  have hModel : Tendsto
      (fun t => ∫ z, inner ℝ (φ t z) (χ z • M t z e)) (𝓝[>] 0)
      (𝓝 (inner ℝ (φ 0 0) e)) := by
    have hInner : Continuous (fun w : OneFormVal E => inner ℝ e w) :=
      continuous_const.inner continuous_id
    rw [← real_inner_comm (φ 0 0) e]
    have h := (hInner.tendsto (g 0 0)).comp
      (tendsto_integral_stationaryMehlerF_moving_skew (hskew X₀) hT hg hgs)
    simp only [g, hχ0, one_smul] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    change inner ℝ e (∫ z, M t z (g t z)) = _
    rw [← integral_inner (hInt t ht) e]
    exact integral_congr_ae (Eventually.of_forall (hPair t))
  obtain ⟨hActual, hActualInt⟩ :=
    integrable_and_tendsto_integral_inner_cutoff_transportConjugated_timeZeroTrace_movingSkew
      S act hskew hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hφ
  have hDiff := hActual.sub hModel
  rw [sub_self] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  change (∫ z, inner ℝ (φ t z) (χ z • v t z)) -
    (∫ z, inner ℝ (φ t z) (χ z • M t z e)) = _
  rw [← integral_sub (hActualInt t ht) (hModelInt t ht)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [v, P, M, smul_sub, inner_sub_right])

private theorem continuousOn_mehlerKernel_positive_skew (ν : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => mehlerKernel ν p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have ha : ContinuousOn (mehlerAmp ν) (Ioi 0) := fun _ ht =>
    (hasDerivAt_mehlerAmp ν ht).continuousAt.continuousWithinAt
  have hb : ContinuousOn (mehlerRate ν) (Ioi 0) := fun _ ht =>
    (hasDerivAt_mehlerRate ν ht).continuousAt.continuousWithinAt
  have htime : MapsTo (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ) (Ioi 0 ×ˢ univ) (Ioi 0) :=
    fun _ hp => hp.1
  have hrate := hb.comp continuous_fst.continuousOn htime
  have hspace : Continuous (fun p : ℝ × (Fin 2 → ℝ) => planeSq p.2) :=
    continuous_planeSq.comp continuous_snd
  exact (ha.comp continuous_fst.continuousOn htime).mul
    (Real.continuous_exp.comp_continuousOn (hrate.mul hspace.continuousOn).neg)

private theorem continuousOn_stationaryMehlerFTheta_backward_test_skew
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    (b : ℝ) (x₁ : Fin 2 → ℝ) (w : OneFormVal E) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryMehlerFTheta X hX p.1 x₁ b p.2 w) (Iio b ×ˢ univ) := by
  simp only [stationaryMehlerFTheta_apply]
  refine continuousOn_finsetSum _ fun i _ => ?_
  let ν := rotEigVal X hX i
  let e := rotEigBasis X hX i
  have hLag : Continuous (fun p : ℝ × (Fin 2 → ℝ) => b - p.1) :=
    continuous_const.sub continuous_fst
  have hArg : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x₁)) :=
    hLag.prodMk (continuous_snd.sub continuous_const)
  have hMaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x₁))
      (Iio b ×ˢ univ) (Ioi 0 ×ˢ univ) := fun _ h => ⟨sub_pos.mpr h.1, mem_univ _⟩
  have hKernel := (continuousOn_mehlerKernel_positive_skew ν).comp hArg.continuousOn hMaps
  have hExp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => Real.exp (2 * ν * (b - p.1))) :=
    Real.continuous_exp.comp (continuous_const.mul hLag)
  let ang (p : ℝ × (Fin 2 → ℝ)) := ν / 2 * (p.2 0 * x₁ 1 - p.2 1 * x₁ 0)
  have hAng : Continuous ang := continuous_const.mul
    ((((continuous_apply (0 : Fin 2)).comp continuous_snd).mul continuous_const).sub
      (((continuous_apply (1 : Fin 2)).comp continuous_snd).mul continuous_const))
  have hc : Continuous (fun p => Real.cos (ang p) • e) :=
    (Real.continuous_cos.comp hAng).smul (continuous_const (y := e))
  have hs : Continuous (fun p => Real.sin (ang p) • blockJ e) :=
    (Real.continuous_sin.comp hAng).smul (continuous_const (y := blockJ e))
  have hPhase : Continuous (fun p => inner ℝ e w •
      (Real.cos (ang p) • e - Real.sin (ang p) • blockJ e)) :=
    (continuous_const (y := inner ℝ e w)).smul (hc.sub hs)
  exact (hExp.continuousOn.mul hKernel).smul hPhase.continuousOn

private theorem continuous_stationaryMehlerFTheta_clamped_test_skew
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v))
    {b : ℝ} (hb : 0 < b) (x₁ : Fin 2 → ℝ) (w : OneFormVal E) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryMehlerFTheta X hX (min p.1 (b / 2)) x₁ b p.2 w) := by
  let f (p : ℝ × (Fin 2 → ℝ)) := (min p.1 (b / 2), p.2)
  have hf : Continuous f := (continuous_fst.min continuous_const).prodMk continuous_snd
  have hmaps (p : ℝ × (Fin 2 → ℝ)) : f p ∈ Iio b ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨(min_le_right p.1 (b / 2)).trans_lt (half_lt_self hb), mem_univ _⟩
  have h := (continuousOn_stationaryMehlerFTheta_backward_test_skew hX b x₁ w).comp_continuous
    hf hmaps
  simpa only [Function.comp_def, f] using h

theorem tendsto_integral_inner_phased_test_localizedMehlerRemainder_zero_skew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) (hψ0 : ψ 0 = 1)
    (hχ : Continuous χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {b : ℝ} (hb : 0 < b) (x₁ : Fin 2 → ℝ) (w : OneFormVal E) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let P (t : ℝ) (z : Torus2) := localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y t z
    let v (t : ℝ) (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint
      (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e)
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    Tendsto (fun t => ∫ z,
        inner ℝ (stationaryMehlerFTheta (act X₀) (hskew X₀) t x₁ b z w)
          (χ z • (v t z - stationaryMehlerF (act X₀) (hskew X₀) t z e)))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ P v X₀
  let φ (t : ℝ) (z : Fin 2 → ℝ) :=
    stationaryMehlerFTheta (act X₀) (hskew X₀) (min t (b / 2)) x₁ b z w
  have hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) :=
    (continuous_stationaryMehlerFTheta_clamped_test_skew (hskew X₀) hb x₁ w).continuousOn
  have h := tendsto_integral_inner_cutoff_transportConjugated_sub_stationaryMehlerF_zero_movingSkew
    S act hskew hT hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hφ
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with t ht
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [φ, min_eq_left ht.2, P, v, X₀])

end TimeZero

end YangMillsGlobal
