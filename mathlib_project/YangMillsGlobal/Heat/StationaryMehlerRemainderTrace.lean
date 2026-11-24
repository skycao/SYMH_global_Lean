module

public import YangMillsGlobal.Heat.LocalizedRayTransport
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Localized Mehler remainder: torus-to-plane descent (internal ingredients)

Compactly supported plane tests descend continuously through the centred-cell lift.
Their descended torus integrals agree with the plane integrals. -/

public section

open Filter MeasureTheory Set
open scoped Topology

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

end YangMillsGlobal
