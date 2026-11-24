module

public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.Heat.StationaryMehlerLocalized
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

/-- The actual transported time-zero curvature column pairs with a supported plane test
asymptotically by evaluating that test at the pole. The pairings on the positive slab are
integrable, so this trace can be subtracted from the model trace. -/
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
      ∀ t ∈ Ioc 0 T, Integrable (fun z => inner ℝ (φ z) (χ z • v t z)) volume := by
  intro _ P v
  let g (z : Fin 2 → ℝ) := χ z • φ z
  let Φ (t : ℝ) (z : Fin 2 → ℝ) := P t (torusProj (y + z)) (g z)
  have hP := continuousOn_timeZeroLocalizedRayTransport S hT hB y hψ hρ hψρ
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2)) :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hmaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2))
        (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
    exact (hP.comp hmap.continuousOn hmaps).clm_apply
      (((hχ.smul hφ).comp continuous_snd).continuousOn)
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
  have hf0 : f 0 (torusProj y) = φ 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [hfEq 0 h0, hy, sub_self]
    simp only [Φ, g, hχ0, one_smul, add_zero]
    exact localizedRayTransportOperator_timeZero_pole_apply S hT hB y hψ0 (φ 0)
  let Q (t : ℝ) (z : Fin 2 → ℝ) :=
    Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e
  let A (t : ℝ) (z : Fin 2 → ℝ) := inner ℝ (Φ t z) (Q t z)
  have hPair (t : ℝ) (z : Fin 2 → ℝ) : inner ℝ (φ z) (χ z • v t z) = A t z := by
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

end TimeZero

end YangMillsGlobal
