module

public import YangMillsGlobal.Heat.TransportInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Localized actual ray transport on the torus -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lift of a torus point to the half-open period cell centred at `y`. -/
@[expose] noncomputable def centredCellLift (y : Fin 2 → ℝ) (θ : Torus2) : Fin 2 → ℝ :=
  fun i => (AddCircle.equivIco (2 * Real.pi) (y i - Real.pi) (θ i) : ℝ)

theorem torusProj_centredCellLift (y : Fin 2 → ℝ) (θ : Torus2) :
    torusProj (centredCellLift y θ) = θ := by
  funext i; exact AddCircle.coe_equivIco

theorem centredCellLift_torusProj {y x : Fin 2 → ℝ}
    (hx : ∀ i, x i ∈ Ico (y i - Real.pi) (y i + Real.pi)) :
    centredCellLift y (torusProj x) = x := by
  funext i
  have hi : x i ∈ Ico (y i - Real.pi) (y i - Real.pi + 2 * Real.pi) :=
    ⟨(hx i).1, by linarith [(hx i).2]⟩
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hi)

theorem eventually_centredCellLift_torusProj {y δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) :
    ∀ᶠ x in 𝓝 (y + δ), centredCellLift y (torusProj x) = x := by
  have hcoord : ∀ i, ∀ᶠ x : Fin 2 → ℝ in 𝓝 (y + δ),
      x i ∈ Ioo (y i - Real.pi) (y i + Real.pi) := by
    intro i
    have h := abs_lt.mp (hδ i)
    have hmem : (y + δ) i ∈ Ioo (y i - Real.pi) (y i + Real.pi) := by
      simp only [Pi.add_apply]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (continuous_apply i).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)
  filter_upwards [Filter.eventually_all.2 hcoord] with x hx
  exact centredCellLift_torusProj fun i => Ioo_subset_Ico_self (hx i)

/-- The actual transported field from `y` at a fixed lag, localized by `ψ` in the centred cell. -/
@[expose] noncomputable def localizedRayTransportField
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (ψ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (lag : ℝ) (e : E) : Torus2 → E :=
  fun θ => ψ (centredCellLift y θ - y) •
    transportAlongRay act hSkew hB y lag (centredCellLift y θ - y) 1 e

theorem localizedRayTransportField_eventuallyEq
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    {ψ : (Fin 2 → ℝ) → ℝ} (y : Fin 2 → ℝ) (lag : ℝ) (e : E) {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    (fun x : Fin 2 → ℝ => localizedRayTransportField act hSkew hB ψ y lag e (torusProj x))
      =ᶠ[𝓝 (y + δ)] fun x => transportAlongRay act hSkew hB y lag (x - y) 1 e := by
  have hsub : Tendsto (fun x : Fin 2 → ℝ => x - y) (𝓝 (y + δ)) (𝓝 δ) := by
    simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + δ)
  filter_upwards [eventually_centredCellLift_torusProj hδ, hsub.eventually hψ] with x hx hψx
  simp only [localizedRayTransportField, hx, hψx, one_smul]

/-- Every point of the closed support of the amplitude cutoff. -/
theorem localizedRayTransportField_eventuallyEq_of_mem_tsupport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    {ψ χ : (Fin 2 → ℝ) → ℝ} (y : Fin 2 → ℝ) (lag : ℝ) (e : E)
    (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) {δ : Fin 2 → ℝ} (hδ : δ ∈ tsupport χ) :
    (fun x : Fin 2 → ℝ => localizedRayTransportField act hSkew hB ψ y lag e (torusProj x))
      =ᶠ[𝓝 (y + δ)] fun x => transportAlongRay act hSkew hB y lag (x - y) 1 e :=
  localizedRayTransportField_eventuallyEq act hSkew hB y lag e
    (fun i => by
      have h1 : ‖δ‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp (hχ hδ)
      calc |δ i| = ‖δ i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖δ‖ := norm_le_pi_norm δ i
        _ ≤ 1 / 10 := h1
        _ < Real.pi := by linarith [Real.pi_gt_three])
    (hψχ.filter_mono (nhds_le_nhdsSet hδ))

/-- The terminal covariant derivative of the localized actual transport has the
same curvature integral at each point of the amplitude cutoff support. -/
theorem covD_localizedRayTransportField_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (δ : Fin 2 → ℝ) (j : Fin 2) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hδ : δ ∈ tsupport χ) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let p : ℝ × (Fin 2 → ℝ) := (lag, δ)
    let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
    let C := connectionAlongRay B s y p.1 p.2
    let A (r : ℝ) := B (s + r * p.1) (torusProj (y + r • p.2))
    let N (r : ℝ) := ∑ i : Fin 2, v.2 i • A r i
    let J (r : ℝ) := fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
      (s + r * p.1, y + r • p.2)
    let D (r : ℝ) := ∑ i : Fin 2, v.2 i • J r p i
    let M (r : ℝ) := ∑ i : Fin 2, p.2 i • J r v i
    covD act (B (s + lag)) j (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
      (torusProj (y + δ)) =
      ((P p 1).comp (∫ r in (0 : ℝ)..1, r • (P p r).adjoint.comp
        ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P p r)))) e := by
  exact covD_actualTransport_lagWalls act bracket hSkew hBracket hB y hsT hlag δ j e
    (localizedRayTransportField_eventuallyEq_of_mem_tsupport act hSkew hB.continuousOn
      y lag e hχ hψχ hδ)

/-- The centred lift differs from its centre by the torus distance to the centre. -/
theorem norm_centredCellLift_sub (y : Fin 2 → ℝ) (θ : Torus2) :
    ‖centredCellLift y θ - y‖ = ‖θ - torusProj y‖ := by
  have hperiod : 0 < 2 * Real.pi := by positivity
  have hηProj : torusProj (centredCellLift y θ - y) = θ - torusProj y := by
    funext i
    have h := congrFun (torusProj_centredCellLift y θ) i
    change ((centredCellLift y θ i : ℝ) : AddCircle (2 * Real.pi)) = θ i at h
    change ((centredCellLift y θ i - y i : ℝ) : AddCircle (2 * Real.pi)) =
      θ i - (y i : AddCircle (2 * Real.pi))
    rw [AddCircle.coe_sub, h]
  have hi (i : Fin 2) : ‖(centredCellLift y θ - y) i‖ = ‖(θ - torusProj y) i‖ := by
    have hmem := (AddCircle.equivIco (2 * Real.pi) (y i - Real.pi) (θ i)).property
    have habs : |(centredCellLift y θ - y) i| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos hperiod, show 2 * Real.pi / 2 = Real.pi by ring, abs_le]
      change -Real.pi ≤ (AddCircle.equivIco (2 * Real.pi) (y i - Real.pi) (θ i) : ℝ) - y i ∧
        (AddCircle.equivIco (2 * Real.pi) (y i - Real.pi) (θ i) : ℝ) - y i ≤ Real.pi
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h := (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi)
      (x := (centredCellLift y θ - y) i) hperiod.ne').mpr habs
    change ‖torusProj (centredCellLift y θ - y) i‖ = |(centredCellLift y θ - y) i| at h
    rw [hηProj, ← Real.norm_eq_abs] at h
    exact h.symm
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [hi i]
    exact norm_le_pi_norm _ i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [← hi i]
    exact norm_le_pi_norm _ i

/-- Translating by the difference of two lifts of one torus point does not move
the projection. -/
theorem torusProj_sub_sub_of_eq {x x' : Fin 2 → ℝ} (h : torusProj x' = torusProj x)
    (z : Fin 2 → ℝ) : torusProj (z - (x - x')) = torusProj z := by
  funext i
  have hi : ((x' i : ℝ) : AddCircle (2 * Real.pi)) = (x i : AddCircle (2 * Real.pi)) :=
    congrFun h i
  change ((z i - (x i - x' i) : ℝ) : AddCircle (2 * Real.pi)) = (z i : AddCircle (2 * Real.pi))
  rw [AddCircle.coe_sub, AddCircle.coe_sub, hi, sub_self, sub_zero]

/-- The localized actual transported field, lifted to the plane, is smooth jointly
in the lag and the base point on the open positive-lag slab. -/
theorem contDiffOn_localizedRayTransportField_torusProj
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportField act hSkew hB.continuousOn ψ y q.1 e (torusProj q.2))
      (Ioo 0 (T - s) ×ˢ univ) := by
  have hU : IsOpen (Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hP := contDiffOn_transportAlongRay act hSkew hB y
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : ρ < ‖centredCellLift y (torusProj q.2) - y‖
  · -- outside the cutoff, in particular at every cell seam: the field vanishes nearby
    rw [norm_centredCellLift_sub] at hx
    have hg : Continuous fun z : ℝ × (Fin 2 → ℝ) => ‖torusProj z.2 - torusProj y‖ :=
      ((torusProj_isOpenQuotientMap.continuous.comp continuous_snd).sub continuous_const).norm
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [(hg.tendsto q).eventually (lt_mem_nhds hx)] with z hz
    have hz' : ρ < ‖centredCellLift y (torusProj z.2) - y‖ := by
      rw [norm_centredCellLift_sub]; exact hz
    have hψz : ψ (centredCellLift y (torusProj z.2) - y) = 0 := by
      by_contra hne
      have hmem : ∀ i, |(centredCellLift y (torusProj z.2) - y) i| ≤ ρ :=
        hψρ (subset_tsupport ψ (Function.mem_support.mpr hne))
      have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hmem 0)
      have hle : ‖centredCellLift y (torusProj z.2) - y‖ ≤ ρ :=
        (pi_norm_le_iff_of_nonneg hρ0).mpr fun i => by
          rw [Real.norm_eq_abs]; exact hmem i
      linarith
    simp only [localizedRayTransportField, hψz, zero_smul]
  · -- strictly inside the cell: near `q` the centred lift is one lattice translate
    have hle := not_lt.mp hx
    obtain ⟨x', hx'⟩ : ∃ x', centredCellLift y (torusProj q.2) = x' := ⟨_, rfl⟩
    rw [hx'] at hle
    have hδ : ∀ i, |(x' - y) i| < Real.pi := fun i =>
      calc |(x' - y) i| = ‖(x' - y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x' - y‖ := norm_le_pi_norm _ i
        _ ≤ ρ := hle
        _ < Real.pi := hρ
    have hloc := eventually_centredCellLift_torusProj (y := y) hδ
    rw [show y + (x' - y) = x' by simp] at hloc
    have hproj : torusProj x' = torusProj q.2 := by
      rw [← hx']; exact torusProj_centredCellLift y _
    have hshift : Tendsto (fun z : ℝ × (Fin 2 → ℝ) => z.2 - (q.2 - x')) (𝓝 q) (𝓝 x') := by
      have hs : Continuous (fun z : ℝ × (Fin 2 → ℝ) => z.2 - (q.2 - x')) :=
        continuous_snd.sub continuous_const
      exact hs.tendsto' q x' (sub_sub_cancel _ _)
    have haff : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => z.2 - (q.2 - x') - y) :=
      (contDiff_snd.sub contDiff_const).sub contDiff_const
    have hS : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => (z.1, z.2 - (q.2 - x') - y)) :=
      contDiff_fst.prodMk haff
    have hPS : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        transportAlongRay act hSkew hB.continuousOn y z.1 (z.2 - (q.2 - x') - y) 1)
        (Ioo 0 (T - s) ×ˢ univ) :=
      hP.comp hS.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)
    have hψS : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => ψ (z.2 - (q.2 - x') - y)) (Ioo 0 (T - s) ×ˢ univ) :=
      (hψ.comp haff).contDiffOn
    have hM : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        ψ (z.2 - (q.2 - x') - y) •
          transportAlongRay act hSkew hB.continuousOn y z.1 (z.2 - (q.2 - x') - y) 1 e)
        (Ioo 0 (T - s) ×ˢ univ) :=
      hψS.smul (hPS.clm_apply contDiffOn_const)
    refine (hM.contDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq ?_
    filter_upwards [hshift.eventually hloc] with z hz
    have hz' : centredCellLift y (torusProj z.2) = z.2 - (q.2 - x') := by
      rw [← torusProj_sub_sub_of_eq hproj z.2]; exact hz
    simp only [localizedRayTransportField, hz']

/-- Pointwise form at an interior positive lag, used for the joint derivative. -/
theorem contDiffAt_localizedRayTransportField_torusProj
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    {q : ℝ × (Fin 2 → ℝ)} (hq : q ∈ Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportField act hSkew hB.continuousOn ψ y q.1 e (torusProj q.2)) q :=
  (contDiffOn_localizedRayTransportField_torusProj act hSkew hB y e hψ hρ hψρ).contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)

end YangMillsGlobal

end
