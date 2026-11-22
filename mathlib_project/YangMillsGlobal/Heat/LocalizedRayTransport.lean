module

public import YangMillsGlobal.Heat.TransportInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YangMillsGlobal.Heat.RayTransport
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The curvature integral in the variation of the actual ray transport. -/
@[expose] noncomputable def actualRayCurvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (lag : ℝ) (j : Fin 2) (δ : Fin 2 → ℝ) : E →L[ℝ] E :=
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := transportAlongRay act hSkew hB y lag δ
  let p : ℝ × (Fin 2 → ℝ) := (lag, δ)
  let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  let C := connectionAlongRay B s y lag δ
  let A (r : ℝ) := B (s + r * lag) (torusProj (y + r • δ))
  let N (r : ℝ) := ∑ i : Fin 2, v.2 i • A r i
  let J (r : ℝ) := fderivWithin ℝ
    (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
    (s + r * lag, y + r • δ)
  let D (r : ℝ) := ∑ i : Fin 2, v.2 i • J r p i
  let M (r : ℝ) := ∑ i : Fin 2, p.2 i • J r v i
  ∫ r in (0 : ℝ)..1, r • (P r).adjoint.comp
    ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P r))

theorem covD_localizedRayTransportField_eventuallyEq_curvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (j : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let U := localizedRayTransportField act hSkew hB.continuousOn ψ y lag e
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j
    (fun x : Fin 2 → ℝ => covD act (B (s + lag)) j U (torusProj x)) =ᶠ[𝓝 (y + δ)]
      fun x => P (x - y) (I (x - y) e) := by
  intro U P I
  have hsub : Tendsto (fun x : Fin 2 → ℝ => x - y) (𝓝 (y + δ)) (𝓝 δ) := by
    simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + δ)
  have hcell (i : Fin 2) : ∀ᶠ w : Fin 2 → ℝ in 𝓝 δ, |w i| < Real.pi :=
    (((continuous_apply i).abs).continuousAt.eventually_lt continuousAt_const) (hδ i)
  filter_upwards [hsub.eventually (Filter.eventually_all.2 hcell),
    hsub.eventually hψ.eventually_nhds] with x hxcell hxψ
  have hcenter : y + (x - y) = x := by rw [add_comm y, sub_add_cancel]
  have hU := localizedRayTransportField_eventuallyEq act hSkew hB.continuousOn
    y lag e hxcell hxψ
  have h := covD_actualTransport_lagWalls act bracket hSkew hBracket hB
    y hsT hlag (x - y) j e hU
  simpa only [hcenter, actualRayCurvatureIntegral, ContinuousLinearMap.comp_apply, U, P, I]
    using h

/-- Product rule for the second terminal derivative, leaving the derivative of the
actual curvature integral as an explicit term. -/
private theorem covD_covD_localizedRayTransportField_of_differentiable_curvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j k : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let U := localizedRayTransportField act hSkew hB.continuousOn ψ y lag e
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag
    DifferentiableAt ℝ (I j) δ →
      covD act (B (s + lag)) k (covD act (B (s + lag)) j U) (torusProj (y + δ)) =
        P δ (I k δ (I j δ e) + fderiv ℝ (I j) δ (Pi.single k 1) e) := by
  intro U P I hI
  let x₀ := y + δ
  let L (x : Fin 2 → ℝ) := x - y
  have hL : L x₀ = δ := add_sub_cancel_left y δ
  have hLd : HasFDerivAt L (ContinuousLinearMap.id ℝ _) x₀ :=
    (hasFDerivAt_id x₀).sub_const y
  have hP : DifferentiableAt ℝ P δ := by
    have hp := (contDiffOn_transportAlongRay act hSkew hB y).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (lag, δ) ∈ Ioo 0 (T - s) ×ˢ univ
        from ⟨hlag, mem_univ _⟩))
    have hs := (hasFDerivAt_const (𝕜 := ℝ) lag δ).prodMk (hasFDerivAt_id (𝕜 := ℝ) δ)
    exact (hp.differentiableAt (by simp)).comp δ hs.differentiableAt
  have hPd : HasFDerivAt (P ∘ L) (fderiv ℝ P δ) x₀ := by
    simpa only [hL, ContinuousLinearMap.comp_id] using
      ((show HasFDerivAt P (fderiv ℝ P δ) (L x₀) by rw [hL]; exact hP.hasFDerivAt).comp x₀ hLd)
  have hId : HasFDerivAt ((I j) ∘ L) (fderiv ℝ (I j) δ) x₀ := by
    simpa only [hL, ContinuousLinearMap.comp_id] using
      ((show HasFDerivAt (I j) (fderiv ℝ (I j) δ) (L x₀) by
        rw [hL]
        exact hI.hasFDerivAt).comp x₀ hLd)
  have hvar (i : Fin 2) (u : E) :=
    covD_localizedRayTransportField_eventuallyEq_curvatureIntegral
      act bracket hSkew hBracket hB y hsT (Ioo_subset_Icc_self hlag) i u hδ hψ
  let v := I j δ e
  let Uv := localizedRayTransportField act hSkew hB.continuousOn ψ y lag v
  have hUv := localizedRayTransportField_eventuallyEq act hSkew hB.continuousOn
    y lag v hδ hψ
  have hUvd := (hPd.clm_apply (hasFDerivAt_const v x₀)).congr_of_eventuallyEq hUv
  change HasFDerivAt (Uv ∘ torusProj) _ x₀ at hUvd
  have hgrad : fderiv ℝ P δ (Pi.single k 1) v +
      act (B (s + lag) (torusProj x₀) k) (P δ v) = P δ (I k δ v) := by
    have h := (hvar k v).self_of_nhds
    change covD act (B (s + lag)) k Uv (torusProj x₀) = P (L x₀) (I k (L x₀) v) at h
    have hpoint : Uv (torusProj x₀) = P δ v := by
      have hpoint := hUv.self_of_nhds
      change Uv (torusProj x₀) = P (L x₀) v at hpoint
      simpa only [hL] using hpoint
    rw [hL, covD, hpoint, torusPartial_torusProj hUvd.differentiableAt, hUvd.fderiv] at h
    simpa using h
  have hIe := hId.clm_apply (hasFDerivAt_const e x₀)
  have houter := (hPd.clm_apply hIe).congr_of_eventuallyEq (hvar j e)
  change HasFDerivAt ((covD act (B (s + lag)) j U) ∘ torusProj) _ x₀ at houter
  have hpoint : covD act (B (s + lag)) j U (torusProj x₀) = P δ v := by
    have hpoint := (hvar j e).self_of_nhds
    change covD act (B (s + lag)) j U (torusProj x₀) = P (L x₀) (I j (L x₀) e) at hpoint
    simpa only [hL] using hpoint
  change covD act (B (s + lag)) k (covD act (B (s + lag)) j U) (torusProj x₀) = _
  rw [covD, hpoint, torusPartial_torusProj houter.differentiableAt, houter.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add,
    Function.comp_apply, hL, map_add]
  change _ + fderiv ℝ P δ (Pi.single k 1) v +
      act (B (s + lag) (torusProj x₀) k) (P δ v) = _
  rw [add_assoc, hgrad, add_comm]

end YangMillsGlobal

end

section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
/-- Along the same ray with fixed lag, the connection and its within-slab
derivative have continuous spatial derivatives through the two ray endpoints. -/
private theorem exists_hasFDerivAt_actualRayConnectionFirstJet
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {lag : ℝ} (hsT : s < T) (hlag : lag ∈ Icc 0 (T - s)) :
    let X := Fin 2 → ℝ
    let Y := ℝ × X
    let S : Set Y := Icc s T ×ˢ univ
    let U : Set (X × ℝ) := univ ×ˢ Icc 0 1
    let Bb (q : Y) := B q.1 (torusProj q.2)
    let ray (p : X × ℝ) : Y := (s + p.2 * lag, y + p.2 • p.1)
    let A (p : X × ℝ) := Bb (ray p)
    let J (p : X × ℝ) := fderivWithin ℝ Bb S (ray p)
    ∃ DA : X × ℝ → X →L[ℝ] OneFormVal 𝔤,
    ∃ DJ : X × ℝ → X →L[ℝ] Y →L[ℝ] OneFormVal 𝔤,
      ContinuousOn A U ∧ ContinuousOn J U ∧ ContinuousOn DA U ∧ ContinuousOn DJ U ∧
      ∀ δ, ∀ r ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (fun z => A (z, r)) (DA (δ, r)) δ ∧
        HasFDerivAt (fun z => J (z, r)) (DJ (δ, r)) δ := by
  intro X Y S U Bb ray A J
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hMaps : MapsTo ray U S := by
    intro p hp
    have hr : p.2 ∈ Icc (0 : ℝ) 1 := hp.2
    have hpLag : p.2 * lag ≤ lag := mul_le_of_le_one_left hlag.1 hr.2
    exact ⟨⟨le_add_of_nonneg_right (mul_nonneg hr.1 hlag.1), by linarith [hlag.2]⟩, mem_univ _⟩
  have hRay : Continuous ray :=
    (continuous_const.add (continuous_snd.mul continuous_const)).prodMk
      (continuous_const.add (continuous_snd.smul continuous_fst))
  let B₁ := fderivWithin ℝ Bb S
  let B₂ := fderivWithin ℝ B₁ S
  have hB₂ : ContDiffOn ℝ 2 Bb S := hB.of_le (by simp)
  have hB₁ : ContDiffOn ℝ 1 B₁ S := hB₂.fderivWithin hS (m := 1) (by norm_num)
  have hB₂c : ContinuousOn B₂ S := (hB₁.fderivWithin hS (m := 0) (by simp)).continuousOn
  let V : X →L[ℝ] Y := (0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)
  let L (r : ℝ) := r • V
  have hL : Continuous (fun p : X × ℝ => L p.2) := continuous_snd.smul continuous_const
  have hRayD (δ : X) (r : ℝ) : HasFDerivAt (fun z => ray (z, r)) (L r) δ := by
    have hsp : HasFDerivAt (fun z : X => y + r • z) (r • ContinuousLinearMap.id ℝ X) δ :=
      ((hasFDerivAt_id (𝕜 := ℝ) δ).const_smul r).const_add y
    have hL_eq : (0 : X →L[ℝ] ℝ).prod (r • ContinuousLinearMap.id ℝ X) = L r := by
      apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext <;> simp [L, V]
    rw [← hL_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (s + r * lag) δ).prodMk hsp
  have hB₂p : ContinuousOn (fun p : X × ℝ => B₂ (ray p)) U :=
    hB₂c.comp hRay.continuousOn hMaps
  have hDJ : ContinuousOn (fun p : X × ℝ => (B₂ (ray p)).comp (L p.2)) U :=
    ContinuousOn.clm_comp (𝕜 := ℝ) (E := X) (F := Y) (G := Y →L[ℝ] OneFormVal 𝔤)
      (g := fun p : X × ℝ => B₂ (ray p)) (f := fun p : X × ℝ => L p.2)
      hB₂p hL.continuousOn
  refine ⟨fun p => (B₁ (ray p)).comp (L p.2), fun p => (B₂ (ray p)).comp (L p.2),
    hB.continuousOn.comp hRay.continuousOn hMaps, hB₁.continuousOn.comp hRay.continuousOn hMaps,
    (hB₁.continuousOn.comp hRay.continuousOn hMaps).clm_comp hL.continuousOn,
    hDJ, ?_⟩
  intro δ r hr
  have hmem (z : X) : ray (z, r) ∈ S := hMaps ⟨mem_univ z, hr⟩
  have hEvent : ∀ᶠ z in 𝓝 δ, ray (z, r) ∈ S := Eventually.of_forall hmem
  have hBder : HasFDerivWithinAt Bb (B₁ (ray (δ, r))) S (ray (δ, r)) :=
    (hB.differentiableOn (by simp) _ (hmem δ)).hasFDerivWithinAt
  have hJder : HasFDerivWithinAt B₁ (B₂ (ray (δ, r))) S (ray (δ, r)) :=
    (hB₁.differentiableOn (by simp) _ (hmem δ)).hasFDerivWithinAt
  refine ⟨?_, ?_⟩
  · change HasFDerivAt (Bb ∘ fun z => ray (z, r)) ((B₁ (ray (δ, r))).comp (L r)) δ
    exact hBder.comp_hasFDerivAt δ (hRayD δ r) hEvent
  · change HasFDerivAt (B₁ ∘ fun z => ray (z, r)) ((B₂ (ray (δ, r))).comp (L r)) δ
    exact hJder.comp_hasFDerivAt δ (hRayD δ r) hEvent

end YangMillsGlobal

end

section

open Set Filter
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For fixed positive interior lag, spatial differentiation of the actual
transport is jointly continuous in displacement and in the closed ray parameter. -/
private theorem exists_hasFDerivAt_transportAlongRay_spatial
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) :
    let X := Fin 2 → ℝ
    let U : Set (X × ℝ) := univ ×ˢ Icc 0 1
    let P (z : X × ℝ) := transportAlongRay act hSkew hB.continuousOn y lag z.1 z.2
    ∃ DP : X × ℝ → X →L[ℝ] (E →L[ℝ] E),
      ContinuousOn P U ∧ ContinuousOn DP U ∧
        ∀ δ, ∀ r ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => P (x, r)) (DP (δ, r)) δ := by
  intro X U P
  obtain ⟨V, hV, Φ, hΦ, hspec⟩ := exists_contDiff_rayTransport_near act hB y hlag
  let Q (δ : X) := Φ (lag, δ)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hEq (δ : X) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : P (δ, r) = Q δ ⟨r, hr⟩ := by
    have h := transportAlongRay_spec act hSkew hB.continuousOn y δ
      (lag := lag) (Ioo_subset_Icc_self hlag)
    exact hspec lag (mem_of_mem_nhds hV) δ (fun r => P (δ, r)) h.1 h.2.1 ⟨r, hr⟩
  let c (z : X × ℝ) := projIcc (0 : ℝ) 1 zero_le_one z.2
  have hc : Continuous c := continuous_projIcc.comp continuous_snd
  let DP (z : X × ℝ) := (ContinuousMap.evalCLM ℝ (c z)).comp (fderiv ℝ Q z.1)
  have hP : ContinuousOn P U := by
    have h := (hQ.continuous.comp continuous_fst).eval hc
    refine h.continuousOn.congr fun z hz => ?_
    change P z = Q z.1 (projIcc 0 1 zero_le_one z.2)
    rw [projIcc_of_mem zero_le_one hz.2]
    exact hEq z.1 z.2 hz.2
  have hDQ : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv (by simp)
  have hDP : Continuous DP := by
    refine continuous_clm_apply.mpr fun v => ?_
    have h : Continuous (fun z : X × ℝ => fderiv ℝ Q z.1 v) :=
      (hQ.continuous_fderiv_apply (by simp)).comp
        (continuous_fst.prodMk continuous_const : Continuous (fun z : X × ℝ => (z.1, v)))
    exact h.eval hc
  refine ⟨DP, hP, hDP.continuousOn, fun δ r hr => ?_⟩
  have he : (fun x => P (x, r)) = fun x => Q x ⟨r, hr⟩ := funext fun x => hEq x r hr
  rw [he]
  change HasFDerivAt (fun x => Q x ⟨r, hr⟩)
    ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one r)).comp (fderiv ℝ Q δ)) δ
  rw [projIcc_of_mem zero_le_one hr]
  exact (ContinuousMap.evalCLM ℝ ⟨r, hr⟩).hasFDerivAt.comp δ
    ((hQ.differentiable (by simp) δ).hasFDerivAt)

end YangMillsGlobal

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-- Differentiate a unit-interval integral in a finite-dimensional parameter
when the integrand and its parameter derivative are jointly continuous nearby. -/
private theorem hasFDerivAt_unitIntegral_of_continuousOn
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → ℝ → E} {G : X → ℝ → X →L[ℝ] E} (x : X)
    (hF : ContinuousOn (Function.uncurry F) (Metric.closedBall x 1 ×ˢ Icc 0 1))
    (hG : ContinuousOn (Function.uncurry G) (Metric.closedBall x 1 ×ˢ Icc 0 1))
    (hD : ∀ y ∈ Metric.closedBall x 1, ∀ r ∈ Icc (0 : ℝ) 1, HasFDerivAt (F · r) (G y r) y) :
    HasFDerivAt (fun y => ∫ r in (0 : ℝ)..1, F y r) (∫ r in (0 : ℝ)..1, G x r) x := by
  have hB : Metric.closedBall x 1 ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  have hx : x ∈ Metric.closedBall x 1 := mem_of_mem_nhds hB
  have hslice (y : X) (hy : y ∈ Metric.closedBall x 1) : IntegrableOn (F y) (Ioc 0 1) :=
    (ContinuousOn.integrableOn_Icc (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr => ⟨hy, hr⟩)).mono_set Ioc_subset_Icc_self
  have hGs : IntegrableOn (G x) (Ioc 0 1) :=
    (ContinuousOn.integrableOn_Icc (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr => ⟨hx, hr⟩)).mono_set Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => Ioc_subset_Icc_self hr
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) hB
    (Filter.eventually_of_mem hB fun y hy => (hslice y hy).aestronglyMeasurable)
    (hslice x hx) hGs.aestronglyMeasurable
    (hae.mono fun r hr y hy => hM (y, r) ⟨hy, hr⟩) (integrable_const M)
    (hae.mono fun r hr y hy => hD y hy r hr)

end YangMillsGlobal

end

section

open Set

namespace YangMillsGlobal

section

private abbrev RayDisplacement := Fin 2 → ℝ
private abbrev raySpatialDomain : Set (RayDisplacement × ℝ) := univ ×ˢ Icc (0 : ℝ) 1

/-- A family along the closed unit ray whose displacement derivative is
continuous jointly in displacement and the ray parameter. -/
private def HasContinuousRayDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : RayDisplacement × ℝ → E) : Prop :=
  ContinuousOn F raySpatialDomain ∧ ∃ D : RayDisplacement × ℝ → RayDisplacement →L[ℝ] E,
    ContinuousOn D raySpatialDomain ∧
      ∀ δ, ∀ r ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun z => F (z, r)) (D (δ, r)) δ

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem HasContinuousRayDerivative.comp {f : RayDisplacement × ℝ → E} {g : E → F}
    (hf : HasContinuousRayDerivative f) (hg : ContDiff ℝ 1 g) :
    HasContinuousRayDerivative (g ∘ f) := by
  obtain ⟨hfc, D, hDc, hd⟩ := hf
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hG : ContinuousOn (fun z : RayDisplacement × ℝ => fderiv ℝ g (f z)) raySpatialDomain :=
    hg'.comp_continuousOn hfc
  refine ⟨hg.continuous.comp_continuousOn hfc, fun z => (fderiv ℝ g (f z)).comp (D z),
    hG.clm_comp hDc, fun δ r hr => ?_⟩
  exact ((hg.differentiable (by simp) (f (δ, r))).hasFDerivAt).comp δ (hd δ r hr)

private theorem HasContinuousRayDerivative.prod
    {f : RayDisplacement × ℝ → E} {g : RayDisplacement × ℝ → F}
    (hf : HasContinuousRayDerivative f) (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (fun z => (f z, g z)) := by
  obtain ⟨hfc, D, hDc, hd⟩ := hf
  obtain ⟨hgc, D', hD'c, hd'⟩ := hg
  refine ⟨hfc.prodMk hgc, fun z => (D z).prod (D' z), ?_, fun δ r hr => ?_⟩
  · refine continuousOn_clm_apply.mpr fun w => ?_
    exact ((continuousOn_clm_apply.mp hDc) w).prodMk ((continuousOn_clm_apply.mp hD'c) w)
  · exact (hd δ r hr).prodMk (hd' δ r hr)

private theorem HasContinuousRayDerivative.comp₂
    {f : RayDisplacement × ℝ → E} {g : RayDisplacement × ℝ → F}
    {φ : E × F → G} (hf : HasContinuousRayDerivative f) (hg : HasContinuousRayDerivative g)
    (hφ : ContDiff ℝ 1 φ) :
    HasContinuousRayDerivative (fun z => φ (f z, g z)) :=
  (hf.prod hg).comp hφ

private theorem rayDerivative_const (e : E) :
    HasContinuousRayDerivative (fun _ : RayDisplacement × ℝ => e) :=
  ⟨continuousOn_const, fun _ => 0, continuousOn_const,
    fun δ _ _ => hasFDerivAt_const (𝕜 := ℝ) e δ⟩

private theorem rayDerivative_displacement :
    HasContinuousRayDerivative (Prod.fst : RayDisplacement × ℝ → RayDisplacement) :=
  ⟨continuous_fst.continuousOn, fun _ => ContinuousLinearMap.id ℝ RayDisplacement,
    continuousOn_const,
    fun δ _ _ => hasFDerivAt_id (𝕜 := ℝ) δ⟩

private theorem rayDerivative_parameter :
    HasContinuousRayDerivative (Prod.snd : RayDisplacement × ℝ → ℝ) :=
  ⟨continuous_snd.continuousOn, fun _ => 0, continuousOn_const,
    fun δ r _ => hasFDerivAt_const (𝕜 := ℝ) r δ⟩

private theorem HasContinuousRayDerivative.add {f g : RayDisplacement × ℝ → E}
    (hf : HasContinuousRayDerivative f) (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (f + g) :=
  hf.comp₂ hg (contDiff_fst.add contDiff_snd)

private theorem HasContinuousRayDerivative.sub {f g : RayDisplacement × ℝ → E}
    (hf : HasContinuousRayDerivative f) (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (f - g) :=
  hf.comp₂ hg (contDiff_fst.sub contDiff_snd)

private theorem HasContinuousRayDerivative.smul
    {f : RayDisplacement × ℝ → ℝ} {g : RayDisplacement × ℝ → E}
    (hf : HasContinuousRayDerivative f) (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (fun z => f z • g z) :=
  hf.comp₂ hg (contDiff_fst.smul contDiff_snd)

private theorem HasContinuousRayDerivative.clm_apply {f : RayDisplacement × ℝ → E →L[ℝ] F}
    {g : RayDisplacement × ℝ → E} (hf : HasContinuousRayDerivative f)
    (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (fun z => f z (g z)) :=
  hf.comp₂ hg (contDiff_fst.clm_apply contDiff_snd)

private theorem HasContinuousRayDerivative.clm_comp {f : RayDisplacement × ℝ → F →L[ℝ] G}
    {g : RayDisplacement × ℝ → E →L[ℝ] F} (hf : HasContinuousRayDerivative f)
    (hg : HasContinuousRayDerivative g) :
    HasContinuousRayDerivative (fun z => (f z).comp (g z)) :=
  hf.comp₂ hg (contDiff_fst.clm_comp contDiff_snd)

end

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Set MeasureTheory
open scoped ContDiff Topology

private abbrev RayTimePoint := ℝ × RayDisplacement

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The curvature integral in the actual terminal variation is differentiable
in the displacement. Its integrand includes the two closed ray endpoints. -/
theorem differentiable_actualRayCurvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) :
    Differentiable ℝ (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsT : s < T := sub_pos.mp (hlag.1.trans hlag.2)
  let P (z : RayDisplacement × ℝ) := transportAlongRay act hSkew hB.continuousOn y lag z.1 z.2
  let A (z : RayDisplacement × ℝ) := B (s + z.2 * lag) (torusProj (y + z.2 • z.1))
  let J (z : RayDisplacement × ℝ) := fderivWithin ℝ (fun q : RayTimePoint => B q.1 (torusProj q.2))
    (Icc s T ×ˢ univ) (s + z.2 * lag, y + z.2 • z.1)
  let p (z : RayDisplacement × ℝ) : RayTimePoint := (lag, z.1)
  let v : RayTimePoint := (0, Pi.single j 1)
  let coord (i : Fin 2) : OneFormVal 𝔤 →L[ℝ] 𝔤 := PiLp.proj (𝕜 := ℝ) 2 (fun _ => 𝔤) i
  obtain ⟨DP, hPc, hDPc, hPder⟩ := exists_hasFDerivAt_transportAlongRay_spatial act hSkew hB y hlag
  obtain ⟨DA, DJ, hAc, hJc, hDAc, hDJc, hAJder⟩ :=
    exists_hasFDerivAt_actualRayConnectionFirstJet hB y hsT (Ioo_subset_Icc_self hlag)
  have hP : HasContinuousRayDerivative P := ⟨hPc, DP, hDPc, hPder⟩
  have hA : HasContinuousRayDerivative A := ⟨hAc, DA, hDAc, fun δ r hr => (hAJder δ r hr).1⟩
  have hJ : HasContinuousRayDerivative J := ⟨hJc, DJ, hDJc, fun δ r hr => (hAJder δ r hr).2⟩
  have hp : HasContinuousRayDerivative p :=
    rayDerivative_displacement.comp (contDiff_const.prodMk contDiff_id)
  have hcoord (i : Fin 2) : HasContinuousRayDerivative (fun z : RayDisplacement × ℝ => z.1 i) :=
    rayDerivative_displacement.comp (ContinuousLinearMap.proj i : RayDisplacement →L[ℝ] ℝ).contDiff
  have hN : HasContinuousRayDerivative (fun z => A z j) := hA.comp (coord j).contDiff
  have hD : HasContinuousRayDerivative (fun z => J z (p z) j) :=
    (hJ.clm_apply hp).comp (coord j).contDiff
  have hJv : HasContinuousRayDerivative (fun z => J z v) := hJ.clm_apply (rayDerivative_const v)
  have hsum {H : RayDisplacement × ℝ → OneFormVal 𝔤} (hH : HasContinuousRayDerivative H) :
      HasContinuousRayDerivative (fun z => ∑ i : Fin 2, z.1 i • H z i) := by
    have hterm (i : Fin 2) : HasContinuousRayDerivative (fun z => z.1 i • H z i) :=
      (hcoord i).smul (hH.comp (coord i).contDiff)
    simpa only [Fin.sum_univ_two, Pi.add_def] using (hterm 0).add (hterm 1)
  have hBrc : HasContinuousRayDerivative (fun z => bracket (A z j) (∑ i : Fin 2, z.1 i • A z i)) :=
    (hN.comp bracket.contDiff).clm_apply (hsum hA)
  let G (z : RayDisplacement × ℝ) := J z (p z) j - (∑ i : Fin 2, z.1 i • J z v i) -
    bracket (A z j) (∑ i : Fin 2, z.1 i • A z i)
  have hG : HasContinuousRayDerivative G := (hD.sub (hsum hJv)).sub hBrc
  let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let K (z : RayDisplacement × ℝ) :=
    z.2 • (Adj (P z)).comp ((act.toContinuousBilinearMap (G z)).comp (P z))
  have hK : HasContinuousRayDerivative K :=
    rayDerivative_parameter.smul ((hP.comp Adj.contDiff).clm_comp
      ((hG.comp act.toContinuousBilinearMap.contDiff).clm_comp hP))
  obtain ⟨hKc, DK, hDKc, hKder⟩ := hK
  have hsingle (w : OneFormVal 𝔤) :
      (∑ i : Fin 2, (Pi.single j (1 : ℝ) : RayDisplacement) i • w i) = w j := by
    fin_cases j <;> simp [Pi.single_apply]
  have hEq : actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j =
      fun δ => ∫ r in (0 : ℝ)..1, K (δ, r) := by
    funext δ
    unfold actualRayCurvatureIntegral
    apply intervalIntegral.integral_congr
    intro r _
    simp only [K, G, P, A, J, p, v, Adj, connectionAlongRay, hsingle]
    rfl
  rw [hEq]
  intro δ
  have hsub : Metric.closedBall δ 1 ×ˢ Icc (0 : ℝ) 1 ⊆ raySpatialDomain :=
    prod_mono_left (subset_univ _)
  exact (hasFDerivAt_unitIntegral_of_continuousOn (F := fun q r => K (q, r))
    (G := fun q r => DK (q, r)) δ (hKc.mono hsub) (hDKc.mono hsub)
    (fun q _ r hr => hKder q r hr)).differentiableAt

/-- The second covariant derivative of actual localized transport on the
cutoff plateau has a curvature product and a differentiated curvature integral. -/
theorem covD_covD_localizedRayTransportField
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j k : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let U := localizedRayTransportField act hSkew hB.continuousOn ψ y lag e
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag
    covD act (B (s + lag)) k (covD act (B (s + lag)) j U) (torusProj (y + δ)) =
      P δ (I k δ (I j δ e) + fderiv ℝ (I j) δ (Pi.single k 1) e) :=
  covD_covD_localizedRayTransportField_of_differentiable_curvatureIntegral
    act bracket hSkew hBracket hB y (sub_pos.mp (hlag.1.trans hlag.2)) hlag j k e hδ hψ
    (differentiable_actualRayCurvatureIntegral act bracket hSkew hB y hlag j δ)

end YangMillsGlobal

end

end
