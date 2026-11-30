/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.TransportInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
import YangMillsGlobal.Heat.RadialTransport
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

/-- The localized actual transported field, lifted to the plane, is jointly
continuous in the lag and the base point on the closed lag slab, both walls included. -/
theorem continuousOn_localizedRayTransportField_torusProj_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ}) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayTransportField act hSkew hB.continuousOn ψ y q.1 e (torusProj q.2))
      (Icc 0 (T - s) ×ˢ univ) := by
  intro q hq
  by_cases hx : ρ < ‖centredCellLift y (torusProj q.2) - y‖
  · -- outside the cutoff (in particular at every cell seam) the field vanishes nearby
    rw [norm_centredCellLift_sub] at hx
    have hg : Continuous fun z : ℝ × (Fin 2 → ℝ) => ‖torusProj z.2 - torusProj y‖ :=
      ((torusProj_isOpenQuotientMap.continuous.comp continuous_snd).sub continuous_const).norm
    refine ContinuousAt.continuousWithinAt (Filter.EventuallyEq.continuousAt (y := (0 : E)) ?_)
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
    have haff : Continuous (fun z : ℝ × (Fin 2 → ℝ) => z.2 - (q.2 - x') - y) :=
      (continuous_snd.sub continuous_const).sub continuous_const
    have hS : Continuous (fun z : ℝ × (Fin 2 → ℝ) => (z.1, z.2 - (q.2 - x') - y)) :=
      continuous_fst.prodMk haff
    have hPS : ContinuousWithinAt (fun z : ℝ × (Fin 2 → ℝ) =>
        transportAlongRay act hSkew hB.continuousOn y z.1 (z.2 - (q.2 - x') - y) 1)
        (Icc 0 (T - s) ×ˢ univ) q :=
      ContinuousWithinAt.comp (f := fun z : ℝ × (Fin 2 → ℝ) => (z.1, z.2 - (q.2 - x') - y))
        (differentiableWithinAt_transportAlongRay_lagWalls act hSkew hB y hsT
          (p := (q.1, q.2 - (q.2 - x') - y)) (r := 1) hq.1
          ⟨zero_le_one, le_rfl⟩).continuousWithinAt hS.continuousWithinAt
        (fun z hz => ⟨hz.1, mem_univ _⟩)
    have hψS : ContinuousWithinAt (fun z : ℝ × (Fin 2 → ℝ) => ψ (z.2 - (q.2 - x') - y))
        (Icc 0 (T - s) ×ˢ univ) q :=
      (hψ.comp haff).continuousWithinAt
    have hM : ContinuousWithinAt (fun z : ℝ × (Fin 2 → ℝ) =>
        ψ (z.2 - (q.2 - x') - y) •
          transportAlongRay act hSkew hB.continuousOn y z.1 (z.2 - (q.2 - x') - y) 1 e)
        (Icc 0 (T - s) ×ˢ univ) q :=
      hψS.smul (hPS.clm_apply continuousWithinAt_const)
    have hEq : (fun z : ℝ × (Fin 2 → ℝ) =>
        localizedRayTransportField act hSkew hB.continuousOn ψ y z.1 e (torusProj z.2))
        =ᶠ[𝓝 q] fun z => ψ (z.2 - (q.2 - x') - y) •
          transportAlongRay act hSkew hB.continuousOn y z.1 (z.2 - (q.2 - x') - y) 1 e := by
      filter_upwards [hshift.eventually hloc] with z hz
      have hz' : centredCellLift y (torusProj z.2) = z.2 - (q.2 - x') := by
        rw [← torusProj_sub_sub_of_eq hproj z.2]; exact hz
      simp only [localizedRayTransportField, hz']
    exact hM.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds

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

/-- The curvature integrand in the variation of the actual ray transport. -/
@[expose] noncomputable def actualRayCurvatureIntegrand
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (lag : ℝ) (j : Fin 2) (δ : Fin 2 → ℝ) (r : ℝ) : E →L[ℝ] E :=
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
  r • (P r).adjoint.comp
    ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P r))

/-- The curvature integral in the variation of the actual ray transport. -/
@[expose] noncomputable def actualRayCurvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (lag : ℝ) (j : Fin 2) (δ : Fin 2 → ℝ) : E →L[ℝ] E :=
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  ∫ r in (0 : ℝ)..1, actualRayCurvatureIntegrand act bracket hSkew hB y lag j δ r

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
  simpa only [hcenter, actualRayCurvatureIntegral, actualRayCurvatureIntegrand,
    ContinuousLinearMap.comp_apply, U, P, I]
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

private theorem actualRayCurvatureIntegral_fderiv_facts
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    ∀ δ : Fin 2 → ℝ,
      IntervalIntegrable (fun r : ℝ =>
        fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
          y lag j q r) δ) volume 0 1 ∧
      (∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun q =>
        actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn y lag j q r) δ) ∧
      HasFDerivAt (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j)
        (∫ r in (0 : ℝ)..1,
          fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
            y lag j q r) δ) δ := by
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
  have hSame (r : ℝ) : (fun δ => actualRayCurvatureIntegrand act bracket hSkew
      hB.continuousOn y lag j δ r) = fun δ => K (δ, r) := by
    funext δ
    simp only [actualRayCurvatureIntegrand, K, G, P, A, J, p, v, Adj,
      connectionAlongRay, hsingle]
    rfl
  have hEq : actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j =
      fun δ => ∫ r in (0 : ℝ)..1, K (δ, r) := by
    funext δ
    unfold actualRayCurvatureIntegral
    apply intervalIntegral.integral_congr
    intro r _
    exact congrFun (hSame r) δ
  rw [hEq]
  intro _ δ
  have hsub : Metric.closedBall δ 1 ×ˢ Icc (0 : ℝ) 1 ⊆ raySpatialDomain :=
    prod_mono_left (subset_univ _)
  have hD := hasFDerivAt_unitIntegral_of_continuousOn (F := fun q r => K (q, r))
    (G := fun q r => DK (q, r)) δ (hKc.mono hsub) (hDKc.mono hsub)
    (fun q _ r hr => hKder q r hr)
  have hfd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
        y lag j q r) (DK (δ, r)) δ := by
    rw [hSame r]
    exact hKder δ r hr
  have hcont : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
        y lag j q r) δ) (Icc (0 : ℝ) 1) :=
    (hDKc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨mem_univ δ, hr⟩)).congr fun r hr => (hfd r hr).fderiv
  refine ⟨hcont.intervalIntegrable_of_Icc zero_le_one, fun r hr => (hfd r hr).differentiableAt, ?_⟩
  convert hD using 1
  apply intervalIntegral.integral_congr
  intro r hr
  exact (hfd r (by simpa only [uIcc_of_le zero_le_one] using hr)).fderiv

/-- Differentiate the curvature integral in the actual terminal variation in the
displacement. The integrand derivative extends to both closed ray endpoints. -/
theorem hasFDerivAt_actualRayCurvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    ∀ δ : Fin 2 → ℝ,
      HasFDerivAt (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j)
        (∫ r in (0 : ℝ)..1,
          fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
            y lag j q r) δ) δ :=
  fun δ => (actualRayCurvatureIntegral_fderiv_facts act bracket hSkew hB y hlag j δ).2.2

/-- The displacement derivative of the actual curvature integrand is integrable
as a continuous linear map over the closed unit ray. -/
theorem intervalIntegrable_fderiv_actualRayCurvatureIntegrand
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ) :
    IntervalIntegrable (fun r : ℝ =>
      fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
        y lag j q r) δ) volume 0 1 :=
  (actualRayCurvatureIntegral_fderiv_facts act bracket hSkew hB y hlag j δ).1

/-- The actual curvature integrand is differentiable in displacement at every
point on the closed unit ray. -/
theorem differentiableAt_actualRayCurvatureIntegrand
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
      y lag j q r) δ :=
  (actualRayCurvatureIntegral_fderiv_facts act bracket hSkew hB y hlag j δ).2.1 r hr

/-- The displacement trace of the actual curvature integral is the integral
of the traces of the displaced integrands. -/
theorem sum_fderiv_actualRayCurvatureIntegral_apply_single
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (δ : Fin 2 → ℝ) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    (∑ j : Fin 2, fderiv ℝ (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn
      y lag j) δ (Pi.single j 1)) =
      ∫ r in (0 : ℝ)..1, ∑ j : Fin 2,
        fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
          y lag j q r) δ (Pi.single j 1) := by
  intro _
  let D (j : Fin 2) (r : ℝ) := fderiv ℝ (fun q => actualRayCurvatureIntegrand act bracket
    hSkew hB.continuousOn y lag j q r) δ
  have hInt (j : Fin 2) : IntervalIntegrable (D j) volume 0 1 :=
    intervalIntegrable_fderiv_actualRayCurvatureIntegrand act bracket hSkew hB y hlag j δ
  rw [intervalIntegral.integral_finsetSum (f := fun j r => D j r (Pi.single j 1)) (fun j _ => by
    let eval := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (Pi.single j 1 : Fin 2 → ℝ)
    exact ⟨eval.integrable_comp (hInt j).1, eval.integrable_comp (hInt j).2⟩)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hasFDerivAt_actualRayCurvatureIntegral act bracket hSkew hB y hlag j δ).fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply (hInt j) (Pi.single j 1)

/-- The curvature integral in the actual terminal variation is differentiable
in the displacement. Its integrand includes the two closed ray endpoints. -/
theorem differentiable_actualRayCurvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (Z : 𝔤) (u v : E), inner ℝ (act Z u) v = -inner ℝ u (act Z v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) :
    Differentiable ℝ (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j) :=
  fun δ => (hasFDerivAt_actualRayCurvatureIntegral act bracket hSkew hB y hlag j δ).differentiableAt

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

open Filter

/-- The amplitude cutoff `θ ↦ χ (centredCellLift y θ - y)`, lifted to the plane, is smooth. -/
theorem contDiff_centredCellLiftCutoff_torusProj (y : Fin 2 → ℝ)
    {χ : (Fin 2 → ℝ) → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => χ (centredCellLift y (torusProj x) - y)) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hx : 1 / 10 < ‖torusProj q - torusProj y‖
  · -- near `q` the torus distance to `y` stays above `1/10`, so `χ` vanishes
    have hg : Continuous fun z : Fin 2 → ℝ => ‖torusProj z - torusProj y‖ :=
      (torusProj_isOpenQuotientMap.continuous.sub continuous_const).norm
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(hg.tendsto q).eventually (lt_mem_nhds hx)] with z hz
    have hz' : 1 / 10 < ‖centredCellLift y (torusProj z) - y‖ := by
      rw [norm_centredCellLift_sub]; exact hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := mem_closedBall_zero_iff.mp (hχ hmem)
    linarith
  · have hle := not_lt.mp hx
    obtain ⟨x', hx'⟩ : ∃ x', centredCellLift y (torusProj q) = x' := ⟨_, rfl⟩
    rw [← norm_centredCellLift_sub, hx'] at hle
    have hδ : ∀ i, |(x' - y) i| < Real.pi := fun i =>
      calc |(x' - y) i| = ‖(x' - y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x' - y‖ := norm_le_pi_norm _ i
        _ ≤ 1 / 10 := hle
        _ < Real.pi := by linarith [Real.pi_gt_three]
    have hloc := eventually_centredCellLift_torusProj (y := y) hδ
    rw [show y + (x' - y) = x' by simp] at hloc
    have hproj : torusProj x' = torusProj q := by
      rw [← hx']; exact torusProj_centredCellLift y _
    have hshift : Tendsto (fun z : Fin 2 → ℝ => z - (q - x')) (𝓝 q) (𝓝 x') :=
      (continuous_id.sub continuous_const).tendsto' q x' (sub_sub_cancel _ _)
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ => z - (q - x') - y) :=
      (contDiff_id.sub contDiff_const).sub contDiff_const
    refine ((hχs.comp haff).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hshift.eventually hloc] with z hz
    have hz' : centredCellLift y (torusProj z) = z - (q - x') := by
      rw [← torusProj_sub_sub_of_eq hproj z]; exact hz
    simp only [hz', Function.comp_apply]

/-- At an interior positive lag, the lag derivative and the covariant spatial
derivatives of the localized actual transport cancel in the radial direction. -/
private theorem localizedRayTransportField_radial_covariant_sum_eq_zero
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let P := fun z : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1
    let DP := fderiv ℝ P (lag, δ)
    lag • DP (1, 0) e + ∑ j : Fin 2, δ j • covD act (B (s + lag)) j
      (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
      (torusProj (y + δ)) = 0 := by
  intro P DP
  set U := localizedRayTransportField act hSkew hB.continuousOn ψ y lag e with hUdef
  have hU : (fun x : Fin 2 → ℝ => U (torusProj x)) =ᶠ[𝓝 (y + δ)]
      fun x => P (lag, x - y) e :=
    localizedRayTransportField_eventuallyEq act hSkew hB.continuousOn y lag e hδ hψ
  -- `P` is smooth at the interior point `(lag, δ)`
  have hv : ((lag, δ) : ℝ × (Fin 2 → ℝ)) ∈ Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨hlag, mem_univ δ⟩
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) P (lag, δ) :=
    (contDiffOn_transportAlongRay act hSkew hB y _ hv).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hv)
  have hPd : DifferentiableAt ℝ P (lag, δ) := hP.differentiableAt (by simp)
  -- chain rule through `x ↦ (lag, x - y)`
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hg : HasFDerivAt (fun x : Fin 2 → ℝ => ((lag, x - y) : ℝ × (Fin 2 → ℝ))) L (y + δ) :=
    (hasFDerivAt_const lag (y + δ)).prodMk ((hasFDerivAt_id (y + δ)).sub_const y)
  have hPδ : HasFDerivAt P DP (lag, y + δ - y) := by
    rw [add_sub_cancel_left]
    exact hPd.hasFDerivAt
  have hComp : HasFDerivAt (fun x : Fin 2 → ℝ => P (lag, x - y)) (DP.comp L) (y + δ) := by
    exact hPδ.comp (y + δ) hg
  have hF : HasFDerivAt (fun x : Fin 2 → ℝ => P (lag, x - y) e)
      ((ContinuousLinearMap.apply ℝ E e).comp (DP.comp L)) (y + δ) := by
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp (y + δ) hComp
  have hUd := hF.congr_of_eventuallyEq hU
  have hPart (j : Fin 2) :
      torusPartial j U (torusProj (y + δ)) = DP (0, Pi.single j 1) e := by
    rw [torusPartial_torusProj (h := U) (y := y + δ) hUd.differentiableAt]
    change fderiv ℝ (fun x => U (torusProj x)) (y + δ) (Pi.single j 1) = _
    rw [hUd.fderiv]
    simp [L]
  have hUpt : U (torusProj (y + δ)) = P (lag, δ) e := by
    simpa only [add_sub_cancel_left] using hU.self_of_nhds
  have hcov (j : Fin 2) : covD act (B (s + lag)) j U (torusProj (y + δ)) =
      DP (0, Pi.single j 1) e + act (B (s + lag) (torusProj (y + δ)) j) (P (lag, δ) e) := by
    rw [covD, hPart j, hUpt]
  -- the operator radial identity, evaluated on `e`
  have hRad : lag • DP (1, 0) + ∑ j : Fin 2, δ j • (DP (0, Pi.single j 1) +
      (act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j)).comp
        (P (lag, δ))) = 0 :=
    transportAlongRay_radial_covariant_sum_eq_zero act hSkew hB y δ hlag
  have hRe := congrArg (fun X : E →L[ℝ] E => X e) hRad
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.toContinuousBilinearMap_apply, zero_apply] at hRe
  simpa only [hcov] using hRe

/-- The radial identity at every point of the closed support of the amplitude cutoff. -/
private theorem localizedRayTransportField_radial_covariant_sum_eq_zero_of_mem_tsupport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) {δ : Fin 2 → ℝ} (hδ : δ ∈ tsupport χ) :
    let P := fun z : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1
    let DP := fderiv ℝ P (lag, δ)
    lag • DP (1, 0) e + ∑ j : Fin 2, δ j • covD act (B (s + lag)) j
      (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
      (torusProj (y + δ)) = 0 :=
  localizedRayTransportField_radial_covariant_sum_eq_zero act hSkew hB y hlag e
    (fun i => by
      have h1 : ‖δ‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp (hχ hδ)
      calc |δ i| = ‖δ i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖δ‖ := norm_le_pi_norm δ i
        _ ≤ 1 / 10 := h1
        _ < Real.pi := by linarith [Real.pi_gt_three])
    (hψχ.filter_mono (nhds_le_nhdsSet hδ))

/-- At fixed terminal position, the time derivative of the actual localized
transport is its spacetime variation in the pure lag direction. -/
private theorem hasDerivAt_localizedRayTransportField_time
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (ψ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (e : E) (x : Torus2)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) :
    let δ := centredCellLift y x - y
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1
    HasDerivAt
      (fun t => localizedRayTransportField act hSkew hB.continuousOn ψ y (t - s) e x)
      (ψ δ • fderiv ℝ P (lag, δ) (1, 0) e) (s + lag) := by
  intro δ P
  have hOpen : IsOpen (Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hP : DifferentiableAt ℝ P (lag, δ) :=
    ((contDiffOn_transportAlongRay act hSkew hB y).contDiffAt
      (hOpen.mem_nhds ⟨hlag, mem_univ _⟩)).differentiableAt (by simp)
  have hLine : HasDerivAt (fun t : ℝ => (t - s, δ))
      ((1 : ℝ), (0 : Fin 2 → ℝ)) (s + lag) :=
    ((hasDerivAt_id (s + lag)).sub_const s).prodMk (hasDerivAt_const (s + lag) δ)
  have hAt : HasFDerivAt P (fderiv ℝ P (lag, δ)) (s + lag - s, δ) := by
    rw [add_sub_cancel_left]
    exact hP.hasFDerivAt
  have hTime : HasDerivAt (fun t : ℝ => P (t - s, δ))
      (fderiv ℝ P (lag, δ) (1, 0)) (s + lag) := by
    exact hAt.comp_hasDerivAt (s + lag) hLine
  have hEval : HasDerivAt (fun t : ℝ => P (t - s, δ) e)
      (fderiv ℝ P (lag, δ) (1, 0) e) (s + lag) := by
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasDerivAt (s + lag) hTime
  change HasDerivAt (fun t => ψ δ • P (t - s, δ) e)
    (ψ δ • fderiv ℝ P (lag, δ) (1, 0) e) (s + lag)
  exact hEval.const_smul (ψ δ)

/-- Translated full residual of the actual localized transported torus heat field. -/
theorem exists_hasDerivAt_actualLocalizedTransport_residual
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (x : Torus2) :
    let H : ℝ → Torus2 → ℝ := fun r z => torusHeatKernel (r - s) (z - torusProj y)
    let χθ : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
    let U : ℝ → Torus2 → E := fun r =>
      localizedRayTransportField act hSkew hB.continuousOn ψ y (r - s) e
    let v : Fin 2 → ℝ := lag⁻¹ • (centredCellLift y x - y)
    ∃ d, HasDerivAt (fun r => (H r x * χθ x) • U r x) d (s + lag) ∧
      d - covLap act (B (s + lag)) (fun z => (H (s + lag) z * χθ z) • U (s + lag) z) x =
        -(∑ j : Fin 2, (2 * torusPartial j (H (s + lag)) x * torusPartial j χθ x) •
            U (s + lag) x) -
          (H (s + lag) x * flatLap χθ x) • U (s + lag) x -
          (H (s + lag) x * χθ x) • covLap act (B (s + lag)) (U (s + lag)) x -
          ∑ j : Fin 2,
            (2 * H (s + lag) x * torusPartial j χθ x +
              χθ x * (2 * torusPartial j (H (s + lag)) x + H (s + lag) x * v j)) •
              covD act (B (s + lag)) j (U (s + lag)) x := by
  intro H χθ U v
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let δ := centredCellLift y x - y
  let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1
  let D : E := fderiv ℝ P (lag, δ) (1, 0) e
  let dU : E := ψ δ • D
  have hl : lag ≠ 0 := hlag.1.ne'
  have hA : ContDiff ℝ 1 (B (s + lag) ∘ torusProj) := by
    have hpair : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => (s + lag, z)) :=
      contDiff_const.prodMk contDiff_id
    have hmem : s + lag ∈ Icc s T :=
      ⟨le_add_of_nonneg_right hlag.1.le, by linarith [hlag.2]⟩
    exact (hB.of_le (by simp)).comp_contDiff hpair (fun _ => ⟨hmem, mem_univ _⟩)
  have hproj (z : Fin 2 → ℝ) : torusProj z - torusProj y = torusProj (z - y) := by
    funext i
    change ((z i : ℝ) : AddCircle (2 * Real.pi)) - (y i : AddCircle (2 * Real.pi)) =
      ((z i - y i : ℝ) : AddCircle (2 * Real.pi))
    rw [AddCircle.coe_sub]
  have hH : ContDiff ℝ 2 (H (s + lag) ∘ torusProj) := by
    have hpair : ContDiff ℝ 2 (fun z : Fin 2 → ℝ => ((lag, z - y) : ℝ × (Fin 2 → ℝ))) :=
      contDiff_const.prodMk (contDiff_id.sub contDiff_const)
    have h := (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp_contDiff hpair
      (fun _ => ⟨hlag.1, mem_univ _⟩)
    have heq : H (s + lag) ∘ torusProj =
        (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel q.1 (torusProj q.2)) ∘
          fun z => (lag, z - y) := by
      funext z
      change torusHeatKernel (s + lag - s) (torusProj z - torusProj y) =
        torusHeatKernel lag (torusProj (z - y))
      rw [add_sub_cancel_left, hproj]
    rw [heq]; exact h
  have hLapH : flatLap (H (s + lag)) x =
      flatLap (torusHeatKernel lag) (x - torusProj y) := by
    have hfun : H (s + lag) = fun z => torusHeatKernel lag (z + -torusProj y) := by
      funext z
      change torusHeatKernel (s + lag - s) (z - torusProj y) = _
      rw [add_sub_cancel_left, sub_eq_add_neg]
    rw [hfun, sub_eq_add_neg]
    unfold flatLap
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : torusPartial j (fun z => torusHeatKernel lag (z + -torusProj y)) =
        fun z => torusPartial j (torusHeatKernel lag) (z + -torusProj y) :=
      funext fun z => torusPartial_translate _ _ z j
    rw [hin, torusPartial_translate]
  have hHeat : HasDerivAt (fun r => H r x) (flatLap (H (s + lag)) x) (s + lag) := by
    have h0 := hasDerivAt_torusHeatKernel_eq_flatLap hlag.1 (x - torusProj y)
    have h0' : HasDerivAt (fun r => torusHeatKernel r (x - torusProj y))
        (flatLap (torusHeatKernel lag) (x - torusProj y)) (s + lag - s) := by
      rw [add_sub_cancel_left]; exact h0
    rw [hLapH]; exact h0'.comp_sub_const (s + lag) s
  have hχ' : ContDiff ℝ 2 (χθ ∘ torusProj) :=
    (contDiff_centredCellLiftCutoff_torusProj y hχs hχ).of_le (by simp)
  have hEqU : U (s + lag) = localizedRayTransportField act hSkew hB.continuousOn ψ y lag e := by
    change localizedRayTransportField act hSkew hB.continuousOn ψ y (s + lag - s) e = _
    rw [add_sub_cancel_left]
  have hU : ContDiff ℝ 2 (U (s + lag) ∘ torusProj) := by
    have hpair : ContDiff ℝ 2 (fun z : Fin 2 → ℝ => (lag, z)) :=
      contDiff_const.prodMk contDiff_id
    have h := ((contDiffOn_localizedRayTransportField_torusProj act hSkew hB y e hψ hρ hψρ).of_le
      (by simp)).comp_contDiff hpair (fun _ => ⟨hlag, mem_univ _⟩)
    rw [hEqU]; exact h
  have hTime : HasDerivAt (fun r => U r x) dU (s + lag) :=
    hasDerivAt_localizedRayTransportField_time act hSkew hB ψ y e x hlag
  have hRadial : χθ x ≠ 0 →
      dU = -∑ j : Fin 2, v j • covD act (B (s + lag)) j (U (s + lag)) x := by
    intro hχx
    have hδmem : δ ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hχx)
    have hψNear : ∀ᶠ z in 𝓝 δ, ψ z = 1 := hψχ.filter_mono (nhds_le_nhdsSet hδmem)
    have hψ1 : ψ δ = 1 := hψNear.self_of_nhds
    have hx : x = torusProj (y + δ) := by
      change x = torusProj (y + (centredCellLift y x - y))
      rw [add_comm y, sub_add_cancel, torusProj_centredCellLift]
    have hrad : lag • D + ∑ j : Fin 2, δ j • covD act (B (s + lag)) j
        (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
        (torusProj (y + δ)) = 0 :=
      localizedRayTransportField_radial_covariant_sum_eq_zero_of_mem_tsupport
        act hSkew hB y hlag e hχ hψχ hδmem
    rw [← hx] at hrad
    rw [hEqU]
    calc dU = D := by change ψ δ • D = D; rw [hψ1, one_smul]
      _ = lag⁻¹ • (lag • D + ∑ j : Fin 2, δ j • covD act (B (s + lag)) j
              (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e) x) -
            lag⁻¹ • ∑ j : Fin 2, δ j • covD act (B (s + lag)) j
              (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e) x := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul, add_sub_cancel_right]
      _ = _ := by
          rw [hrad, smul_zero, zero_sub, Finset.smul_sum]
          simp only [v, δ, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact exists_hasDerivAt_cutoffTransport_residual (H := H) (χ := χθ) (U := U)
    (t := s + lag) (x := x) (dU := dU) (A := B (s + lag)) act v
    hA hH hχ' hU hHeat hTime hRadial

private theorem torusProj_sub_residual (a b : Fin 2 → ℝ) :
    torusProj (a - b) = torusProj a - torusProj b := by
  funext i; simp [torusProj]

theorem norm_cutoff_smul_periodicImage_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lag : ℝ), 0 < lag → lag ≤ 1 →
      ∀ (χ : (Fin 2 → ℝ) → ℝ), Function.support χ ⊆ Metric.closedBall 0 (1 / 10) →
      ∀ (y : Fin 2 → ℝ) (x : Torus2) (w : Fin 2 → E),
      ‖χ (centredCellLift y x - y) •
          ∑ j : Fin 2,
            (2 * torusPartial j (fun z => torusHeatKernel lag (z - torusProj y)) x +
              torusHeatKernel lag (x - torusProj y) *
                ((centredCellLift y x - y) j / lag)) • w j‖ ≤
        C * lag ^ 10 * torusHeatKernel lag (x - torusProj y) * (∑ j, ‖w j‖) *
          |χ (centredCellLift y x - y)| := by
  obtain ⟨C, hC, hK⟩ := exists_abs_two_mul_torusPartial_torusHeatKernel_add_le
  refine ⟨C, hC, fun lag hlag hlag1 χ hχ y x w => ?_⟩
  set δ : Fin 2 → ℝ := centredCellLift y x - y with hδ
  set H : ℝ := torusHeatKernel lag (x - torusProj y) with hH
  let c : Fin 2 → ℝ := fun j =>
    2 * torusPartial j (fun z => torusHeatKernel lag (z - torusProj y)) x + H * (δ j / lag)
  by_cases h0 : χ δ = 0
  · simp [h0]
  -- trivial off support; on support, δ is in the closed ball
  have hball : δ ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10) := hχ h0
  have hcoord : ∀ j, |δ j| ≤ 1 / 10 := fun j => by
    have := (norm_le_pi_norm δ j).trans (mem_closedBall_zero_iff.mp hball)
    simpa using this
  -- torusProj δ = x - torusProj y
  have hproj : torusProj δ = x - torusProj y := by
    rw [hδ, torusProj_sub_residual, torusProj_centredCellLift]
  -- translation of the partial
  have hpart (j : Fin 2) :
      torusPartial j (fun z => torusHeatKernel lag (z - torusProj y)) x =
        torusPartial j (torusHeatKernel lag) (torusProj δ) := by
    have h := torusPartial_translate (torusHeatKernel lag) (-torusProj y) x j
    simp only [← sub_eq_add_neg] at h
    rw [hproj]; exact h
  have hbound (j : Fin 2) : |c j| ≤ C * lag ^ 10 * H := by
    have := hK lag hlag hlag1 δ j (hcoord j)
    rw [hproj] at this
    simpa only [c, hpart j, hproj] using this
  have hsum : ‖∑ j : Fin 2, c j • w j‖ ≤ C * lag ^ 10 * H * ∑ j, ‖w j‖ := by
    calc ‖∑ j : Fin 2, c j • w j‖ ≤ ∑ j, ‖c j • w j‖ := norm_sum_le _ _
      _ ≤ ∑ j, (C * lag ^ 10 * H) * ‖w j‖ :=
          Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
      _ = C * lag ^ 10 * H * ∑ j, ‖w j‖ := (Finset.mul_sum _ _ _).symm
  rw [norm_smul, Real.norm_eq_abs]
  calc |χ δ| * ‖∑ j : Fin 2, c j • w j‖
      ≤ |χ δ| * (C * lag ^ 10 * H * ∑ j, ‖w j‖) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by ring

end YangMillsGlobal

end

end
