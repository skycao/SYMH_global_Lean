module

public import YangMillsGlobal.Heat.TransportInverse
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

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

end YangMillsGlobal

end
