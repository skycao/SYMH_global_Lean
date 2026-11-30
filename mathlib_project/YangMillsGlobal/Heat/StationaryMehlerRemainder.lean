/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.Heat.StationaryMehlerLocalized
public import YangMillsGlobal.YMFlow.Bracket
public import YangMillsGlobal.YMFlow.Defs
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # The stationary remainder equation in Cartesian form (internal ingredients)

Source: `Yang-Mills_Global.tex` L5705–5723 (`eq:rB-F-equation`).

* Torus-to-plane identification: under `z ↦ torusProj (y + z)` the plane partials and the
  plane Laplacian of the lifted field are the torus partials and `flatLap` at the image
  point (no differentiability is needed).
* Generic forced equation: if a plane field `v` satisfies
  `(∂_t − 𝓛_X^{F,θ}) v = G` at time `t`, with the model reaction
  `2 rotBlock X + (|x|²/4) diagBlock (X²)` and drift `diagBlock X ∂_θ`, then
  `χ (v − 𝔰_X^F(· − s))` satisfies the same equation with forcing `χ G` and the three cutoff
  terms `−Σⱼ 2∂ⱼχ ∂ⱼ(…) − (Δχ)(…) − (∂_θχ) X (…)` (the last two lines of L5715–5722).
The forced identity supplies the cutoff terms for the comparison with the conjugated
curvature kernel. -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal

/-! ## Torus-to-plane identification of partials and the Laplacian -/

section TorusPlane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem torusProj_add_planeSingle (a : Fin 2 → ℝ) (j : Fin 2) (r : ℝ) :
    torusProj (a + Pi.single j r) =
      torusProj a + Pi.single j (r : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

/-- ∂ⱼ of the plane lift `z ↦ f (torusProj (y + z))` is the torus partial at the image. -/
theorem planePartialV_torusLift (f : Torus2 → F) (y : Fin 2 → ℝ) (j : Fin 2)
    (x : Fin 2 → ℝ) :
    planePartialV j (fun z => f (torusProj (y + z))) x = torusPartial j f (torusProj (y + x)) := by
  unfold planePartialV torusPartial
  congr 1
  funext r
  change f (torusProj (y + (x + Pi.single j r))) =
    f (torusProj (y + x) + Pi.single j (r : AddCircle (2 * Real.pi)))
  rw [← add_assoc, torusProj_add_planeSingle]

private theorem planePartialV_torusLift_fun (f : Torus2 → F) (y : Fin 2 → ℝ) (j : Fin 2) :
    planePartialV j (fun z => f (torusProj (y + z))) =
      fun z => torusPartial j f (torusProj (y + z)) :=
  funext fun x => planePartialV_torusLift f y j x

/-- Δ of the plane lift `z ↦ f (torusProj (y + z))` is `flatLap f` at the image. -/
theorem planeLapV_torusLift (f : Torus2 → F) (y : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    planeLapV (fun z => f (torusProj (y + z))) x = flatLap f (torusProj (y + x)) := by
  unfold planeLapV flatLap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [planePartialV_torusLift_fun, planePartialV_torusLift]

end TorusPlane

/-! ## Linearity of the plane operators -/

section PlaneLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem single_eq_smul_one' (j : Fin 2) (r : ℝ) :
    (Pi.single j r : Fin 2 → ℝ) = r • Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private theorem differentiableAt_single_line (x : Fin 2 → ℝ) (j : Fin 2) :
    DifferentiableAt ℝ (fun r : ℝ => x + Pi.single j r) 0 := by
  have h : (fun r : ℝ => x + Pi.single j r) = fun r : ℝ => x + r • Pi.single j (1 : ℝ) :=
    funext fun r => by rw [single_eq_smul_one']
  rw [h]
  exact (differentiableAt_id.smul_const _).const_add x

theorem planePartialV_sub {f g : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (j : Fin 2) (x : Fin 2 → ℝ) :
    planePartialV j (fun z => f z - g z) x = planePartialV j f x - planePartialV j g x := by
  have hl := differentiableAt_single_line x j
  have h := ((hf _).comp (0 : ℝ) hl).hasDerivAt.sub ((hg _).comp (0 : ℝ) hl).hasDerivAt
  simp only [Function.comp_def] at h
  exact h.deriv

theorem planeLapV_sub {f g : (Fin 2 → ℝ) → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Fin 2 → ℝ) :
    planeLapV (fun z => f z - g z) x = planeLapV f x - planeLapV g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hD (j : Fin 2) : planePartialV j (fun z => f z - g z) =
      fun z => planePartialV j f z - planePartialV j g z :=
    funext fun z => planePartialV_sub hf1 hg1 j z
  simp only [planeLapV, hD]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact planePartialV_sub ((contDiff_planePartialV hf j).differentiable (by simp))
    ((contDiff_planePartialV hg j).differentiable (by simp)) j x

theorem planeAngularV_sub {f g : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Fin 2 → ℝ) :
    planeAngularV (fun z => f z - g z) x = planeAngularV f x - planeAngularV g x := by
  have hl : DifferentiableAt ℝ (fun r : ℝ => x + r • planeRot x) 0 :=
    (differentiableAt_id.smul_const _).const_add x
  have h := ((hf _).comp (0 : ℝ) hl).hasDerivAt.sub ((hg _).comp (0 : ℝ) hl).hasDerivAt
  simp only [Function.comp_def] at h
  exact h.deriv

end PlaneLinear

/-! ## Generic forced equation for the cutoff remainder -/

section Forced

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))

/-- Internal helper (cf. L5713–5722). If a plane field `v` solves the stationary phased
equation with forcing `G` at time `t > s`,
`∂_t v = Δv + 2 rotBlock X v + (|x|²/4) diagBlock (X²) v + diagBlock X (∂_θ v) + G`,
then `χ (v − 𝔰_X^F(· − s))` solves the same equation with forcing `χ G` and the three cutoff
terms. -/
theorem cutoff_sub_stationaryMehlerF_hasDerivAt_forced {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 χ) {v : ℝ → (Fin 2 → ℝ) → OneFormVal E} {s t : ℝ} (hst : s < t)
    (hv : ContDiff ℝ 2 (v t)) (x : Fin 2 → ℝ) (w : OneFormVal E) {G : OneFormVal E}
    (hvt : HasDerivAt (fun r => v r x)
      (planeLapV (v t) x
        + (2 : ℝ) • rotBlock X (v t x)
        + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
        + diagBlock X (planeAngularV (v t) x) + G) t) :
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX (r - s) x w))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z w)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX (t - s) x w))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX (t - s) x w))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z w)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX (t - s) z w) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX (t - s) x w)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX (t - s) x w)) t := by
  have hS : HasDerivAt (fun r => stationaryMehlerF X hX (r - s) x w)
      (planeLapV (fun z => stationaryMehlerF X hX (t - s) z w) x
        + (2 : ℝ) • rotBlock X (stationaryMehlerF X hX (t - s) x w)
        + (planeSq x / 4) • diagBlock (X ∘ₗ X) (stationaryMehlerF X hX (t - s) x w)
        + diagBlock X (planeAngularV (fun z => stationaryMehlerF X hX (t - s) z w) x)) t :=
    (stationaryMehlerF_hasDerivAt_phased hX (sub_pos.2 hst) x w).comp_sub_const t s
  have hSc := contDiff_stationaryMehlerF_column hX (t - s) w
  have hd : ContDiff ℝ 2 (fun z => v t z - stationaryMehlerF X hX (t - s) z w) := hv.sub hSc
  have hLap := planeLapV_smul hχ hd x
  have hAng := planeAngularV_smul (hχ.differentiable (by simp)) (hd.differentiable (by simp)) x
  have hLapSub := planeLapV_sub hv hSc x
  have hAngSub := planeAngularV_sub (hv.differentiable (by simp))
    (hSc.differentiable (by simp)) x
  refine ((hvt.sub hS).const_smul (χ x)).congr_deriv ?_
  rw [hLap, hAng, hLapSub, hAngSub]
  simp only [← diagBlockLin_apply, ← rotBlockLin_apply, map_add, map_sub, map_smul]
  module

end Forced

/-! ## Local-zero calculus for the plane operators -/

section LocalZero

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem deriv_line_eq_zero_of_eventuallyEq {f : (Fin 2 → ℝ) → F} {z : Fin 2 → ℝ}
    (hf : f =ᶠ[𝓝 z] fun _ => 0) {g : ℝ → Fin 2 → ℝ} (hg : Continuous g) (h0 : g 0 = z) :
    deriv (fun r => f (g r)) 0 = 0 := by
  have hev : (fun r => f (g r)) =ᶠ[𝓝 0] fun _ => (0 : F) := by
    have ht := hg.continuousAt (x := (0 : ℝ)).tendsto
    rw [h0] at ht
    exact ht.eventually hf
  rw [hev.deriv_eq]
  simp

private theorem planePartialV_eventuallyEq_zero {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) (j : Fin 2) :
    planePartialV j f =ᶠ[𝓝 x] fun _ => 0 := by
  have hline : Continuous (fun s : ℝ => (Pi.single j s : Fin 2 → ℝ)) := by
    have hEq : (fun s : ℝ => (Pi.single j s : Fin 2 → ℝ)) =
        fun s : ℝ => s • Pi.single j (1 : ℝ) := by
      funext s
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [hEq]
    exact continuous_id.smul continuous_const
  filter_upwards [hf.eventuallyEq_nhds] with z hz
  exact deriv_line_eq_zero_of_eventuallyEq hz
    (g := fun s => z + Pi.single j s) (continuous_const.add hline) (by simp)

private theorem planeLapV_eq_zero_of_eventuallyEq {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) : planeLapV f x = 0 := by
  unfold planeLapV
  refine Finset.sum_eq_zero fun j _ => ?_
  exact (planePartialV_eventuallyEq_zero (planePartialV_eventuallyEq_zero hf j) j).self_of_nhds

private theorem planePartialV_eq_zero_of_eventuallyEq {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) (j : Fin 2) : planePartialV j f x = 0 :=
  (planePartialV_eventuallyEq_zero hf j).self_of_nhds

private theorem planeAngularV_eq_zero_of_eventuallyEq {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) : planeAngularV f x = 0 :=
  deriv_line_eq_zero_of_eventuallyEq hf
    (g := fun r : ℝ => x + r • planeRot x)
    (continuous_const.add (continuous_id.smul continuous_const))
    (by simp)

/-- All cutoff terms vanish at points where `χ` vanishes on a neighbourhood. -/
private theorem planeCutoff_terms_eq_zero {χ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hz : χ =ᶠ[𝓝 x] fun _ => 0) (W : (Fin 2 → ℝ) → F) :
    χ x = 0 ∧ planeLapV (fun z => χ z • W z) x = 0 ∧
      planeAngularV (fun z => χ z • W z) x = 0 ∧ (∀ j : Fin 2, planePartial j χ x = 0) ∧
      planeLap χ x = 0 ∧ planeAngularV χ x = 0 := by
  have hW : (fun z => χ z • W z) =ᶠ[𝓝 x] fun _ => (0 : F) := by
    filter_upwards [hz] with z hz'
    simp [hz']
  refine ⟨hz.self_of_nhds, planeLapV_eq_zero_of_eventuallyEq hW,
    planeAngularV_eq_zero_of_eventuallyEq hW, fun j => ?_, ?_,
    planeAngularV_eq_zero_of_eventuallyEq hz⟩
  · exact planePartialV_eq_zero_of_eventuallyEq hz j
  · exact planeLapV_eq_zero_of_eventuallyEq hz

end LocalZero

section ActualTransport

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem cutoff_sub_stationaryMehlerF_hasDerivAt_of_classicalTransportColumn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s a t T : ℝ} (ht : t ∈ Ioo s T) (hat : a < t)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    (Q : ℝ → Torus2 → OneFormVal E)
    (hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) Q)
    (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : x ∈ tsupport χ →
      ∀ᶠ z in 𝓝 (torusProj (y + x)), ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew) hB.continuousOn ψ y (r - s) z
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    let v (r : ℝ) (z : Fin 2 → ℝ) := u r (torusProj (y + z))
    let θ := torusProj (y + x)
    let X := act (curvature S (B s) (torusProj y) 0 1)
    let hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v) := hSkew _
    let G : OneFormVal E :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
          (v t x))
        + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
            (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j (v t) x)))
        + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q t θ))
        - ((2 : ℝ) • rotBlock X (v t x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x))
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX (r - s) x e))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX (t - s) z e) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX (t - s) x e)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX (t - s) x e)) t := by
  by_cases hx : x ∈ tsupport χ
  · intro _ D P u v θ X hX G
    have h : deriv (fun r => v r x) t - flatLap (u t) θ =
        -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
            (v t x))
          + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
              (covD (leftOperatorAct D) (B t) j (P t) θ (torusPartial j (u t) θ)))
          + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q t θ)) :=
      deriv_transportConjugated_of_isClassicalSolOn_column S act hSkew ht hat hB Q hKcl y
        hψ hρ hψρ (hplateau hx)
    have hQs : ContDiff ℝ 2 (Q t ∘ torusProj) :=
      (hKcl.1.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨hat.le, ht.2.le⟩, mem_univ _⟩)).of_le (by simp)
    have hQt : DifferentiableAt ℝ (fun r => Q r θ) t :=
      (hKcl.2 t (by rw [interior_Icc]; exact ⟨hat, ht.2⟩) θ).differentiableAt
    have hLag : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
        P q.1 (torusProj q.2)) (Ioo s T ×ˢ univ) := by
      have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => (q.1 - s, q.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      exact (contDiffOn_localizedRayTransportOperator D (oneFormDiagonalAction_inner_skew act hSkew)
        hB y hψ hρ hψρ).comp hshift.contDiffOn
        (fun q hq => ⟨⟨sub_pos.mpr hq.1.1, sub_lt_sub_right hq.1.2 s⟩, hq.2⟩)
    have hPs : ContDiff ℝ 2 (P t ∘ torusProj) :=
      (hLag.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨ht, mem_univ _⟩)).of_le (by simp)
    have hline : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => P r θ) (Ioo s T) :=
      hLag.comp (contDiff_id.prodMk (contDiff_const (c := y + x))).contDiffOn
        (fun r hr => ⟨hr, mem_univ (y + x)⟩)
    have hPt : DifferentiableAt ℝ (fun r => P r θ) t :=
      (hline.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    let adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    have hus : ContDiff ℝ 2 (u t ∘ torusProj) := (adj.contDiff.comp hPs).clm_apply hQs
    have hv : ContDiff ℝ 2 (v t) :=
      hus.comp (contDiff_const.add contDiff_id :
        ContDiff ℝ 2 (fun z : Fin 2 → ℝ => y + z))
    have hvd : DifferentiableAt ℝ (fun r => v r x) t :=
      (adj.differentiableAt.comp t hPt).clm_apply hQt
    have hLapEq : planeLapV (v t) x = flatLap (u t) θ := planeLapV_torusLift (u t) y x
    have hPart (j : Fin 2) : planePartialV j (v t) x = torusPartial j (u t) θ :=
      planePartialV_torusLift (u t) y j x
    have hvt : HasDerivAt (fun r => v r x)
        (planeLapV (v t) x + (2 : ℝ) • rotBlock X (v t x)
          + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x) + G) t := by
      refine hvd.hasDerivAt.congr_deriv ?_
      rw [eq_add_of_sub_eq' h, hLapEq]
      simp only [G, hPart]
      abel
    exact cutoff_sub_stationaryMehlerF_hasDerivAt_forced hX hχ ht.1 hv x e hvt
  · intro _ D P u v θ X hX G
    have hz : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := planeCutoff_terms_eq_zero hz
      (fun z => v t z - stationaryMehlerF X hX (t - s) z e)
    have hfun : (fun r => χ x • (v r x - stationaryMehlerF X hX (r - s) x e)) =
        fun _ => (0 : OneFormVal E) := funext fun r => by rw [h0, zero_smul]
    rw [hfun]
    refine (hasDerivAt_const t (0 : OneFormVal E)).congr_deriv ?_
    simp only [h0, h1, h2, h3, h4, h5, zero_smul, smul_zero, mul_zero, Finset.sum_const_zero,
      ← diagBlockLin_apply, ← rotBlockLin_apply, map_zero, add_zero, sub_zero]

/-- Internal helper (L5705–5723). At an interior positive lag and on the transport cutoff
plateau, `χ (v − 𝔰_X^F(· − s))` for the lifted ray-transport conjugate `v` of the actual
curvature kernel column satisfies the forced stationary equation for the curvature
action at its source. The forcing `G` is the conjugated right side (L5590) minus
the stationary reaction and Cartesian drift. -/
theorem cutoff_sub_stationaryMehlerF_hasDerivAt_transportConjugated
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ} (hs : 0 < s) (ht : t ∈ Ioo s T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : IsCovHeatKernelCurv S act T B K) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ᶠ z in 𝓝 (torusProj (y + x)), ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew) hB.continuousOn ψ y (r - s) z
    let Q (r : ℝ) (z : Torus2) := K s (torusProj y) r z e
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    let v (r : ℝ) (z : Fin 2 → ℝ) := u r (torusProj (y + z))
    let θ := torusProj (y + x)
    let X := act (curvature S (B s) (torusProj y) 0 1)
    let hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v) := hSkew _
    let G : OneFormVal E :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
          (v t x))
        + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
            (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j (v t) x)))
        + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q t θ))
        - ((2 : ℝ) • rotBlock X (v t x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x))
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX (r - s) x e))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX (t - s) z e) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX (t - s) x e)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX (t - s) x e)) t := by
  let Q (r : ℝ) (z : Torus2) := K s (torusProj y) r z e
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) Q :=
    Proofs.isClassicalSolOn_isCovHeatKernelCurv_column S act hSkew hs hsa
      (hat.trans ht.2) le_rfl (hB.mono (Set.prod_mono (Icc_subset_Icc_left hsa.le) subset_rfl))
      hK (torusProj y) e
  exact cutoff_sub_stationaryMehlerF_hasDerivAt_of_classicalTransportColumn S act
    hSkew ht hat hB Q hKcl y e hψ hρ hψρ hχ x
    (fun _ => hplateau)

/-- Nested-cutoff form of `cutoff_sub_stationaryMehlerF_hasDerivAt_transportConjugated`
(L5705–5723 and L5942–5955). The transport cutoff `ψ` is one in a spatial neighbourhood of
every point of `tsupport χ`. Outside `tsupport χ` the local vanishing of `χ` gives the same
identity with every term zero. -/
theorem cutoff_sub_stationaryMehlerF_hasDerivAt_transportConjugated_of_tsupport
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ} (hs : 0 < s) (ht : t ∈ Ioo s T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : IsCovHeatKernelCurv S act T B K) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ x' ∈ tsupport χ,
      ∀ᶠ z in 𝓝 (torusProj (y + x')), ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew) hB.continuousOn ψ y (r - s) z
    let Q (r : ℝ) (z : Torus2) := K s (torusProj y) r z e
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    let v (r : ℝ) (z : Fin 2 → ℝ) := u r (torusProj (y + z))
    let θ := torusProj (y + x)
    let X := act (curvature S (B s) (torusProj y) 0 1)
    let hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v) := hSkew _
    let G : OneFormVal E :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
          (v t x))
        + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
            (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j (v t) x)))
        + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q t θ))
        - ((2 : ℝ) • rotBlock X (v t x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x))
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX (r - s) x e))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX (t - s) x e))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX (t - s) z e)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX (t - s) z e) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX (t - s) x e)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX (t - s) x e)) t := by
  let Q (r : ℝ) (z : Torus2) := K s (torusProj y) r z e
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) Q :=
    Proofs.isClassicalSolOn_isCovHeatKernelCurv_column S act hSkew hs hsa
      (hat.trans ht.2) le_rfl (hB.mono (Set.prod_mono (Icc_subset_Icc_left hsa.le) subset_rfl))
      hK (torusProj y) e
  exact cutoff_sub_stationaryMehlerF_hasDerivAt_of_classicalTransportColumn S act
    hSkew ht hat hB Q hKcl y e hψ hρ hψρ hχ x
    (hplateau x)

/-- The cutoff remainder formed from the actual source-time-zero curvature kernel of a skew action
satisfies the forced stationary Mehler equation for every positive interior terminal time
(L5705–5723). The transport cutoff is one near the spatial support of the remainder cutoff. -/
theorem cutoff_sub_stationaryMehlerF_hasDerivAt_timeZeroTransportConjugated_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {t T : ℝ}
    (ht : t ∈ Ioo 0 T) (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ x' ∈ tsupport χ,
      ∀ᶠ z in 𝓝 (torusProj (y + x')), ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkew)
        hB.1.continuousOn ψ y r z
    let Q (r : ℝ) (z : Torus2) := Proofs.curvatureKernelTimeZeroTrace q r (torusProj y) z e
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    let v (r : ℝ) (z : Fin 2 → ℝ) := u r (torusProj (y + z))
    let θ := torusProj (y + x)
    let X := act (curvature S (B 0) (torusProj y) 0 1)
    let hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v) := hSkew _
    let G : OneFormVal E :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
          (v t x))
        + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
            (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j (v t) x)))
        + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q t θ))
        - ((2 : ℝ) • rotBlock X (v t x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x))
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX r x e))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX t z e)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX t x e))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX t x e))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX t z e)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX t z e) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX t x e)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX t x e)) t := by
  let Q (r : ℝ) (z : Torus2) := Proofs.curvatureKernelTimeZeroTrace q r (torusProj y) z e
  have hat : t / 2 < t := half_lt_self ht.1
  have hKcl : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc (t / 2) T) Q :=
    Proofs.isClassicalSolOn_curvatureKernelTimeZeroTrace_column_of_skewAction S act hSkew hB hq
      (half_pos ht.1) (hat.trans ht.2) le_rfl (torusProj y) e
  simpa only [sub_zero] using
    cutoff_sub_stationaryMehlerF_hasDerivAt_of_classicalTransportColumn
      S act hSkew ht hat hB.1 Q hKcl y e hψ hρ hψρ hχ x (hplateau x)

/-- The actual source-zero forced Mehler remainder equation for the adjoint action. -/
theorem cutoff_sub_stationaryMehlerF_hasDerivAt_timeZeroTransportConjugated
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {t T : ℝ}
    (ht : t ∈ Ioo 0 T) (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ x' ∈ tsupport χ,
      ∀ᶠ z in 𝓝 (torusProj (y + x')), ψ (centredCellLift y z - y) = 1) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let D := oneFormDiagonalAction S.bracket
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1.continuousOn ψ y r z
    let Q (r : ℝ) (z : Torus2) := Proofs.curvatureKernelTimeZeroTrace q r (torusProj y) z e
    let u (r : ℝ) (z : Torus2) := (P r z).adjoint (Q r z)
    let v (r : ℝ) (z : Fin 2 → ℝ) := u r (torusProj (y + z))
    let θ := torusProj (y + x)
    let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
    let hX : ∀ u v : 𝔤, inner ℝ (X u) v = -inner ℝ u (X v) := S.inner_bracket_left _
    let G : OneFormVal 𝔤 :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
          (v t x))
        + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
            (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j (v t) x)))
        + (2 : ℝ) • (P t θ).adjoint (curvAct S S.bracket (B t) θ (Q t θ))
        - ((2 : ℝ) • rotBlock X (v t x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v t x)
          + diagBlock X (planeAngularV (v t) x))
    HasDerivAt (fun r => χ x • (v r x - stationaryMehlerF X hX r x e))
      (planeLapV (fun z => χ z • (v t z - stationaryMehlerF X hX t z e)) x
        + (2 : ℝ) • rotBlock X (χ x • (v t x - stationaryMehlerF X hX t x e))
        + (planeSq x / 4) •
            diagBlock (X ∘ₗ X) (χ x • (v t x - stationaryMehlerF X hX t x e))
        + diagBlock X
            (planeAngularV (fun z => χ z • (v t z - stationaryMehlerF X hX t z e)) x)
        + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => v t z - stationaryMehlerF X hX t z e) x
        - planeLap χ x • (v t x - stationaryMehlerF X hX t x e)
        - planeAngularV χ x •
            diagBlock X (v t x - stationaryMehlerF X hX t x e)) t :=
  cutoff_sub_stationaryMehlerF_hasDerivAt_timeZeroTransportConjugated_of_skewAction
    S S.bracket S.inner_bracket_left ht hB hq y e hψ hρ hψρ hχ x hplateau

end ActualTransport


end YangMillsGlobal

end
