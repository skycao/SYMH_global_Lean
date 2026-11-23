module

public import YangMillsGlobal.Heat.StationaryMehlerLocalized
public import YangMillsGlobal.YMFlow.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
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

end YangMillsGlobal

end
