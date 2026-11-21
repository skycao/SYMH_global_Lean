module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.YMFlow.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Covariant monotonicity formula, `p = 2`

`Yang-Mills_Global.tex` L4071–4105 (`prop:monotonicity`, eq. (4082), and the integrated
identity (4100)). For a skew-adjoint infinitesimal action, a solution of
`(∂ₜ - Δ_B) u = G` and a scalar backward heat test `(∂ₜ + Δ) K = 0`:

* pointwise, `∂ₜ (K |u|²/2) = -(ΔK)|u|²/2 + K Δ(|u|²/2) - K Σⱼ |∇_{B,j} u|² + K ⟨u, G⟩`.
* integrated on a slab `[a, b] × 𝕋²`, the two flat Laplacian terms cancel by periodic
  integration by parts, giving
  `∫ K(b)|u(b)|² + 2 ∫ₐᵇ ∫ K Σⱼ |∇_{B,j} u|² = ∫ K(a)|u(a)|² + 2 ∫ₐᵇ ∫ K ⟨u, G⟩`.

The time-weighted identity covers `t ^ α` for every positive `α`, including an
integrable singular derivative at the initial endpoint.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-! ### Scalar calculus on the torus -/

/-- A coordinate derivative commutes with division by a constant (no regularity needed). -/
theorem torusPartial_div_const_apply (f : Torus2 → ℝ) (c : ℝ) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => f y / c) x = torusPartial j f x / c := by
  change deriv (fun t : ℝ => f (x + Pi.single j (t : AddCircle (2 * Real.pi))) / c) 0 = _
  exact deriv_div_const c

theorem torusPartial_div_const (f : Torus2 → ℝ) (c : ℝ) (j : Fin 2) :
    torusPartial j (fun y => f y / c) = fun x => torusPartial j f x / c :=
  funext (torusPartial_div_const_apply f c j)

/-- The flat Laplacian commutes with division by a constant. -/
theorem flatLap_div_const (f : Torus2 → ℝ) (c : ℝ) (x : Torus2) :
    flatLap (fun y => f y / c) x = flatLap f x / c := by
  simp only [flatLap, torusPartial_div_const, torusPartial_div_const_apply, Finset.sum_div]

private theorem covMono_inner_real (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

private theorem covMono_torusPartial_contDiff_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Torus2 → F} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  rw [torusPartial_lift_eq (hu.differentiable (by norm_num)) j]
  exact (ContinuousLinearMap.apply ℝ F (Pi.single j 1)).contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))

private theorem covMono_continuous_torusPartial_two {u : Torus2 → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    Continuous (torusPartial j (torusPartial j u)) :=
  continuous_torusPartial (covMono_torusPartial_contDiff_one hu j) j

private theorem covMono_continuous_flatLap {u : Torus2 → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) : Continuous (flatLap u) := by
  unfold flatLap
  exact continuous_finsetSum _ fun j _ => covMono_continuous_torusPartial_two hu j

private theorem covMono_integrable {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Periodic integration by parts for the flat Laplacian of scalar fields:
`∫ (ΔK) w = ∫ K (Δw)`. -/
theorem integral_flatLap_mul_eq_integral_mul_flatLap {K w : Torus2 → ℝ}
    (hK : ContDiff ℝ 2 (K ∘ torusProj)) (hw : ContDiff ℝ 2 (w ∘ torusProj)) :
    ∫ x, flatLap K x * w x = ∫ x, K x * flatLap w x := by
  have hKc := continuous_of_continuous_comp_torusProj hK.continuous
  have hwc := continuous_of_continuous_comp_torusProj hw.continuous
  have hj (j : Fin 2) : ∫ x, torusPartial j (torusPartial j K) x * w x =
      ∫ x, K x * torusPartial j (torusPartial j w) x := by
    simpa only [covMono_inner_real] using
      integral_inner_torusPartial_torusPartial_eq (E := ℝ) hK hw j
  simp only [flatLap, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ
      (f := fun (j : Fin 2) x => torusPartial j (torusPartial j K) x * w x)
      (fun j _ => covMono_integrable ((covMono_continuous_torusPartial_two hK j).mul hwc)),
    integral_finsetSum Finset.univ
      (f := fun (j : Fin 2) x => K x * torusPartial j (torusPartial j w) x)
      (fun j _ => covMono_integrable (hKc.mul (covMono_continuous_torusPartial_two hw j)))]
  exact Finset.sum_congr rfl fun j _ => hj j

/-! ### Parametric integrals on a compact time slab -/

private theorem covMono_slice_continuous {F : Type*} [TopologicalSpace F] {I : Set ℝ}
    {f : ℝ → Torus2 → F} (hf : Continuous (fun q : I × Torus2 => f q.1 q.2))
    {t : ℝ} (ht : t ∈ I) : Continuous (f t) :=
  hf.comp (continuous_const (y := (⟨t, ht⟩ : I)) |>.prodMk continuous_id)

private theorem covMono_continuous_integral {I : Set ℝ} [LocallyCompactSpace I]
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun q : I × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (t : I) x => f t x) hf isCompact_univ

private theorem covMono_integral_derivative {I : Set ℝ} [CompactSpace I]
    {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : I × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : I × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ interior I, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ interior I := isOpen_interior.mem_nhds ht
  have htI := interior_subset ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs =>
      (covMono_slice_continuous hf (interior_subset hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    (covMono_integrable (covMono_slice_continuous hf htI))
    (covMono_slice_continuous hdf htI).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Filter.Eventually.of_forall fun x s hs => hd s hs x)).2

/-! ### Scalar time-weighted energy balance -/

/-- Time-weighted energy balance for a scalar energy. If `F` is continuous on `[a, b]` with
`F' = Fo - D` on `(a, b)`, `Fo`, `D` are continuous on `[a, b]`, and the weight `w` is
continuous on `[a, b]` with derivative `w'` on `(a, b)` such that `w' F` is interval
integrable (`w'` may be singular at the endpoints), then
`w(b) F(b) + ∫ₐᵇ w D = w(a) F(a) + ∫ₐᵇ w' F + ∫ₐᵇ w Fo`. -/
private theorem integral_weighted_energy_balance {a b : ℝ} (hab : a ≤ b) {w w' F Fo D : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hw'F : IntervalIntegrable (fun t => w' t * F t) volume a b)
    (hF : ContinuousOn F (Icc a b)) (hFd : ∀ t ∈ Ioo a b, HasDerivAt F (Fo t - D t) t)
    (hFo : ContinuousOn Fo (Icc a b)) (hD : ContinuousOn D (Icc a b)) :
    w b * F b + ∫ t in a..b, w t * D t =
      w a * F a + (∫ t in a..b, w' t * F t) + ∫ t in a..b, w t * Fo t := by
  have hiI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hwFo : IntervalIntegrable (fun t => w t * Fo t) volume a b := hiI (hw.mul hFo)
  have hwD : IntervalIntegrable (fun t => w t * D t) volume a b := hiI (hw.mul hD)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hw.mul hF)
    (f' := fun t => w' t * F t + (w t * Fo t - w t * D t))
    (fun t ht => by
      convert (hwd t ht).mul (hFd t ht) using 1
      ring)
    (hw'F.add (hwFo.sub hwD))
  rw [intervalIntegral.integral_add hw'F (hwFo.sub hwD),
    intervalIntegral.integral_sub hwFo hwD] at hftc
  simp only [Pi.mul_apply] at hftc
  linarith only [hftc]

/-! ### The weighted covariant identity -/

variable {𝔨 E : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise algebra of (4082): with `dK = -ΔK` and `du = Δ_A u + G` at `x`,
`dK |u|²/2 + K ⟨u, du⟩` equals the right side of (4082). -/
theorem covMonotonicity_density_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → E} {K : Torus2 → ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (G : E) {dK : ℝ} {du : E} (x : Torus2)
    (hKeq : dK = -flatLap K x) (hueq : du = covLap act A u x + G) :
    dK * (‖u x‖ ^ 2 / 2) + K x * inner ℝ (u x) du =
      -(flatLap K x) * (‖u x‖ ^ 2 / 2) + K x * flatLap (fun y => ‖u y‖ ^ 2 / 2) x -
        K x * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2 + K x * inner ℝ (u x) G := by
  rw [flatLap_div_const, flatLap_norm_sq_eq_covLap_of_skew act hact hA hu, hKeq, hueq,
    inner_add_right]
  ring

/-- **(4082), `p = 2`, pointwise.** For a skew-adjoint action, at a point where
`∂ₜ u = Δ_{B(t)} u + G` and `∂ₜ K = -ΔK`,
`∂ₜ (K |u|²/2) = -(ΔK)|u|²/2 + K Δ(|u|²/2) - K Σⱼ |∇_{B(t),j} u|² + K ⟨u, G⟩`. -/
theorem hasDerivAt_weighted_half_norm_sq_covHeat_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u G : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ} {t : ℝ}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (x : Torus2) {dK : ℝ} {du : E}
    (hKd : HasDerivAt (fun s => K s x) dK t) (hud : HasDerivAt (fun s => u s x) du t)
    (hKeq : dK = -flatLap (K t) x) (hueq : du = covLap act (B t) (u t) x + G t x) :
    HasDerivAt (fun s => K s x * (‖u s x‖ ^ 2 / 2))
      (-(flatLap (K t) x) * (‖u t x‖ ^ 2 / 2) + K t x * flatLap (fun y => ‖u t y‖ ^ 2 / 2) x -
        K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 +
        K t x * inner ℝ (u t x) (G t x)) t := by
  have hw := (hasDerivAt_norm_sq_covHeat_of_skew act hact hB hu x hud).div_const 2
  convert hKd.mul hw using 1
  rw [flatLap_div_const, hKeq, hueq, add_sub_cancel_left]
  ring

/-- Spatial integral of the right side of (4082): the two flat Laplacian terms cancel. -/
theorem integral_covMonotonicity_density_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔨} {u G : Torus2 → E} {K : Torus2 → ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hK : ContDiff ℝ 2 (K ∘ torusProj)) (hG : Continuous G) :
    ∫ x, (-(flatLap K x) * (‖u x‖ ^ 2 / 2) + K x * flatLap (fun y => ‖u y‖ ^ 2 / 2) x -
        K x * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2 + K x * inner ℝ (u x) (G x)) =
      (∫ x, K x * inner ℝ (u x) (G x)) - ∫ x, K x * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2 := by
  have hw : ContDiff ℝ 2 ((fun y => ‖u y‖ ^ 2 / 2) ∘ torusProj) :=
    ((contDiff_norm_sq ℝ).comp hu).div_const 2
  have hKc := continuous_of_continuous_comp_torusProj hK.continuous
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hwc := continuous_of_continuous_comp_torusProj hw.continuous
  have hu₂ : ContDiff ℝ (1 + 1) (u ∘ torusProj) := hu.of_le (by norm_num)
  have hDc (j : Fin 2) : Continuous (covD act A j u) :=
    continuous_of_continuous_comp_torusProj (contDiff_covD_comp_torusProj act hA hu₂ j).continuous
  have h1 : Integrable (fun x => -(flatLap K x) * (‖u x‖ ^ 2 / 2)) volume :=
    covMono_integrable ((covMono_continuous_flatLap hK).neg.mul hwc)
  have h2 : Integrable (fun x => K x * flatLap (fun y => ‖u y‖ ^ 2 / 2) x) volume :=
    covMono_integrable (hKc.mul (covMono_continuous_flatLap hw))
  have h3 : Integrable (fun x => K x * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2) volume :=
    covMono_integrable (hKc.mul (continuous_finsetSum _ fun j _ => (hDc j).norm.pow 2))
  have h4 : Integrable (fun x => K x * inner ℝ (u x) (G x)) volume :=
    covMono_integrable (hKc.mul (huc.inner hG))
  have h12 : Integrable (fun x => -(flatLap K x) * (‖u x‖ ^ 2 / 2) +
      K x * flatLap (fun y => ‖u y‖ ^ 2 / 2) x) volume := h1.add h2
  have h123 : Integrable (fun x => -(flatLap K x) * (‖u x‖ ^ 2 / 2) +
      K x * flatLap (fun y => ‖u y‖ ^ 2 / 2) x -
      K x * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2) volume := h12.sub h3
  have hcancel := integral_flatLap_mul_eq_integral_mul_flatLap hK hw
  rw [integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2]
  simp only [neg_mul, integral_neg]
  linarith only [hcancel]

/-- **(4100) with a general time weight, `p = 2`, on a slab `[a, b]`.** Internal helper.
Hypotheses of `integral_weighted_norm_sq_covHeat_identity`, plus a weight `w` continuous on
`[a, b]` with derivative `w'` on `(a, b)` such that `w' · ∫ K |u|²` is interval integrable:
`w(b) ∫ K(b)|u(b)|² + 2 ∫ₐᵇ w ∫ K Σⱼ |∇_{B,j} u|²
  = w(a) ∫ K(a)|u(a)|² + ∫ₐᵇ w' ∫ K |u|² + 2 ∫ₐᵇ w ∫ K ⟨u, G⟩`. -/
theorem integral_timeWeighted_norm_sq_covHeat_identity
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u ut G : ℝ → Torus2 → E} {K Kt : ℝ → Torus2 → ℝ}
    (hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2))
    (hKtc : Continuous (fun q : Icc a b × Torus2 => Kt q.1 q.2))
    (huc : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2))
    (hutc : Continuous (fun q : Icc a b × Torus2 => ut q.1 q.2))
    (hGc : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hDc : ∀ j : Fin 2,
      Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2))
    (hKd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => K s x) (Kt t x) t)
    (hud : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hBs : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (B t ∘ torusProj))
    (hus : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hKs : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (K t ∘ torusProj))
    (hKeq : ∀ t ∈ Ioo a b, ∀ x, Kt t x = -flatLap (K t) x)
    (hueq : ∀ t ∈ Ioo a b, ∀ x, ut t x = covLap act (B t) (u t) x + G t x)
    {w w' : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hw'E : IntervalIntegrable (fun t => w' t * ∫ x, K t x * ‖u t x‖ ^ 2) volume a b) :
    w b * (∫ x, K b x * ‖u b x‖ ^ 2) +
        2 * ∫ t in a..b, w t * ∫ x, K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 =
      w a * (∫ x, K a x * ‖u a x‖ ^ 2) +
        (∫ t in a..b, w' t * ∫ x, K t x * ‖u t x‖ ^ 2) +
        2 * ∫ t in a..b, w t * ∫ x, K t x * inner ℝ (u t x) (G t x) := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let density (t : ℝ) (x : Torus2) := K t x * (‖u t x‖ ^ 2 / 2)
  let rate (t : ℝ) (x : Torus2) :=
    Kt t x * (‖u t x‖ ^ 2 / 2) + K t x * inner ℝ (u t x) (ut t x)
  let diss (t : ℝ) (x : Torus2) := K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2
  let force (t : ℝ) (x : Torus2) := K t x * inner ℝ (u t x) (G t x)
  let F (t : ℝ) := ∫ x, density t x
  let F' (t : ℝ) := ∫ x, rate t x
  let D (t : ℝ) := ∫ x, diss t x
  let Fo (t : ℝ) := ∫ x, force t x
  have hcd : Continuous (fun q : I × Torus2 => density q.1 q.2) :=
    hKc.mul ((huc.norm.pow 2).div_const 2)
  have hcr : Continuous (fun q : I × Torus2 => rate q.1 q.2) :=
    (hKtc.mul ((huc.norm.pow 2).div_const 2)).add (hKc.mul (huc.inner hutc))
  have hcdiss : Continuous (fun q : I × Torus2 => diss q.1 q.2) :=
    hKc.mul (continuous_finsetSum _ fun j _ => (hDc j).norm.pow 2)
  have hcforce : Continuous (fun q : I × Torus2 => force q.1 q.2) :=
    hKc.mul (huc.inner hGc)
  -- Product rule in the interior.
  have hpoint (t : ℝ) (ht : t ∈ interior I) (x : Torus2) :
      HasDerivAt (fun s => density s x) (rate t x) t := by
    have ht' : t ∈ Ioo a b := by simpa only [I, interior_Icc] using ht
    have hw : HasDerivAt (fun s => ‖u s x‖ ^ 2 / 2) (inner ℝ (u t x) (ut t x)) t := by
      convert (hud t ht' x).norm_sq.div_const 2 using 1
      ring
    exact (hKd t ht' x).mul hw
  -- Substitute both equations, then cancel the Laplacian terms in space.
  have hrate (t : ℝ) (ht : t ∈ Ioo a b) : F' t = Fo t - D t := by
    have hGt : Continuous (G t) := covMono_slice_continuous hGc (Ioo_subset_Icc_self ht)
    calc F' t = ∫ x, (-(flatLap (K t) x) * (‖u t x‖ ^ 2 / 2) +
            K t x * flatLap (fun y => ‖u t y‖ ^ 2 / 2) x -
            K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 +
            K t x * inner ℝ (u t x) (G t x)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x =>
            covMonotonicity_density_eq act hact (hBs t ht) (hus t ht) (G t x) x
              (hKeq t ht x) (hueq t ht x))
      _ = Fo t - D t :=
          integral_covMonotonicity_density_eq act (hBs t ht) (hus t ht) (hKs t ht) hGt
  have hFd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (Fo t - D t) t := by
    rw [← hrate t ht]
    exact covMono_integral_derivative hcd hcr hpoint (by simpa only [I, interior_Icc] using ht)
  have hdens (t : ℝ) : (∫ x, K t x * ‖u t x‖ ^ 2) = 2 * F t := by
    change (∫ x, K t x * ‖u t x‖ ^ 2) = 2 * ∫ x, K t x * (‖u t x‖ ^ 2 / 2)
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hw'F : IntervalIntegrable (fun t => w' t * F t) volume a b := by
    have hfun : (fun t => w' t * F t) =
        fun t => 2⁻¹ * (w' t * ∫ x, K t x * ‖u t x‖ ^ 2) := by
      funext t
      rw [hdens]
      ring
    rw [hfun]
    exact hw'E.const_mul _
  have key := integral_weighted_energy_balance hab hw hwd hw'F
    (covMono_continuous_integral hcd) hFd
    (covMono_continuous_integral hcforce) (covMono_continuous_integral hcdiss)
  have hint : (∫ t in a..b, w' t * ∫ x, K t x * ‖u t x‖ ^ 2) =
      2 * ∫ t in a..b, w' t * F t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [hdens]
    ring
  rw [hdens b, hdens a, hint]
  change w b * (2 * F b) + 2 * (∫ t in a..b, w t * D t) =
    w a * (2 * F a) + 2 * (∫ t in a..b, w' t * F t) + 2 * ∫ t in a..b, w t * Fo t
  linear_combination 2 * key

/-- **(4100), `p = 2`, on a slab `[a, b]`.** Internal helper with calculus hypotheses:
`K`, `u`, their time derivatives `Kt`, `ut`, the forcing `G` and the covariant gradients
are jointly continuous on `[a, b] × 𝕋²`; the equations `ut = Δ_B u + G`, `Kt = -ΔK` and the
spatial smoothness are imposed only for `t ∈ (a, b)`. Then
`∫ K(b)|u(b)|² + 2 ∫ₐᵇ ∫ K Σⱼ |∇_{B,j} u|² = ∫ K(a)|u(a)|² + 2 ∫ₐᵇ ∫ K ⟨u, G⟩`. -/
theorem integral_weighted_norm_sq_covHeat_identity
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u ut G : ℝ → Torus2 → E} {K Kt : ℝ → Torus2 → ℝ}
    (hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2))
    (hKtc : Continuous (fun q : Icc a b × Torus2 => Kt q.1 q.2))
    (huc : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2))
    (hutc : Continuous (fun q : Icc a b × Torus2 => ut q.1 q.2))
    (hGc : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hDc : ∀ j : Fin 2,
      Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2))
    (hKd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => K s x) (Kt t x) t)
    (hud : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hBs : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (B t ∘ torusProj))
    (hus : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hKs : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (K t ∘ torusProj))
    (hKeq : ∀ t ∈ Ioo a b, ∀ x, Kt t x = -flatLap (K t) x)
    (hueq : ∀ t ∈ Ioo a b, ∀ x, ut t x = covLap act (B t) (u t) x + G t x) :
    (∫ x, K b x * ‖u b x‖ ^ 2) +
        2 * ∫ t in a..b, ∫ x, K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 =
      (∫ x, K a x * ‖u a x‖ ^ 2) +
        2 * ∫ t in a..b, ∫ x, K t x * inner ℝ (u t x) (G t x) := by
  have h := integral_timeWeighted_norm_sq_covHeat_identity act hact hab hKc hKtc huc hutc
    hGc hDc hKd hud hBs hus hKs hKeq hueq (w := fun _ => 1) (w' := fun _ => 0)
    continuousOn_const (fun t _ => hasDerivAt_const t 1)
    (by simp only [zero_mul]; exact intervalIntegrable_const)
  simpa only [one_mul, zero_mul, intervalIntegral.integral_zero, add_zero] using h

/-- **(4100) with time weight `t ^ α`, `α > 0`, `p = 2`, on `[a, b] ⊆ [0, ∞)`.** Internal
helper. The weight derivative `α t ^ (α - 1)` is singular at `t = 0` when `α < 1`; it is
integrable because `α - 1 > -1`, so every `α > 0` is allowed. -/
theorem integral_rpow_weighted_norm_sq_covHeat_identity
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {α : ℝ} (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u ut G : ℝ → Torus2 → E} {K Kt : ℝ → Torus2 → ℝ}
    (hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2))
    (hKtc : Continuous (fun q : Icc a b × Torus2 => Kt q.1 q.2))
    (huc : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2))
    (hutc : Continuous (fun q : Icc a b × Torus2 => ut q.1 q.2))
    (hGc : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hDc : ∀ j : Fin 2,
      Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2))
    (hKd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => K s x) (Kt t x) t)
    (hud : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hBs : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (B t ∘ torusProj))
    (hus : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hKs : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (K t ∘ torusProj))
    (hKeq : ∀ t ∈ Ioo a b, ∀ x, Kt t x = -flatLap (K t) x)
    (hueq : ∀ t ∈ Ioo a b, ∀ x, ut t x = covLap act (B t) (u t) x + G t x) :
    b ^ α * (∫ x, K b x * ‖u b x‖ ^ 2) +
        2 * ∫ t in a..b, t ^ α * ∫ x, K t x * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 =
      a ^ α * (∫ x, K a x * ‖u a x‖ ^ 2) +
        α * (∫ t in a..b, t ^ (α - 1) * ∫ x, K t x * ‖u t x‖ ^ 2) +
        2 * ∫ t in a..b, t ^ α * ∫ x, K t x * inner ℝ (u t x) (G t x) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hE : ContinuousOn (fun t => ∫ x, K t x * ‖u t x‖ ^ 2) (Icc a b) :=
    covMono_continuous_integral (f := fun t x => K t x * ‖u t x‖ ^ 2) (hKc.mul (huc.norm.pow 2))
  have hw : ContinuousOn (fun s : ℝ => s ^ α) (Icc a b) := fun t _ =>
    (Real.continuousAt_rpow_const t α (Or.inr hα.le)).continuousWithinAt
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt ht.1).ne')
  have hw'E : IntervalIntegrable
      (fun t => α * t ^ (α - 1) * ∫ x, K t x * ‖u t x‖ ^ 2) volume a b := by
    have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (hrpow.const_mul α).mul_continuousOn (by rwa [uIcc_of_le hab])
  have h := integral_timeWeighted_norm_sq_covHeat_identity act hact hab hKc hKtc huc hutc
    hGc hDc hKd hud hBs hus hKs hKeq hueq hw hwd hw'E
  have hint : (∫ t in a..b, α * t ^ (α - 1) * ∫ x, K t x * ‖u t x‖ ^ 2) =
      α * ∫ t in a..b, t ^ (α - 1) * ∫ x, K t x * ‖u t x‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rwa [hint] at h

/-! ### Divergence forcing: the unweighted inequality (4103) -/

omit [FiniteDimensional ℝ E] in
/-- Pointwise Young inequality `-2 ⟨v, w⟩ ≤ |v|² + |w|²`. -/
private theorem covMono_neg_two_inner_le (v w : E) :
    -(2 * inner ℝ v w) ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := norm_add_sq_real v w
  have h0 := sq_nonneg ‖v + w‖
  linarith only [h, h0]

/-- The flat Laplacian of the constant weight `1` vanishes. -/
private theorem covMono_flatLap_one (x : Torus2) :
    flatLap (fun _ : Torus2 => (1 : ℝ)) x = 0 := by
  simp [flatLap, torusPartial]

/-- Spatial absorption step of (4103). For a skew-adjoint action and `G = Σⱼ ∇_{A,j} Hⱼ`,
covariant integration by parts and pointwise Young give
`2 ∫ ⟨u, G⟩ ≤ ∫ Σⱼ |∇_{A,j} u|² + ∫ Σⱼ |Hⱼ|²`. -/
theorem two_integral_inner_sum_covD_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → E} {H : Fin 2 → Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hH : ∀ j, ContDiff ℝ 1 (H j ∘ torusProj)) :
    2 * ∫ x, inner ℝ (u x) (∑ j : Fin 2, covD act A j (H j) x) ≤
      (∫ x, ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2) + ∫ x, ∑ j : Fin 2, ‖H j x‖ ^ 2 := by
  have hCov {w : Torus2 → E} (hw : ContDiff ℝ 1 (w ∘ torusProj)) (j : Fin 2) :
      Continuous (covD act A j w) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by norm_num))
        (by rwa [zero_add]) j).continuous
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hHc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hH j).continuous
  have hcross : Continuous (fun x => ∑ j : Fin 2, inner ℝ (covD act A j u x) (H j x)) :=
    continuous_finsetSum _ fun j _ => (hCov hu j).inner (hHc j)
  have hgrad : Continuous (fun x => ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2) :=
    continuous_finsetSum _ fun j _ => (hCov hu j).norm.pow 2
  have hsrc : Continuous (fun x => ∑ j : Fin 2, ‖H j x‖ ^ 2) :=
    continuous_finsetSum _ fun j _ => (hHc j).norm.pow 2
  -- Covariant integration by parts, one direction at a time.
  have hibp : ∫ x, inner ℝ (u x) (∑ j : Fin 2, covD act A j (H j) x) =
      -∫ x, ∑ j : Fin 2, inner ℝ (covD act A j u x) (H j x) := by
    simp only [inner_sum]
    rw [integral_finsetSum _ fun j _ => covMono_integrable (huc.inner (hCov (hH j) j)),
      integral_finsetSum _ fun j _ => covMono_integrable ((hCov hu j).inner (hHc j)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_inner_covD_eq_neg_of_skew act hact hA hu (hH j) j, neg_neg]
  -- Young pointwise, then integrate.
  have hmono : ∫ x, -(2 * ∑ j : Fin 2, inner ℝ (covD act A j u x) (H j x)) ≤
      ∫ x, ((∑ j : Fin 2, ‖covD act A j u x‖ ^ 2) + ∑ j : Fin 2, ‖H j x‖ ^ 2) :=
    integral_mono (covMono_integrable (hcross.const_mul 2).neg)
      (covMono_integrable (hgrad.add hsrc)) fun x => by
        simp only [Fin.sum_univ_two]
        linarith only [covMono_neg_two_inner_le (covD act A 0 u x) (H 0 x),
          covMono_neg_two_inner_le (covD act A 1 u x) (H 1 x)]
  rw [integral_neg, integral_const_mul,
    integral_add (covMono_integrable hgrad) (covMono_integrable hsrc)] at hmono
  rw [hibp]
  linarith only [hmono]

/-- **(4103), `p = 2`, on a slab `[a, b]`.** Internal helper. It takes the calculus hypotheses
of `integral_weighted_norm_sq_covHeat_identity` with `K ≡ 1`, and the forcing
`G = Σⱼ ∇_{B,j} Hⱼ` substituted into the equation. Extra hypotheses on `H`: `Hⱼ` and
`∇_{B,j} Hⱼ` are jointly continuous on `[a, b] × 𝕋²`, and `Hⱼ(t)` has a `C¹` lift for
`t ∈ (a, b)`. Then
`∫ |u(b)|² + ∫ₐᵇ ∫ Σⱼ |∇_{B,j} u|² ≤ ∫ |u(a)|² + ∫ₐᵇ ∫ Σⱼ |Hⱼ|²`. -/
theorem integral_norm_sq_covHeat_divergence_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u ut : ℝ → Torus2 → E} {H : Fin 2 → ℝ → Torus2 → E}
    (huc : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2))
    (hutc : Continuous (fun q : Icc a b × Torus2 => ut q.1 q.2))
    (hHc : ∀ j : Fin 2, Continuous (fun q : Icc a b × Torus2 => H j q.1 q.2))
    (hDHc : ∀ j : Fin 2,
      Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (H j q.1) q.2))
    (hDc : ∀ j : Fin 2,
      Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2))
    (hud : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hBs : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (B t ∘ torusProj))
    (hus : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hHs : ∀ t ∈ Ioo a b, ∀ j : Fin 2, ContDiff ℝ 1 (H j t ∘ torusProj))
    (hueq : ∀ t ∈ Ioo a b, ∀ x,
      ut t x = covLap act (B t) (u t) x + ∑ j : Fin 2, covD act (B t) j (H j t) x) :
    (∫ x, ‖u b x‖ ^ 2) +
        ∫ t in a..b, ∫ x, ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 ≤
      (∫ x, ‖u a x‖ ^ 2) + ∫ t in a..b, ∫ x, ∑ j : Fin 2, ‖H j t x‖ ^ 2 := by
  let G : ℝ → Torus2 → E := fun t x => ∑ j : Fin 2, covD act (B t) j (H j t) x
  have hGc : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2) :=
    continuous_finsetSum _ fun j _ => hDHc j
  have hid := integral_weighted_norm_sq_covHeat_identity act hact hab
    (K := fun _ _ => 1) (Kt := fun _ _ => 0) (G := G) continuous_const continuous_const
    huc hutc hGc hDc (fun t _ _ => hasDerivAt_const t 1) hud hBs hus
    (fun _ _ => contDiff_const) (fun _ _ x => by rw [covMono_flatLap_one, neg_zero]) hueq
  simp only [one_mul] at hid
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hiI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hD := covMono_continuous_integral
    (f := fun t x => ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2)
    (continuous_finsetSum _ fun j _ => (hDc j).norm.pow 2)
  have hF := covMono_continuous_integral (f := fun t x => inner ℝ (u t x) (G t x))
    (huc.inner hGc)
  have hN := covMono_continuous_integral (f := fun t x => ∑ j : Fin 2, ‖H j t x‖ ^ 2)
    (continuous_finsetSum _ fun j _ => (hHc j).norm.pow 2)
  have hle : (2 * ∫ t in a..b, ∫ x, inner ℝ (u t x) (G t x)) ≤
      (∫ t in a..b, ∫ x, ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2) +
        ∫ t in a..b, ∫ x, ∑ j : Fin 2, ‖H j t x‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hiI hD) (hiI hN)]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab ((hiI hF).const_mul 2)
      ((hiI hD).add (hiI hN)) fun t ht =>
        two_integral_inner_sum_covD_le act hact (hBs t ht) ((hus t ht).of_le one_le_two)
          (fun j => hHs t ht j)
  linarith only [hid, hle]

section GeneralExponent

open Filter

/-! ### Scalar torus calculus -/

private theorem covMonoP_translate (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

/-- A coordinate derivative depends only on the germ of the function. -/
theorem torusPartial_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : Torus2 → F} {x : Torus2} (h : f =ᶠ[𝓝 x] g) (j : Fin 2) :
    torusPartial j f x = torusPartial j g x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  unfold torusPartial
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (fun t : ℝ => torusProj (y + t • Pi.single j 1)) :=
    torusProj_isOpenQuotientMap.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ => torusProj (y + t • Pi.single j 1)) (𝓝 0)
      (𝓝 (torusProj y)) := by
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually h] with t ht'
  rwa [covMonoP_translate] at ht'

/-- Chain rule for a coordinate derivative of a real scalar composite. -/
theorem torusPartial_comp_real {φ : ℝ → ℝ} {f : Torus2 → ℝ} {φ' : ℝ} {x : Torus2}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hφ : HasDerivAt φ φ' (f x)) (j : Fin 2) :
    torusPartial j (fun y => φ (f y)) x = φ' * torusPartial j f x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hF : HasFDerivAt (φ ∘ (f ∘ torusProj)) (φ' • fderiv ℝ (f ∘ torusProj) y) y :=
    hφ.comp_hasFDerivAt y (hf y).hasFDerivAt
  rw [torusPartial_torusProj (h := fun y => φ (f y)) hF.differentiableAt j,
    torusPartial_torusProj (hf y) j]
  change fderiv ℝ (φ ∘ (f ∘ torusProj)) y _ = _
  rw [hF.fderiv]
  simp only [smul_apply, smul_eq_mul]

/-- Product rule for a coordinate derivative of real scalars (differentiability only at
the lifts of `x`). -/
theorem torusPartial_mul_real {f g : Torus2 → ℝ} {x : Torus2}
    (hf : ∀ y, torusProj y = x → DifferentiableAt ℝ (f ∘ torusProj) y)
    (hg : ∀ y, torusProj y = x → DifferentiableAt ℝ (g ∘ torusProj) y) (j : Fin 2) :
    torusPartial j (fun z => f z * g z) x =
      torusPartial j f x * g x + f x * torusPartial j g x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hF := (hf y rfl).hasFDerivAt.mul (hg y rfl).hasFDerivAt
  rw [torusPartial_torusProj (h := fun z => f z * g z) hF.differentiableAt j,
    torusPartial_torusProj (hf y rfl) j, torusPartial_torusProj (hg y rfl) j]
  change fderiv ℝ ((f ∘ torusProj) * (g ∘ torusProj)) y _ = _
  rw [hF.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Function.comp_apply]
  ring

theorem torusPartial_add_const_apply (f : Torus2 → ℝ) (c : ℝ) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => f y + c) x = torusPartial j f x := by
  change deriv (fun t : ℝ => f (x + Pi.single j (t : AddCircle (2 * Real.pi))) + c) 0 = _
  exact deriv_add_const c

/-! ### The real profile `φ(s) = s^(p/2)/p` -/

private theorem covMonoP_hasDerivAt_phi {p s : ℝ} (hp : p ≠ 0) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => r ^ (p / 2) / p) (s ^ ((p - 2) / 2) / 2) s := by
  have h := (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hs.ne')).div_const p
  convert h using 1
  rw [show p / 2 - 1 = (p - 2) / 2 by ring]
  field_simp

private theorem covMonoP_hasDerivAt_dphi {p s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => r ^ ((p - 2) / 2) / 2) ((p - 2) / 4 * s ^ ((p - 4) / 2)) s := by
  have h := (Real.hasDerivAt_rpow_const (p := (p - 2) / 2) (Or.inl hs.ne')).div_const 2
  convert h using 1
  rw [show (p - 2) / 2 - 1 = (p - 4) / 2 by ring]
  ring

variable {𝔨 E : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Exact second chain rule: at a point with `‖u x‖² + ε > 0`,
`Δ((‖u‖²+ε)^(p/2)/p) = (p-2)/4 (‖u‖²+ε)^((p-4)/2) Σⱼ (∂ⱼ‖u‖²)²
  + (‖u‖²+ε)^((p-2)/2)/2 · Δ‖u‖²`. -/
theorem flatLap_rpow_norm_sq_add_eq {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {p ε : ℝ} (hp : p ≠ 0) {x : Torus2} (hx : 0 < ‖u x‖ ^ 2 + ε) :
    flatLap (fun y => (‖u y‖ ^ 2 + ε) ^ (p / 2) / p) x =
      (p - 2) / 4 * (‖u x‖ ^ 2 + ε) ^ ((p - 4) / 2) *
          ∑ j : Fin 2, torusPartial j (fun y => ‖u y‖ ^ 2) x ^ 2 +
        (‖u x‖ ^ 2 + ε) ^ ((p - 2) / 2) / 2 * flatLap (fun y => ‖u y‖ ^ 2) x := by
  have hn : ContDiff ℝ 2 ((fun y => ‖u y‖ ^ 2) ∘ torusProj) := (contDiff_norm_sq ℝ).comp hu
  have hw : ContDiff ℝ 2 ((fun y => ‖u y‖ ^ 2 + ε) ∘ torusProj) := hn.add contDiff_const
  have hw1 : Differentiable ℝ ((fun y => ‖u y‖ ^ 2 + ε) ∘ torusProj) :=
    hw.differentiable (by norm_num)
  have hwc : Continuous (fun y => ‖u y‖ ^ 2 + ε) :=
    continuous_of_continuous_comp_torusProj hw.continuous
  have hU : ∀ᶠ y in 𝓝 x, 0 < ‖u y‖ ^ 2 + ε := (hwc.tendsto x).eventually (lt_mem_nhds hx)
  have hfirst (j : Fin 2) :
      torusPartial j (fun y => (‖u y‖ ^ 2 + ε) ^ (p / 2) / p) =ᶠ[𝓝 x]
        fun y => (‖u y‖ ^ 2 + ε) ^ ((p - 2) / 2) / 2 *
          torusPartial j (fun y => ‖u y‖ ^ 2) y := by
    filter_upwards [hU] with y hy
    have h := torusPartial_comp_real (φ := fun r : ℝ => r ^ (p / 2) / p) hw1
      (covMonoP_hasDerivAt_phi hp hy) j
    rw [torusPartial_add_const_apply] at h
    exact h
  have hsecond (j : Fin 2) :
      torusPartial j (torusPartial j (fun y => (‖u y‖ ^ 2 + ε) ^ (p / 2) / p)) x =
        (p - 2) / 4 * (‖u x‖ ^ 2 + ε) ^ ((p - 4) / 2) *
            torusPartial j (fun y => ‖u y‖ ^ 2) x ^ 2 +
          (‖u x‖ ^ 2 + ε) ^ ((p - 2) / 2) / 2 *
            torusPartial j (torusPartial j (fun y => ‖u y‖ ^ 2)) x := by
    rw [torusPartial_congr_of_eventuallyEq (hfirst j) j]
    have hg : ∀ y, torusProj y = x → DifferentiableAt ℝ
        ((fun z => (‖u z‖ ^ 2 + ε) ^ ((p - 2) / 2) / 2) ∘ torusProj) y := by
      intro y hy
      have hd := covMonoP_hasDerivAt_dphi (p := p)
        (show 0 < ‖u (torusProj y)‖ ^ 2 + ε by rw [hy]; exact hx)
      exact (hd.comp_hasFDerivAt y (hw1 y).hasFDerivAt).differentiableAt
    have hh : ∀ y, torusProj y = x →
        DifferentiableAt ℝ (torusPartial j (fun z => ‖u z‖ ^ 2) ∘ torusProj) y :=
      fun y _ => differentiable_torusPartial_lift hn j y
    have hc := torusPartial_comp_real (φ := fun r : ℝ => r ^ ((p - 2) / 2) / 2) hw1
      (covMonoP_hasDerivAt_dphi (p := p) hx) j
    rw [torusPartial_add_const_apply] at hc
    rw [torusPartial_mul_real hg hh j, hc]
    ring
  simp only [flatLap, hsecond, Fin.sum_univ_two]
  ring

/-- **Regularized general-`p` covariant monotonicity, pointwise.** Internal helper: for
`ε > 0` it holds everywhere; for `ε = 0` see the off-zeros form below. -/
theorem hasDerivAt_weighted_rpow_norm_sq_add_covHeat_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {p ε : ℝ} (hp : 2 ≤ p)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u G : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ} {t : ℝ}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (x : Torus2) (hx : 0 < ‖u t x‖ ^ 2 + ε) {dK : ℝ} {du : E}
    (hKd : HasDerivAt (fun s => K s x) dK t) (hud : HasDerivAt (fun s => u s x) du t)
    (hKeq : dK = -flatLap (K t) x) (hueq : du = covLap act (B t) (u t) x + G t x) :
    HasDerivAt (fun s => K s x * ((‖u s x‖ ^ 2 + ε) ^ (p / 2) / p))
      (-(flatLap (K t) x) * ((‖u t x‖ ^ 2 + ε) ^ (p / 2) / p) +
        K t x * flatLap (fun y => (‖u t y‖ ^ 2 + ε) ^ (p / 2) / p) x -
        K t x * ((p - 2) / 4 * (‖u t x‖ ^ 2 + ε) ^ ((p - 4) / 2) *
              ∑ j : Fin 2, torusPartial j (fun y => ‖u t y‖ ^ 2) x ^ 2 +
            (‖u t x‖ ^ 2 + ε) ^ ((p - 2) / 2) * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 -
            (‖u t x‖ ^ 2 + ε) ^ ((p - 2) / 2) * inner ℝ (u t x) (G t x))) t := by
  have hp0 : p ≠ 0 := by linarith
  have hn := hasDerivAt_norm_sq_covHeat_of_skew act hact hB hu x hud
  have hq : HasDerivAt (fun s => (‖u s x‖ ^ 2 + ε) ^ (p / 2) / p)
      ((‖u t x‖ ^ 2 + ε) ^ ((p - 2) / 2) / 2 *
        (flatLap (fun y => ‖u t y‖ ^ 2) x +
          2 * inner ℝ (u t x) (du - covLap act (B t) (u t) x) -
          2 * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2)) t := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (covMonoP_hasDerivAt_phi hp0 hx).scomp t (hn.add_const ε)
  convert hKd.mul hq using 1
  rw [flatLap_rpow_norm_sq_add_eq hu hp0 hx,
    flatLap_norm_sq_eq_covLap_of_skew act hact hB hu x, hKeq, hueq, add_sub_cancel_left]
  ring

private theorem covMonoP_rpow_eq (a r : ℝ) (ha : 0 ≤ a) : a ^ r = (a ^ 2 + 0) ^ (r / 2) := by
  rw [add_zero, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

private theorem covMonoP_rpow_sq (a r : ℝ) (ha : 0 ≤ a) :
    (a ^ (r / 2)) ^ 2 = (a ^ 2 + 0) ^ (r / 2) := by
  rw [← covMonoP_rpow_eq a r ha, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

/-- **General-`p` covariant monotonicity, pointwise off the zeros of `u`** (exact source
form, `p ≥ 2`). -/
theorem hasDerivAt_weighted_rpow_norm_covHeat_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {p : ℝ} (hp : 2 ≤ p)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u G : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ} {t : ℝ}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (x : Torus2) (hx : u t x ≠ 0) {dK : ℝ} {du : E}
    (hKd : HasDerivAt (fun s => K s x) dK t) (hud : HasDerivAt (fun s => u s x) du t)
    (hKeq : dK = -flatLap (K t) x) (hueq : du = covLap act (B t) (u t) x + G t x) :
    HasDerivAt (fun s => K s x * (‖u s x‖ ^ p / p))
      (-(flatLap (K t) x) * (‖u t x‖ ^ p / p) +
        K t x * flatLap (fun y => ‖u t y‖ ^ p / p) x -
        K t x * ((p - 2) / 4 * ∑ j : Fin 2,
              (‖u t x‖ ^ ((p - 4) / 2) * torusPartial j (fun y => ‖u t y‖ ^ 2) x) ^ 2 +
            ‖u t x‖ ^ (p - 2) * ∑ j : Fin 2, ‖covD act (B t) j (u t) x‖ ^ 2 -
            ‖u t x‖ ^ (p - 2) * inner ℝ (u t x) (G t x))) t := by
  have hx' : 0 < ‖u t x‖ ^ 2 + 0 := by
    rw [add_zero]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  have h := hasDerivAt_weighted_rpow_norm_sq_add_covHeat_of_skew act hact hp hB hu x hx'
    hKd hud hKeq hueq
  have hfun : (fun s => K s x * (‖u s x‖ ^ p / p)) =
      fun s => K s x * ((‖u s x‖ ^ 2 + 0) ^ (p / 2) / p) := by
    funext s
    rw [covMonoP_rpow_eq ‖u s x‖ p (norm_nonneg _)]
  have hflat : (fun y => ‖u t y‖ ^ p / p) = fun y => (‖u t y‖ ^ 2 + 0) ^ (p / 2) / p := by
    funext y
    rw [covMonoP_rpow_eq ‖u t y‖ p (norm_nonneg _)]
  rw [hfun, hflat]
  convert h using 1
  simp only [mul_pow, covMonoP_rpow_sq ‖u t x‖ (p - 4) (norm_nonneg _), ← Finset.mul_sum]
  rw [covMonoP_rpow_eq ‖u t x‖ p (norm_nonneg _),
    covMonoP_rpow_eq ‖u t x‖ (p - 2) (norm_nonneg _)]
  ring

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- Cauchy–Schwarz control of the cubic term: `|∂ⱼ‖u‖²|² ≤ 4 ‖u‖² ‖∇_{A,j} u‖²`. -/
theorem sq_torusPartial_norm_sq_le_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (A : Torus2 → OneFormVal 𝔨) {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ‖u y‖ ^ 2) x ^ 2 ≤ 4 * ‖u x‖ ^ 2 * ‖covD act A j u x‖ ^ 2 := by
  have h : torusPartial j (fun y => ‖u y‖ ^ 2) x = 2 * inner ℝ (u x) (covD act A j u x) := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [torusPartial_inner_eq_covD_of_skew act hact A hu hu j x,
      real_inner_comm (covD act A j u x)]
    ring
  have hcs := abs_real_inner_le_norm (u x) (covD act A j u x)
  rw [h]
  calc (2 * inner ℝ (u x) (covD act A j u x)) ^ 2
      = 4 * |inner ℝ (u x) (covD act A j u x)| ^ 2 := by rw [sq_abs]; ring
    _ ≤ 4 * (‖u x‖ * ‖covD act A j u x‖) ^ 2 := by gcongr
    _ = 4 * ‖u x‖ ^ 2 * ‖covD act A j u x‖ ^ 2 := by ring

omit [FiniteDimensional ℝ E] in
/-- For `ε > 0` the regularized density lifts to a `C²` function (for the integrated form). -/
theorem contDiff_rpow_norm_sq_add {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    ContDiff ℝ 2 ((fun y => (‖u y‖ ^ 2 + ε) ^ (p / 2) / p) ∘ torusProj) := by
  have hw : ContDiff ℝ 2 (fun z => ‖u (torusProj z)‖ ^ 2 + ε) :=
    ((contDiff_norm_sq ℝ).comp hu).add contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro z
  have hpos : 0 < ‖u (torusProj z)‖ ^ 2 + ε := by positivity
  exact ((Real.contDiffAt_rpow_const_of_ne hpos.ne').comp z hw.contDiffAt).div_const p

end GeneralExponent

end YangMillsGlobal

end
