/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.YMFlow.Gauge.ParameterDependence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Transport along based space–time rays

The transport solves the specified left ODE with zero temporal connection.
The reparametrization identity identifies its value at an interior ray parameter
with the endpoint transport of the corresponding shorter segment.
-/

public section

namespace YangMillsGlobal

universe u

namespace RayDerivative

open TemporalGauge

open Set Function MeasureTheory intervalIntegral
open scoped Topology

variable {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : ℝ}

/-- Partial parameter derivative of a field that is `C¹` within the slab, at every
time of the closed slab, endpoints included. -/
private theorem hasFDerivAt_slab_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × ℝ → F)
    (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc a b)) (p : P) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun q : P => f (q, t))
      ((fderivWithin ℝ f (univ ×ˢ Icc a b) (p, t)).comp (ContinuousLinearMap.inl ℝ P ℝ)) p := by
  have hd : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ Icc a b) (p, t))
      (univ ×ˢ Icc a b) (p, t) :=
    (hf.differentiableOn (by simp) (p, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hsec : HasFDerivAt (fun r : P => (r, t)) (ContinuousLinearMap.inl ℝ P ℝ) p := by
    simpa only [ContinuousLinearMap.inl, id_eq] using
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  simpa only [Function.comp_def] using
    hd.comp_hasFDerivAt p hsec (Filter.Eventually.of_forall fun r : P =>
      (show (r, t) ∈ univ ×ˢ Icc a b from ⟨mem_univ _, ht⟩))

omit [CompleteSpace E] in
/-- The first-order step of `contDiff_curryTimeCurve_nat`, extracted: the
Fréchet derivative of the curried curve, with its value at every slab time. -/
private theorem exists_hasFDerivAt_curryTimeCurve (hab : a < b) (f : P × ℝ → E)
    (hc : ContinuousOn f (univ ×ˢ Icc a b)) (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc a b))
    (p : P) :
    ∃ D : C(Icc a b, P →L[ℝ] E),
      HasFDerivAt (curryTimeCurve f hc) (curryDerivativeCLM D) p ∧
      ∀ t : Icc a b, D t = fderiv ℝ (fun q : P => f (q, t.1)) p := by
  let slab : Set (P × ℝ) := univ ×ˢ Icc a b
  have hslab : UniqueDiffOn ℝ slab := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  let G : P × ℝ → P →L[ℝ] E := fun z =>
    (fderivWithin ℝ f slab z).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hG : ContDiffOn ℝ 0 G slab :=
    (hf.fderivWithin hslab (m := 0) (by simp)).clm_comp contDiffOn_const
  let cG := curryTimeCurve G hG.continuousOn
  refine ⟨cG p, hasFDerivAt_curve_of_pointwise _ cG p
    (continuous_curryTimeCurve G hG.continuousOn).continuousAt (fun q s => ?_), fun s => ?_⟩
  · simpa only [curryTimeCurve_apply, cG, G] using hasFDerivAt_slab_slice f hf q s.2
  · exact (hasFDerivAt_slab_slice f hf p s.2).fderiv.symm

omit [CompleteSpace E] in
/-- Exact evaluation of the Fréchet derivative of `curryTimeCurve` at every point
of `Icc a b`, in particular at `⟨a, le_rfl, hab.le⟩` and `⟨b, hab.le, le_rfl⟩`. -/
private theorem fderiv_curryTimeCurve_apply (hab : a < b) (f : P × ℝ → E)
    (hc : ContinuousOn f (univ ×ˢ Icc a b)) (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc a b))
    (p v : P) (t : Icc a b) :
    fderiv ℝ (curryTimeCurve f hc) p v t = fderiv ℝ (fun q : P => f (q, t.1)) p v := by
  obtain ⟨D, hD, hDt⟩ := exists_hasFDerivAt_curryTimeCurve hab f hc hf p
  rw [hD.fderiv, curryDerivativeCLM_apply, hDt]

/-- Differentiated Volterra identity for a constant initial datum:
`W = V(∂ₚc[v]) Φ + V(c) W`, where `W = DΦ(p)v`. -/
private theorem fderiv_parameterLinearSolution_const_eq (hab : a < b)
    (A : P × ℝ → E →L[ℝ] E) (hc : ContinuousOn A (univ ×ˢ Icc a b))
    (hA : ContDiffOn ℝ 1 A (univ ×ˢ Icc a b)) (x₀ : E) (p v : P) :
    fderiv ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p v =
      volterraCLM hab.le (fderiv ℝ (curryTimeCurve A hc) p v)
          (parameterLinearSolution hab.le A hc (fun _ => x₀) p) +
        volterraCLM hab.le (curryTimeCurve A hc p)
          (fderiv ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p v) := by
  obtain ⟨D, hD, -⟩ := exists_hasFDerivAt_curryTimeCurve hab A hc hA p
  have hRes : DifferentiableAt ℝ (fun B : C(Icc a b, E →L[ℝ] E) =>
      volterraResolvent hab.le B (ContinuousMap.const (Icc a b) x₀)) (curryTimeCurve A hc p) :=
    ((contDiff_volterraResolvent hab.le (m := 1)).differentiable (by simp)
      (curryTimeCurve A hc p)).clm_apply (differentiableAt_const _)
  have hΦd : DifferentiableAt ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p :=
    (hRes.comp p hD.differentiableAt : DifferentiableAt ℝ
      ((fun B : C(Icc a b, E →L[ℝ] E) =>
        volterraResolvent hab.le B (ContinuousMap.const (Icc a b) x₀)) ∘ curryTimeCurve A hc) p)
  have hΦ := hΦd.hasFDerivAt
  have hV : HasFDerivAt (fun q => volterraCLM hab.le (curryTimeCurve A hc q))
      ((volterraCLM hab.le).comp (curryDerivativeCLM D)) p :=
    (volterraCLM (E := E) hab.le).hasFDerivAt.comp p hD
  have hR := (hasFDerivAt_const (ContinuousMap.const (Icc a b) x₀) p).add (hV.clm_apply hΦ)
  have hR' := hR.congr_of_eventuallyEq (f₁ := parameterLinearSolution hab.le A hc (fun _ => x₀))
    (Filter.Eventually.of_forall fun q =>
      solveVolterra_eq hab.le (curryTimeCurve A hc q) (ContinuousMap.const (Icc a b) x₀))
  have h := congrArg (fun L => L v) (hR'.unique hΦ)
  simp only [add_apply, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
  rw [hD.fderiv]
  exact h.symm.trans (add_comm _ _)

/-- The parameter derivative of the evolution solves the differentiated linear
equation within the closed slab, endpoints included. -/
private theorem hasDerivWithinAt_fderiv_parameterLinearSolution_const (hab : a < b)
    (A : P × ℝ → E →L[ℝ] E) (hc : ContinuousOn A (univ ×ˢ Icc a b))
    (hA : ContDiffOn ℝ 1 A (univ ×ˢ Icc a b)) (x₀ : E) (p v : P)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (extendCurve hab.le (fderiv ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p v))
      (fderiv ℝ (fun q : P => A (q, t)) p v
          (parameterLinearSolution hab.le A hc (fun _ => x₀) p ⟨t, ht⟩) +
        A (p, t) (fderiv ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p v ⟨t, ht⟩))
      (Icc a b) t := by
  have heq := fderiv_parameterLinearSolution_const_eq hab A hc hA x₀ p v
  have hd := (hasDerivWithinAt_volterraCLM hab.le (fderiv ℝ (curryTimeCurve A hc) p v)
      (parameterLinearSolution hab.le A hc (fun _ => x₀) p) t ht).add
    (hasDerivWithinAt_volterraCLM hab.le (curryTimeCurve A hc p)
      (fderiv ℝ (parameterLinearSolution hab.le A hc (fun _ => x₀)) p v) t ht)
  rw [fderiv_curryTimeCurve_apply hab A hc hA p v ⟨t, ht⟩] at hd
  apply hd.congr_of_mem _ ht
  intro s hs
  simp only [Pi.add_apply]
  rw [extendCurve_of_mem hab.le _ hs, extendCurve_of_mem hab.le _ hs,
    extendCurve_of_mem hab.le _ hs]
  simpa only [ContinuousMap.add_apply] using
    congrArg (fun w : C(Icc a b, E) => w ⟨s, hs⟩) heq


end RayDerivative


open Filter Set
open scoped ContDiff Topology

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
theorem connectionAlongRay_rescale
    (B : ℝ → Torus2 → OneFormVal 𝔤) (s : ℝ) (y : Fin 2 → ℝ)
    (lag : ℝ) (δ : Fin 2 → ℝ) (σ r : ℝ) :
    connectionAlongRay B s y (σ * lag) (σ • δ) r =
      σ • connectionAlongRay B s y lag δ (σ * r) := by
  have hTime : r * (σ * lag) = (σ * r) * lag := by ring
  have hSpace : r • (σ • δ) = (σ * r) • δ := by rw [smul_smul, mul_comm r σ]
  simp only [connectionAlongRay, hTime, hSpace, Pi.smul_apply, smul_eq_mul]
  rw [Finset.smul_sum]
  congr 1
  ext j
  rw [mul_smul]

theorem hasDerivWithinAt_transportAlongRay_rescale
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (s : ℝ) (y : Fin 2 → ℝ) (lag : ℝ) (δ : Fin 2 → ℝ) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {P : ℝ → E →L[ℝ] E}
    (hP : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
      ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (P r))
      (Icc 0 1) r)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun a => P (σ * a))
      ((-act.toContinuousBilinearMap (connectionAlongRay B s y (σ * lag) (σ • δ) r)).comp
        (P (σ * r))) (Icc 0 1) r := by
  have hMaps : MapsTo (fun a => σ * a) (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro a ha
    exact ⟨mul_nonneg hσ.1 ha.1, (mul_le_mul_of_nonneg_right hσ.2 ha.1).trans
      (by simpa only [one_mul] using ha.2)⟩
  have hTime : HasDerivWithinAt (fun a : ℝ => σ * a) σ (Icc 0 1) r := by
    have h := (hasDerivAt_id r).const_mul σ
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hComp := (hP (σ * r) (hMaps hr)).scomp r hTime hMaps
  rw [connectionAlongRay_rescale, map_smul, ← smul_neg, ContinuousLinearMap.smul_comp]
  exact hComp

/-- The isometric transport from the identity along the segment with displacement
`(lag, δ)`. A value of the curve is used for a ray parameter in `[0,1]`. -/
@[expose] noncomputable def transportAlongRay
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (lag : ℝ) (δ : Fin 2 → ℝ) : ℝ → E →L[ℝ] E :=
  if hlag : lag ∈ Icc 0 (T - s) then
    (exists_isometric_transport_alongRay act hSkew hlag.1
      (hB.mono (prod_mono (Icc_subset_Icc_right (by linarith [hlag.2])) Subset.rfl)) y δ).choose
  else fun _ => ContinuousLinearMap.id ℝ E

theorem transportAlongRay_spec
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) :
    let P := transportAlongRay act hSkew hB y lag δ
    P 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
        ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (P r))
        (Icc 0 1) r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ u v : E, inner ℝ (P r u) (P r v) = inner ℝ u v) ∧
      (∀ Q : ℝ → E →L[ℝ] E, Q 0 = ContinuousLinearMap.id ℝ E →
        (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q
          ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q r))
          (Icc 0 1) r) → EqOn P Q (Icc 0 1)) := by
  dsimp only
  rw [transportAlongRay, dite_eq_left hlag]
  exact (exists_isometric_transport_alongRay act hSkew hlag.1
    (hB.mono (prod_mono (Icc_subset_Icc_right (by linarith [hlag.2])) Subset.rfl)) y δ).choose_spec

/-- Moving to a subsegment rescales the unit interval by the same factor. -/
theorem transportAlongRay_rescale
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s))
    {σ r : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    transportAlongRay act hSkew hB y (σ * lag) (σ • δ) r =
      transportAlongRay act hSkew hB y lag δ (σ * r) := by
  have hSub : σ * lag ∈ Icc (0 : ℝ) (T - s) :=
    ⟨mul_nonneg hσ.1 hlag.1, (mul_le_mul_of_nonneg_right hσ.2 hlag.1).trans
      (by simpa only [one_mul] using hlag.2)⟩
  obtain ⟨hInit, hDeriv, _, _⟩ := transportAlongRay_spec act hSkew hB y δ hlag
  have hUnique := (transportAlongRay_spec act hSkew hB y (σ • δ) hSub).2.2.2
  apply hUnique (fun a => transportAlongRay act hSkew hB y lag δ (σ * a))
    (by simpa only [mul_zero] using hInit) _ hr
  exact fun a ha => hasDerivWithinAt_transportAlongRay_rescale act B s y lag δ hσ hDeriv a ha

/-- A smooth clamp of the time lag: the identity near an interior lag, with values
in the closed gap. -/
private theorem exists_smooth_lagClamp {lag₀ c : ℝ} (h : lag₀ ∈ Ioo 0 c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, g x ∈ Icc 0 c) ∧
      ∀ᶠ x in 𝓝 lag₀, g x = x := by
  obtain ⟨ε, hε0, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ lag₀ ∧ ε ≤ c - lag₀ :=
    ⟨min lag₀ (c - lag₀), lt_min h.1 (sub_pos.mpr h.2), min_le_left _ _, min_le_right _ _⟩
  let ρ : ContDiffBump lag₀ := ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩
  refine ⟨fun x => lag₀ + ρ x * (x - lag₀),
    contDiff_const.add (ρ.contDiff.mul (contDiff_id.sub contDiff_const)), fun x => ?_, ?_⟩
  · change lag₀ + ρ x * (x - lag₀) ∈ Icc 0 c
    have hbound : |ρ x * (x - lag₀)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg ρ.nonneg]
      by_cases hx : dist x lag₀ < ε
      · rw [Real.dist_eq] at hx
        exact (mul_le_of_le_one_left (abs_nonneg _) ρ.le_one).trans hx.le
      · rw [ρ.zero_of_le_dist (not_lt.mp hx), zero_mul]
        exact hε0.le
    have h3 := abs_le.mp hbound
    rw [mem_Icc]
    constructor <;> linarith [h3.1, h3.2]
  · filter_upwards [Metric.closedBall_mem_nhds lag₀ (half_pos hε0)] with x hx
    rw [ρ.one_of_mem_closedBall hx]
    ring

omit [FiniteDimensional ℝ 𝔤] in
/-- Joint smoothness of the ray contraction in clamped lag, displacement and ray
parameter, on the whole closed parameter interval. -/
private theorem contDiffOn_connectionAlongRay_param
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgr : ∀ x, g x ∈ Icc 0 (T - s)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => connectionAlongRay B s y (g z.1.1) z.1.2 z.2)
      (univ ×ˢ Icc 0 1) := by
  let ray : (ℝ × (Fin 2 → ℝ)) × ℝ → ℝ × (Fin 2 → ℝ) :=
    fun z => (s + z.2 * g z.1.1, y + z.2 • z.1.2)
  have hray : ContDiff ℝ (⊤ : ℕ∞) ray :=
    (contDiff_const.add (contDiff_snd.mul (hg.comp (contDiff_fst.comp contDiff_fst)))).prodMk
      (contDiff_const.add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  have hMaps : MapsTo ray (univ ×ˢ Icc 0 1) (Icc s T ×ˢ univ) := by
    intro z hz
    have h0 := (hgr z.1.1).1
    have h1 := (hgr z.1.1).2
    have hle := mul_le_mul_of_nonneg_right hz.2.2 h0
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_add_of_nonneg_right (mul_nonneg hz.2.1 h0)
    · change s + z.2 * g z.1.1 ≤ T
      linarith
  have hAlong : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => B (ray z).1 (torusProj (ray z).2))
      (univ ×ˢ Icc 0 1) :=
    hB.comp hray.contDiffOn hMaps
  have hCoord (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => z.1.2 j • B (ray z).1 (torusProj (ray z).2) j)
      (univ ×ˢ Icc 0 1) :=
    (((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).contDiffOn).smul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hAlong)
  apply ((hCoord 0).add (hCoord 1)).congr
  intro z _
  simp only [connectionAlongRay, Fin.sum_univ_two, ray]

/-- Smooth dependence of a unit-interval linear evolution on a parameter in
`ℝ × (Fin 2 → ℝ)`, lifted to the universe of the state space. -/
private theorem exists_contDiff_unitLinearSolution {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (C : (ℝ × (Fin 2 → ℝ)) × ℝ → F →L[ℝ] F)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C (univ ×ˢ Icc 0 1)) (x₀ : F) :
    ∃ Φ : ℝ × (Fin 2 → ℝ) → C(Icc (0 : ℝ) 1, F), ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      (∀ p, Φ p ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
        ∀ r (hr : r ∈ Icc (0 : ℝ) 1), HasDerivWithinAt
          (TemporalGauge.extendCurve zero_le_one (Φ p)) (C (p, r) (Φ p ⟨r, hr⟩))
          (Icc 0 1) r) ∧
      ∀ p v r (hr : r ∈ Icc (0 : ℝ) 1), HasDerivWithinAt
        (TemporalGauge.extendCurve zero_le_one (fderiv ℝ Φ p v))
        (fderiv ℝ (fun q => C (q, r)) p v (Φ p ⟨r, hr⟩) +
          C (p, r) (fderiv ℝ Φ p v ⟨r, hr⟩)) (Icc 0 1) r := by
  let L : ULift.{u} (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] ℝ × (Fin 2 → ℝ) := ContinuousLinearEquiv.ulift
  let Cup : ULift.{u} (ℝ × (Fin 2 → ℝ)) × ℝ → F →L[ℝ] F := fun z => C (L z.1, z.2)
  have hCup : ContDiffOn ℝ (⊤ : ℕ∞) Cup (univ ×ˢ Icc 0 1) :=
    hC.comp ((L.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  let Ψ := TemporalGauge.parameterLinearSolution zero_le_one Cup hCup.continuousOn (fun _ => x₀)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    TemporalGauge.contDiff_parameterLinearSolution zero_lt_one Cup hCup (fun _ => x₀) contDiff_const
  refine ⟨fun p => Ψ (L.symm p), ?_, (fun p => ⟨?_, fun r hr => ?_⟩), ?_⟩
  · exact (TemporalGauge.contDiff_parameterLinearSolution zero_lt_one Cup hCup
      (fun _ => x₀) contDiff_const).comp L.symm.contDiff
  · exact TemporalGauge.parameterLinearSolution_initial zero_le_one Cup hCup.continuousOn _ _
  · have h := TemporalGauge.hasDerivWithinAt_parameterLinearSolution zero_le_one Cup
      hCup.continuousOn (fun _ => x₀) (L.symm p) r hr
    have hcoef : Cup (L.symm p, r) = C (p, r) :=
      congrArg (fun q => C (q, r)) (L.apply_symm_apply p)
    rw [hcoef] at h
    exact h
  · intro p v r hr
    have hCup₁ : ContDiffOn ℝ 1 Cup (univ ×ˢ Icc (0 : ℝ) 1) := hCup.of_le (by simp)
    have h := RayDerivative.hasDerivWithinAt_fderiv_parameterLinearSolution_const
      zero_lt_one Cup hCup.continuousOn hCup₁ x₀ (L.symm p) (L.symm v) r hr
    have hDerivative : fderiv ℝ (fun q => Ψ (L.symm q)) p v =
        fderiv ℝ Ψ (L.symm p) (L.symm v) := by
      have hΨp := (hΨ.differentiable (by simp) (L.symm p)).hasFDerivAt
      have hComp := hΨp.comp p L.symm.hasFDerivAt
      exact congrArg (fun D : (ℝ × (Fin 2 → ℝ)) →L[ℝ] C(Icc (0 : ℝ) 1, F) => D v)
        hComp.fderiv
    have hSlice : ContDiff ℝ (⊤ : ℕ∞) (fun q => C (q, r)) :=
      hC.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hr⟩)
    have hDerivativeC : fderiv ℝ (fun q => Cup (q, r)) (L.symm p) (L.symm v) =
        fderiv ℝ (fun q => C (q, r)) p v := by
      have hCp := (hSlice.differentiable (by simp) p).hasFDerivAt
      have hLp := hCp.comp (L.symm p) L.hasFDerivAt
      have hEq := congrArg (fun D : ULift.{u} (ℝ × (Fin 2 → ℝ)) →L[ℝ] F →L[ℝ] F =>
        D (L.symm v)) hLp.fderiv
      simpa only [Function.comp_def, Cup, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] using hEq
    change HasDerivWithinAt
      (TemporalGauge.extendCurve zero_le_one (fderiv ℝ (fun q => Ψ (L.symm q)) p v)) _ _ _
    rw [hDerivative]
    simpa only [Ψ, hDerivativeC, Cup, L.apply_symm_apply] using h

/-- Near every interior positive lag, the unit-parameter ray transport is given by
one smooth curve-valued map of lag and straight displacement, uniformly on the
closed ray parameter interval. Every actual transport equals it, by uniqueness. -/
private theorem exists_contDiff_rayTransport_core
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag₀ : ℝ} (hlag₀ : lag₀ ∈ Ioo 0 (T - s)) :
    ∃ U ∈ 𝓝 lag₀, ∃ Φ : ℝ × (Fin 2 → ℝ) → C(Icc (0 : ℝ) 1, E →L[ℝ] E),
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      (∀ lag ∈ U, ∀ (δ : Fin 2 → ℝ) (Q : ℝ → E →L[ℝ] E), Q 0 = ContinuousLinearMap.id ℝ E →
        (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q
          ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q r))
          (Icc 0 1) r) →
        ∀ r : Icc (0 : ℝ) 1, Q r = Φ (lag, δ) r) ∧
      ∀ (δ : Fin 2 → ℝ) (v : ℝ × (Fin 2 → ℝ)) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1),
        HasDerivWithinAt (TemporalGauge.extendCurve zero_le_one (fderiv ℝ Φ (lag₀, δ) v))
          ((-act.toContinuousBilinearMap (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
              connectionAlongRay B s y q.1 q.2 r) (lag₀, δ) v)).comp (Φ (lag₀, δ) ⟨r, hr⟩) -
            (act.toContinuousBilinearMap (connectionAlongRay B s y lag₀ δ r)).comp
              (fderiv ℝ Φ (lag₀, δ) v ⟨r, hr⟩)) (Icc 0 1) r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hgr, hgid⟩ := exists_smooth_lagClamp hlag₀
  let K : (ℝ × (Fin 2 → ℝ)) × ℝ → E →L[ℝ] E := fun z =>
    -act.toContinuousBilinearMap (connectionAlongRay B s y (g z.1.1) z.1.2 z.2)
  let J : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ E E E
  let C : (ℝ × (Fin 2 → ℝ)) × ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun z =>
    J (K z)
  have hKdiff : ContDiffOn ℝ (⊤ : ℕ∞) K (univ ×ˢ Icc 0 1) :=
    (act.toContinuousBilinearMap.contDiff.comp_contDiffOn
      (contDiffOn_connectionAlongRay_param hB y hg hgr)).neg
  have hJ : ContDiff ℝ (⊤ : ℕ∞) (⇑J) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞))
      (E := E →L[ℝ] E) (F := (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) J
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) C (univ ×ˢ Icc 0 1) :=
    hJ.comp_contDiffOn hKdiff
  obtain ⟨Φ, hΦ, hΦode, hΦder⟩ :=
    exists_contDiff_unitLinearSolution C hC (ContinuousLinearMap.id ℝ E)
  refine ⟨{x | g x = x}, hgid, Φ, hΦ, ?_, ?_⟩
  · intro lag hlag δ Q hQ0 hQ r
    obtain ⟨hΦ0, hΦd⟩ := hΦode (lag, δ)
    have hgl : g lag = lag := hlag
    have hK (τ : ℝ) : C ((lag, δ), τ) = ContinuousLinearMap.compL ℝ E E E
        (-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ τ)) := by
      change ContinuousLinearMap.compL ℝ E E E
          (-act.toContinuousBilinearMap (connectionAlongRay B s y (g lag) δ τ)) = _
      rw [hgl]
    have hCcont : ContinuousOn (fun τ => C ((lag, δ), τ)) (Icc 0 1) :=
      hC.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hτ => ⟨mem_univ _, hτ⟩)
    have hQ' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt Q (C ((lag, δ), τ) (Q τ)) (Icc 0 1) τ := by
      rw [hK τ]
      exact hQ τ hτ
    have hΦ' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (TemporalGauge.extendCurve zero_le_one (Φ (lag, δ)))
          (C ((lag, δ), τ) (TemporalGauge.extendCurve zero_le_one (Φ (lag, δ)) τ))
          (Icc 0 1) τ := by
      rw [TemporalGauge.extendCurve_of_mem zero_le_one _ hτ]
      exact hΦd τ hτ
    have hinit : Q 0 = TemporalGauge.extendCurve zero_le_one (Φ (lag, δ)) 0 := by
      rw [hQ0, TemporalGauge.extendCurve_of_mem zero_le_one _ ⟨le_rfl, zero_le_one⟩]
      exact hΦ0.symm
    have hEq := TemporalGauge.linearODE_Icc_unique (fun τ => C ((lag, δ), τ)) hCcont Q
      (TemporalGauge.extendCurve zero_le_one (Φ (lag, δ))) hQ' hΦ' hinit
    exact (hEq r.2).trans (TemporalGauge.extendCurve_of_mem zero_le_one _ r.2)
  · intro δ v r hr
    let p : ℝ × (Fin 2 → ℝ) := (lag₀, δ)
    let f (q : ℝ × (Fin 2 → ℝ)) := connectionAlongRay B s y q.1 q.2 r
    let fClamped (q : ℝ × (Fin 2 → ℝ)) := connectionAlongRay B s y (g q.1) q.2 r
    have hgidAt : g lag₀ = lag₀ := mem_of_mem_nhds hgid
    have hclamp : fClamped =ᶠ[𝓝 p] f := by
      have hnear : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 p, g q.1 = q.1 :=
        (continuous_fst.continuousAt (x := p)).preimage_mem_nhds hgid
      filter_upwards [hnear] with q hq
      simp only [fClamped, f, hq]
    have hClamped : ContDiff ℝ (⊤ : ℕ∞) fClamped :=
      (contDiffOn_connectionAlongRay_param hB y hg hgr).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hr⟩)
    have hF := ((hClamped.differentiable (by simp) p).congr_of_eventuallyEq hclamp.symm).hasFDerivAt
    have hC' : HasFDerivAt (fun q => C (q, r))
        (J.comp (-(act.toContinuousBilinearMap.comp (fderiv ℝ f p)))) p := by
      have hc := J.hasFDerivAt.comp p (act.toContinuousBilinearMap.hasFDerivAt.comp p hF).neg
      apply hc.congr_of_eventuallyEq
      filter_upwards [hclamp] with q hq
      exact congrArg (fun B₁ => J (-act.toContinuousBilinearMap B₁)) hq
    have h := hΦder p v r hr
    rw [hC'.fderiv] at h
    apply h.congr_deriv
    simp only [p, f, C, K, J, hgidAt, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.neg_comp, sub_eq_add_neg]

/-- Near every interior positive lag, the unit-parameter ray transport is given by
one smooth curve-valued map of lag and straight displacement, uniformly on the
closed ray parameter interval. Every actual transport equals it, by uniqueness. -/
theorem exists_contDiff_rayTransport_near
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag₀ : ℝ} (hlag₀ : lag₀ ∈ Ioo 0 (T - s)) :
    ∃ U ∈ 𝓝 lag₀, ∃ Φ : ℝ × (Fin 2 → ℝ) → C(Icc (0 : ℝ) 1, E →L[ℝ] E),
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      ∀ lag ∈ U, ∀ (δ : Fin 2 → ℝ) (Q : ℝ → E →L[ℝ] E), Q 0 = ContinuousLinearMap.id ℝ E →
        (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q
          ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q r))
          (Icc 0 1) r) →
        ∀ r : Icc (0 : ℝ) 1, Q r = Φ (lag, δ) r := by
  obtain ⟨U, hU, Φ, hΦ, hloc, _⟩ := exists_contDiff_rayTransport_core act hB y hlag₀
  exact ⟨U, hU, Φ, hΦ, hloc⟩

/-- The variation in lag and displacement of the actual transport solves the
differentiated linear equation on the closed ray parameter interval. -/
theorem hasDerivWithinAt_fderiv_transportAlongRay
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) (v : ℝ × (Fin 2 → ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    HasDerivWithinAt (fun t => fderiv ℝ (fun q => P q t) p v)
      ((-act.toContinuousBilinearMap (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
            connectionAlongRay B s y q.1 q.2 r) p v)).comp (P p r) -
        (act.toContinuousBilinearMap (connectionAlongRay B s y p.1 p.2 r)).comp
          (fderiv ℝ (fun q => P q r) p v)) (Icc 0 1) r := by
  intro P
  obtain ⟨U, hU, Φ, hΦ, hloc, hVar⟩ := exists_contDiff_rayTransport_core act hB y hp
  have hlag : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 p, q.1 ∈ U ∩ Ioo 0 (T - s) :=
    (continuous_fst.continuousAt (x := p)).preimage_mem_nhds
      (inter_mem hU (isOpen_Ioo.mem_nhds hp))
  have hActual (q : ℝ × (Fin 2 → ℝ)) (hq : q.1 ∈ U ∩ Ioo 0 (T - s))
      (t : Icc (0 : ℝ) 1) : P q t = Φ q t := by
    have hP := transportAlongRay_spec act hSkew hB.continuousOn y q.2 ⟨hq.2.1.le, hq.2.2.le⟩
    exact hloc q.1 hq.1 q.2 (P q) hP.1 hP.2.1 t
  have hD (t : Icc (0 : ℝ) 1) :
      fderiv ℝ (fun q => P q t) p v = fderiv ℝ Φ p v t := by
    have heq : (fun q => P q t) =ᶠ[𝓝 p] fun q => Φ q t :=
      hlag.mono fun q hq => hActual q hq t
    have hΦp := (hΦ.differentiable (by simp) p).hasFDerivAt
    have hev := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp p hΦp
    rw [heq.fderiv_eq]
    exact congrArg (fun D : (ℝ × (Fin 2 → ℝ)) →L[ℝ] E →L[ℝ] E => D v) hev.fderiv
  have hd := hVar p.2 v r hr
  rw [Prod.mk.eta, ← hActual p hlag.self_of_nhds ⟨r, hr⟩, ← hD ⟨r, hr⟩] at hd
  apply hd.congr_of_mem _ hr
  intro t ht
  rw [TemporalGauge.extendCurve_of_mem zero_le_one _ ht]
  exact hD ⟨t, ht⟩

/-- The initial transport is the identity throughout a neighborhood of any
interior positive lag. Its parameter variation is therefore zero. -/
theorem fderiv_transportAlongRay_zero
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) :
    fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) => transportAlongRay act hSkew hB y q.1 q.2 0) p = 0 := by
  have hLag : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 p, q.1 ∈ Icc 0 (T - s) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds hp.1 hp.2)
  have heq : (fun q : ℝ × (Fin 2 → ℝ) => transportAlongRay act hSkew hB y q.1 q.2 0)
      =ᶠ[𝓝 p] fun _ => ContinuousLinearMap.id ℝ E :=
    hLag.mono fun q hq => (transportAlongRay_spec act hSkew hB y q.2 hq).1
  rw [heq.fderiv_eq]
  exact (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) p).fderiv

omit [FiniteDimensional ℝ 𝔤] in
/-- The derivative in lag and displacement of the actual ray coefficient
is continuous through the endpoints of the ray parameter. -/
theorem continuousOn_fderiv_connectionAlongRay [FiniteDimensional ℝ 𝔤]
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) :
    ContinuousOn (fun r => fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      connectionAlongRay B s y q.1 q.2 r) p) (Icc 0 1) := by
  obtain ⟨g, hg, hgr, hgid⟩ := exists_smooth_lagClamp hp
  let C (z : (ℝ × (Fin 2 → ℝ)) × ℝ) := connectionAlongRay B s y (g z.1.1) z.1.2 z.2
  let I : Set ((ℝ × (Fin 2 → ℝ)) × ℝ) := univ ×ˢ Icc 0 1
  have hC : ContDiffOn ℝ 1 C I :=
    (contDiffOn_connectionAlongRay_param hB y hg hgr).of_le (by simp)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hDC := (hC.fderivWithin hI (m := 0) (by simp)).continuousOn
  let L := ContinuousLinearMap.inl ℝ (ℝ × (Fin 2 → ℝ)) ℝ
  have hComp : ContinuousOn (fun r => (fderivWithin ℝ C I (p, r)).comp L) (Icc 0 1) :=
    (hDC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨mem_univ p, hr⟩)).clm_comp continuousOn_const
  apply hComp.congr
  intro r hr
  change fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
    connectionAlongRay B s y q.1 q.2 r) p = (fderivWithin ℝ C I (p, r)).comp L
  have heq : (fun q : ℝ × (Fin 2 → ℝ) => C (q, r)) =ᶠ[𝓝 p]
      (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hgid] with q hq
    exact congrArg (fun l => connectionAlongRay B s y l q.2 r) hq
  rw [← heq.fderiv_eq]
  exact (RayDerivative.hasFDerivAt_slab_slice C hC p hr).fderiv

/-- Any family of ray transports is smooth in positive lag below the gap and in
the displacement, at every ray parameter including both endpoints. -/
theorem contDiffOn_rayTransport_family
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (Q : ℝ → (Fin 2 → ℝ) → ℝ → E →L[ℝ] E)
    (hQ0 : ∀ lag ∈ Ioo 0 (T - s), ∀ δ, Q lag δ 0 = ContinuousLinearMap.id ℝ E)
    (hQ : ∀ lag ∈ Ioo 0 (T - s), ∀ δ, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Q lag δ)
      ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q lag δ r))
      (Icc 0 1) r)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 p.2 r)
      (Ioo 0 (T - s) ×ˢ univ) := by
  intro p hp
  obtain ⟨U, hU, Φ, hΦ, hloc⟩ := exists_contDiff_rayTransport_near act hB y hp.1
  have hev : ContDiff ℝ (⊤ : ℕ∞) (fun q => Φ q ⟨r, hr⟩) := by
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
      (ContinuousMap.evalCLM ℝ (⟨r, hr⟩ : Icc (0 : ℝ) 1) :
        C(Icc (0 : ℝ) 1, E →L[ℝ] E) →L[ℝ] E →L[ℝ] E).contDiff.comp hΦ
  apply ContDiffAt.contDiffWithinAt
  apply hev.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (inter_mem hU (isOpen_Ioo.mem_nhds hp.1))] with q hq
  show Q q.1 q.2 r = Φ q ⟨r, hr⟩
  exact hloc q.1 hq.1 q.2 (Q q.1 q.2) (hQ0 _ hq.2 _) (hQ _ hq.2 _) ⟨r, hr⟩

/-- Joint continuity in lag, displacement and the closed ray parameter. -/
theorem continuousOn_rayTransport_family
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (Q : ℝ → (Fin 2 → ℝ) → ℝ → E →L[ℝ] E)
    (hQ0 : ∀ lag ∈ Ioo 0 (T - s), ∀ δ, Q lag δ 0 = ContinuousLinearMap.id ℝ E)
    (hQ : ∀ lag ∈ Ioo 0 (T - s), ∀ δ, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Q lag δ)
      ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q lag δ r))
      (Icc 0 1) r) :
    ContinuousOn (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => Q z.1.1 z.1.2 z.2)
      ((Ioo 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) := by
  intro z hz
  obtain ⟨U, hU, Φ, hΦ, hloc⟩ := exists_contDiff_rayTransport_near act hB y hz.1.1
  have hcont : Continuous (fun w : (ℝ × (Fin 2 → ℝ)) × ℝ =>
      TemporalGauge.extendCurve zero_le_one (Φ w.1) w.2) :=
    (hΦ.continuous.comp continuous_fst).eval (continuous_projIcc.comp continuous_snd)
  have hnear : ∀ᶠ w in 𝓝[(Ioo 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1] z,
      Q w.1.1 w.1.2 w.2 = TemporalGauge.extendCurve zero_le_one (Φ w.1) w.2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds hU)] with w hw hwU
    rw [TemporalGauge.extendCurve_of_mem zero_le_one _ hw.2]
    exact hloc w.1.1 hwU w.1.2 (Q w.1.1 w.1.2) (hQ0 _ hw.1.1 _) (hQ _ hw.1.1 _) ⟨w.2, hw.2⟩
  exact hcont.continuousWithinAt.congr_of_eventuallyEq hnear (hnear.self_of_nhdsWithin hz)

/-- The endpoint of the specified transport is smooth in the lag and the
straight displacement at an interior positive lag. -/
theorem contDiffOn_transportAlongRay
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1)
      (Ioo 0 (T - s) ×ˢ univ) :=
  contDiffOn_rayTransport_family act hB y _
    (fun lag hl δ => (transportAlongRay_spec act hSkew hB.continuousOn y δ
      (lag := lag) ⟨hl.1.le, hl.2.le⟩).1)
    (fun lag hl δ => (transportAlongRay_spec act hSkew hB.continuousOn y δ
      (lag := lag) ⟨hl.1.le, hl.2.le⟩).2.1)
    ⟨zero_le_one, le_rfl⟩

/-- The endpoint transport map obeys the actual differential equation along
the based segment, including the left and right faces of its unit parameter. -/
theorem hasDerivWithinAt_transportAlongRay_endpoint
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun σ => transportAlongRay act hSkew hB y (σ * lag) (σ • δ) 1)
      ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp
        (transportAlongRay act hSkew hB y lag δ r)) (Icc 0 1) r := by
  refine ((transportAlongRay_spec act hSkew hB y δ hlag).2.1 r hr).congr_of_mem ?_ hr
  intro σ hσ
  simpa only [mul_one] using
    (transportAlongRay_rescale act hSkew hB y δ hlag hσ ⟨zero_le_one, le_rfl⟩)

end YangMillsGlobal


namespace YangMillsGlobal.RayDerivative

open TemporalGauge
open Set Function Filter
open scoped Topology

universe u

variable {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : ℝ}

omit [CompleteSpace E] in
/-- Within a convex parameter set, pointwise within derivatives varying continuously in
the uniform norm give the within derivative of the curve-valued map. -/
private theorem hasFDerivWithinAt_curve_of_pointwise (f : P → C(Icc a b, E))
    (D : P → C(Icc a b, P →L[ℝ] E)) {S : Set P} (hS : Convex ℝ S) {p : P} (hp : p ∈ S)
    (hD : ContinuousWithinAt D S p)
    (hder : ∀ q ∈ S, ∀ t, HasFDerivWithinAt (fun r => f r t) (D q t) S q) :
    HasFDerivWithinAt f (curryDerivativeCLM (D p)) S p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hD (Metric.ball_mem_nhds (D p) hc))
  filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds p hδ)] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro t
  have hbound (r : P) (hr : r ∈ S ∩ Metric.ball p δ) : ‖D r t - D p t‖ ≤ c := by
    rw [← dist_eq_norm (D r t) (D p t)]
    exact (ContinuousMap.dist_apply_le_dist (f := D r) (g := D p) t).trans
      (Metric.mem_ball.mp (hball ⟨hr.2, hr.1⟩)).le
  have hmean := (hS.inter (convex_ball p δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun r (hr : r ∈ S ∩ Metric.ball p δ) => (hder r hr.1 t).mono inter_subset_left)
    hbound ⟨hp, Metric.mem_ball_self hδ⟩ hq
  simpa only [ContinuousMap.sub_apply, curryDerivativeCLM_apply] using hmean

omit [NormedSpace ℝ P] in
/-- Pulling a field back through a continuous retraction onto `S`; only continuity of
`ρ` is used, never differentiability. -/
private theorem continuousOn_comp_retract {S : Set P} (ρ : P → P) (hρ : Continuous ρ)
    (hρS : ∀ q, ρ q ∈ S) {F : Type*} [TopologicalSpace F] {f : P × ℝ → F}
    (hf : ContinuousOn f (S ×ˢ Icc a b)) :
    ContinuousOn (fun z : P × ℝ => f (ρ z.1, z.2)) (univ ×ˢ Icc a b) :=
  hf.comp ((hρ.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨hρS z.1, hz.2⟩)

/-- Partial parameter derivative, within `S`, of a field `C¹` within `S ×ˢ [a,b]`. -/
private theorem hasFDerivWithinAt_slab_slice_within {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set P} (f : P × ℝ → F) (hf : ContDiffOn ℝ 1 f (S ×ˢ Icc a b))
    {q : P} (hq : q ∈ S) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivWithinAt (fun r : P => f (r, t))
      ((fderivWithin ℝ f (S ×ˢ Icc a b) (q, t)).comp (ContinuousLinearMap.inl ℝ P ℝ)) S q := by
  have hd : HasFDerivWithinAt f (fderivWithin ℝ f (S ×ˢ Icc a b) (q, t)) (S ×ˢ Icc a b) (q, t) :=
    (hf.differentiableOn (by simp) (q, t) ⟨hq, ht⟩).hasFDerivWithinAt
  have hsec : HasFDerivAt (fun r : P => (r, t)) (ContinuousLinearMap.inl ℝ P ℝ) q := by
    simpa only [ContinuousLinearMap.inl, id_eq] using
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const t q)
  simpa only [Function.comp_def] using
    hd.comp q hsec.hasFDerivWithinAt (fun r hr => (⟨hr, ht⟩ : (r, t) ∈ S ×ˢ Icc a b))

omit [CompleteSpace E] in
private theorem exists_hasFDerivWithinAt_curryTimeCurve_retract (hab : a < b) {S : Set P}
    (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) (ρ : P → P) (hρ : Continuous ρ)
    (hρS : ∀ q, ρ q ∈ S) (hρid : ∀ q ∈ S, ρ q = q)
    (f : P × ℝ → E) (hf : ContDiffOn ℝ 1 f (S ×ˢ Icc a b)) {p : P} (hp : p ∈ S) :
    ∃ D : C(Icc a b, P →L[ℝ] E),
      HasFDerivWithinAt
        (curryTimeCurve (fun z : P × ℝ => f (ρ z.1, z.2))
          (continuousOn_comp_retract ρ hρ hρS hf.continuousOn))
        (curryDerivativeCLM D) S p ∧
      ∀ t : Icc a b, D t = fderivWithin ℝ (fun q : P => f (q, t.1)) S p := by
  have hslab : UniqueDiffOn ℝ (S ×ˢ Icc a b) := hSu.prod (uniqueDiffOn_Icc hab)
  let G : P × ℝ → P →L[ℝ] E := fun z =>
    (fderivWithin ℝ f (S ×ˢ Icc a b) z).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hG : ContinuousOn G (S ×ˢ Icc a b) :=
    ((hf.fderivWithin hslab (m := 0) (by simp)).clm_comp contDiffOn_const).continuousOn
  have hGρ := continuousOn_comp_retract ρ hρ hρS hG
  let cG := curryTimeCurve (fun z : P × ℝ => G (ρ z.1, z.2)) hGρ
  have hslice (q : P) (hq : q ∈ S) (t : Icc a b) :
      HasFDerivWithinAt (fun r => curryTimeCurve (fun z : P × ℝ => f (ρ z.1, z.2))
          (continuousOn_comp_retract ρ hρ hρS hf.continuousOn) r t) (cG q t) S q := by
    have hcq : cG q t = G (q, t.1) := by simp only [cG, curryTimeCurve_apply, hρid q hq]
    rw [hcq]
    exact (hasFDerivWithinAt_slab_slice_within f hf hq t.2).congr
      (fun r hr => by simp only [curryTimeCurve_apply, hρid r hr])
      (by simp only [curryTimeCurve_apply, hρid q hq])
  refine ⟨cG p, hasFDerivWithinAt_curve_of_pointwise _ cG hS hp
    (continuous_curryTimeCurve _ hGρ).continuousWithinAt (fun q hq t => hslice q hq t),
    fun t => ?_⟩
  have hcp : cG p t = G (p, t.1) := by simp only [cG, curryTimeCurve_apply, hρid p hp]
  rw [hcp]
  exact ((hasFDerivWithinAt_slab_slice_within f hf hp t.2).fderivWithin (hSu p hp)).symm

private theorem exists_hasFDerivWithinAt_parameterLinearSolution_retract (hab : a < b)
    {S : Set P} (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) (ρ : P → P) (hρ : Continuous ρ)
    (hρS : ∀ q, ρ q ∈ S) (hρid : ∀ q ∈ S, ρ q = q)
    (A : P × ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ 1 A (S ×ˢ Icc a b)) (x₀ : E)
    {p : P} (hp : p ∈ S) :
    ∃ Φ' : P →L[ℝ] C(Icc a b, E),
      HasFDerivWithinAt (parameterLinearSolution hab.le (fun z : P × ℝ => A (ρ z.1, z.2))
          (continuousOn_comp_retract ρ hρ hρS hA.continuousOn) (fun _ => x₀)) Φ' S p ∧
      ∀ (v : P) (t : ℝ) (ht : t ∈ Icc a b), HasDerivWithinAt (extendCurve hab.le (Φ' v))
        (fderivWithin ℝ (fun q : P => A (q, t)) S p v
            (parameterLinearSolution hab.le (fun z : P × ℝ => A (ρ z.1, z.2))
              (continuousOn_comp_retract ρ hρ hρS hA.continuousOn) (fun _ => x₀) p ⟨t, ht⟩) +
          A (p, t) (Φ' v ⟨t, ht⟩)) (Icc a b) t := by
  have hcρ := continuousOn_comp_retract ρ hρ hρS hA.continuousOn
  let Aρ : P × ℝ → E →L[ℝ] E := fun z => A (ρ z.1, z.2)
  let c := curryTimeCurve Aρ hcρ
  let Φ := parameterLinearSolution hab.le Aρ hcρ (fun _ => x₀)
  obtain ⟨D, hD, hDt⟩ :=
    exists_hasFDerivWithinAt_curryTimeCurve_retract hab hS hSu ρ hρ hρS hρid A hA hp
  have hRes : DifferentiableAt ℝ (fun B : C(Icc a b, E →L[ℝ] E) =>
      volterraResolvent hab.le B (ContinuousMap.const (Icc a b) x₀)) (c p) :=
    ((contDiff_volterraResolvent hab.le (m := 1)).differentiable (by simp) (c p)).clm_apply
      (differentiableAt_const _)
  let Φ' : P →L[ℝ] C(Icc a b, E) :=
    (fderiv ℝ (fun B : C(Icc a b, E →L[ℝ] E) =>
      volterraResolvent hab.le B (ContinuousMap.const (Icc a b) x₀)) (c p)).comp
      (curryDerivativeCLM D)
  have hΦ : HasFDerivWithinAt Φ Φ' S p := by
    change HasFDerivWithinAt
      ((fun B : C(Icc a b, E →L[ℝ] E) =>
        volterraResolvent hab.le B (ContinuousMap.const (Icc a b) x₀)) ∘ c) Φ' S p
    exact hRes.hasFDerivAt.comp_hasFDerivWithinAt p hD
  have hV : HasFDerivWithinAt (fun q => volterraCLM hab.le (c q))
      ((volterraCLM hab.le).comp (curryDerivativeCLM D)) S p :=
    (volterraCLM (E := E) hab.le).hasFDerivAt.comp_hasFDerivWithinAt p hD
  have hR := (hasFDerivWithinAt_const (ContinuousMap.const (Icc a b) x₀) p S).add
    (hV.clm_apply hΦ)
  have hR' := hR.congr (f₁ := Φ)
    (fun q _ => solveVolterra_eq hab.le (c q) (ContinuousMap.const (Icc a b) x₀))
    (solveVolterra_eq hab.le (c p) (ContinuousMap.const (Icc a b) x₀))
  have heq (v : P) : Φ' v = volterraCLM hab.le (curryDerivativeCLM D v) (Φ p) +
      volterraCLM hab.le (c p) (Φ' v) := by
    have h := congrArg (fun L : P →L[ℝ] C(Icc a b, E) => L v) ((hSu p hp).eq hR' hΦ)
    simp only [add_apply, zero_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
    exact h.symm.trans (add_comm _ _)
  refine ⟨Φ', hΦ, fun v t ht => ?_⟩
  have hd := (hasDerivWithinAt_volterraCLM hab.le (curryDerivativeCLM D v) (Φ p) t ht).add
    (hasDerivWithinAt_volterraCLM hab.le (c p) (Φ' v) t ht)
  have hcoef : curryDerivativeCLM D v ⟨t, ht⟩ =
      fderivWithin ℝ (fun q : P => A (q, t)) S p v := by
    simp only [curryDerivativeCLM_apply, hDt]
  have hcp : c p ⟨t, ht⟩ = A (p, t) := by simp only [c, Aρ, curryTimeCurve_apply, hρid p hp]
  rw [hcoef, hcp] at hd
  apply hd.congr_of_mem _ ht
  intro s hs
  simp only [Pi.add_apply]
  rw [extendCurve_of_mem hab.le _ hs, extendCurve_of_mem hab.le _ hs,
    extendCurve_of_mem hab.le _ hs]
  simpa only [ContinuousMap.add_apply] using
    congrArg (fun w : C(Icc a b, E) => w ⟨s, hs⟩) (heq v)


end YangMillsGlobal.RayDerivative


namespace YangMillsGlobal

open Filter Set
open scoped ContDiff Topology

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- The actual ray coefficient, with no clamp, is smooth on the closed lag slab. -/
private theorem contDiffOn_connectionAlongRay_lagWall
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => connectionAlongRay B s y z.1.1 z.1.2 z.2)
      ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) := by
  let ray : (ℝ × (Fin 2 → ℝ)) × ℝ → ℝ × (Fin 2 → ℝ) :=
    fun z => (s + z.2 * z.1.1, y + z.2 • z.1.2)
  have hray : ContDiff ℝ (⊤ : ℕ∞) ray :=
    (contDiff_const.add (contDiff_snd.mul (contDiff_fst.comp contDiff_fst))).prodMk
      (contDiff_const.add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  have hMaps : MapsTo ray ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) (Icc s T ×ˢ univ) := by
    intro z hz
    have h0 : 0 ≤ z.1.1 := hz.1.1.1
    have h1 : z.1.1 ≤ T - s := hz.1.1.2
    have hle := mul_le_mul_of_nonneg_right hz.2.2 h0
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_add_of_nonneg_right (mul_nonneg hz.2.1 h0)
    · change s + z.2 * z.1.1 ≤ T
      linarith
  have hAlong : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => B (ray z).1 (torusProj (ray z).2))
      ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) :=
    hB.comp hray.contDiffOn hMaps
  have hCoord (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × (Fin 2 → ℝ)) × ℝ => z.1.2 j • B (ray z).1 (torusProj (ray z).2) j)
      ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) :=
    (((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).contDiffOn).smul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hAlong)
  apply ((hCoord 0).add (hCoord 1)).congr
  intro z _
  simp only [connectionAlongRay, Fin.sum_univ_two, ray]

/-- Unit-interval linear evolution, differentiated within the closed lag slab. -/
private theorem exists_hasFDerivWithinAt_unitLinearSolution {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : ℝ} (hc : 0 < c)
    (C : (ℝ × (Fin 2 → ℝ)) × ℝ → F →L[ℝ] F)
    (hC : ContDiffOn ℝ 1 C ((Icc 0 c ×ˢ univ) ×ˢ Icc 0 1)) (x₀ : F) :
    ∃ Φ : ℝ × (Fin 2 → ℝ) → C(Icc (0 : ℝ) 1, F),
      (∀ p ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ)), Φ p ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
        ∀ r (hr : r ∈ Icc (0 : ℝ) 1), HasDerivWithinAt
          (TemporalGauge.extendCurve zero_le_one (Φ p)) (C (p, r) (Φ p ⟨r, hr⟩))
          (Icc 0 1) r) ∧
      ∀ p ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ)),
        ∃ Φ' : (ℝ × (Fin 2 → ℝ)) →L[ℝ] C(Icc (0 : ℝ) 1, F),
          HasFDerivWithinAt Φ Φ' (Icc 0 c ×ˢ univ) p ∧
          ∀ v r (hr : r ∈ Icc (0 : ℝ) 1), HasDerivWithinAt
            (TemporalGauge.extendCurve zero_le_one (Φ' v))
            (fderivWithin ℝ (fun q => C (q, r)) (Icc 0 c ×ˢ univ) p v (Φ p ⟨r, hr⟩) +
              C (p, r) (Φ' v ⟨r, hr⟩)) (Icc 0 1) r := by
  let L : ULift.{u} (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] ℝ × (Fin 2 → ℝ) := ContinuousLinearEquiv.ulift
  let S : Set (ULift.{u} (ℝ × (Fin 2 → ℝ))) := L ⁻¹' (Icc 0 c ×ˢ univ)
  have hS₀u : UniqueDiffOn ℝ (Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc hc).prod uniqueDiffOn_univ
  have hS : Convex ℝ S :=
    ((convex_Icc 0 c).prod convex_univ).linear_preimage L.toLinearEquiv.toLinearMap
  have hSu : UniqueDiffOn ℝ S := L.uniqueDiffOn_preimage_iff.mpr hS₀u
  let ρ₀ : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun q => ((projIcc 0 c hc.le q.1 : ℝ), q.2)
  have hρ₀ : Continuous ρ₀ :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hρ₀id (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ))) :
      ρ₀ q = q := by
    simp only [ρ₀, projIcc_of_mem hc.le hq.1, Prod.mk.eta]
  let ρ : ULift.{u} (ℝ × (Fin 2 → ℝ)) → ULift.{u} (ℝ × (Fin 2 → ℝ)) :=
    fun w => L.symm (ρ₀ (L w))
  have hρ : Continuous ρ := L.symm.continuous.comp (hρ₀.comp L.continuous)
  have hρS (w : ULift.{u} (ℝ × (Fin 2 → ℝ))) : ρ w ∈ S := by
    change L (L.symm (ρ₀ (L w))) ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ))
    rw [L.apply_symm_apply]
    exact ⟨(projIcc 0 c hc.le (L w).1).2, mem_univ _⟩
  have hρid (w : ULift.{u} (ℝ × (Fin 2 → ℝ))) (hw : w ∈ S) : ρ w = w := by
    change L.symm (ρ₀ (L w)) = w
    rw [hρ₀id _ hw, L.symm_apply_apply]
  have hmemS (p : ℝ × (Fin 2 → ℝ)) (hp : p ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ))) :
      L.symm p ∈ S := by
    change L (L.symm p) ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ))
    rw [L.apply_symm_apply]
    exact hp
  let Cup : ULift.{u} (ℝ × (Fin 2 → ℝ)) × ℝ → F →L[ℝ] F := fun z => C (L z.1, z.2)
  have hCup : ContDiffOn ℝ 1 Cup (S ×ˢ Icc 0 1) :=
    hC.comp ((L.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨hz.1, hz.2⟩)
  let Cρ : ULift.{u} (ℝ × (Fin 2 → ℝ)) × ℝ → F →L[ℝ] F := fun z => Cup (ρ z.1, z.2)
  have hcρ := RayDerivative.continuousOn_comp_retract ρ hρ hρS hCup.continuousOn
  let Ψ := TemporalGauge.parameterLinearSolution zero_le_one Cρ hcρ (fun _ => x₀)
  refine ⟨fun p => Ψ (L.symm p), fun p hp => ⟨?_, fun r hr => ?_⟩, fun p hp => ?_⟩
  · exact TemporalGauge.parameterLinearSolution_initial zero_le_one Cρ hcρ _ _
  · have h := TemporalGauge.hasDerivWithinAt_parameterLinearSolution zero_le_one Cρ hcρ
      (fun _ => x₀) (L.symm p) r hr
    have hcoef : Cρ (L.symm p, r) = C (p, r) := by
      change C (L (ρ (L.symm p)), r) = C (p, r)
      rw [hρid _ (hmemS p hp), L.apply_symm_apply]
    rw [hcoef] at h
    exact h
  · obtain ⟨Ψ', hΨ', hΨder⟩ :=
      RayDerivative.exists_hasFDerivWithinAt_parameterLinearSolution_retract
        zero_lt_one hS hSu ρ hρ hρS hρid Cup hCup x₀ (hmemS p hp)
    refine ⟨Ψ'.comp (L.symm : (ℝ × (Fin 2 → ℝ)) →L[ℝ] ULift.{u} (ℝ × (Fin 2 → ℝ))),
      hΨ'.comp p L.symm.hasFDerivAt.hasFDerivWithinAt (fun q hq => hmemS q hq),
      fun v r hr => ?_⟩
    have hp' : L (L.symm p) ∈ Icc 0 c ×ˢ (univ : Set (Fin 2 → ℝ)) := by
      rw [L.apply_symm_apply]; exact hp
    have h1 : HasFDerivWithinAt (fun q => Cup (q, r)) _ S (L.symm p) :=
      (RayDerivative.hasFDerivWithinAt_slab_slice_within C hC hp' hr).comp (L.symm p)
        L.hasFDerivAt.hasFDerivWithinAt (fun w hw => hw)
    have h0 := RayDerivative.hasFDerivWithinAt_slab_slice_within C hC hp hr
    have hDerC : fderivWithin ℝ (fun q => Cup (q, r)) S (L.symm p) (L.symm v) =
        fderivWithin ℝ (fun q => C (q, r)) (Icc 0 c ×ˢ univ) p v := by
      rw [h1.fderivWithin (hSu _ (hmemS p hp)), h0.fderivWithin (hS₀u p hp)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        L.apply_symm_apply]
    have hcoef : Cup (L.symm p, r) = C (p, r) := by
      change C (L (L.symm p), r) = C (p, r)
      rw [L.apply_symm_apply]
    have h := hΨder (L.symm v) r hr
    rw [hDerC, hcoef] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h

/-- Closed-lag-slab core: one curve-valued map agrees with every actual transport on
the closed slab and is within-differentiable there, walls included. -/
private theorem exists_rayTransport_lagWall_core
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T) :
    ∃ Φ : ℝ × (Fin 2 → ℝ) → C(Icc (0 : ℝ) 1, E →L[ℝ] E),
      (∀ q ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)), ∀ Q : ℝ → E →L[ℝ] E,
        Q 0 = ContinuousLinearMap.id ℝ E →
        (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q
          ((-act.toContinuousBilinearMap (connectionAlongRay B s y q.1 q.2 r)).comp (Q r))
          (Icc 0 1) r) →
        ∀ r : Icc (0 : ℝ) 1, Q r = Φ q r) ∧
      ∀ p ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)),
        ∃ Φ' : (ℝ × (Fin 2 → ℝ)) →L[ℝ] C(Icc (0 : ℝ) 1, E →L[ℝ] E),
          HasFDerivWithinAt Φ Φ' (Icc 0 (T - s) ×ˢ univ) p ∧
          ∀ v r (hr : r ∈ Icc (0 : ℝ) 1),
            HasDerivWithinAt (TemporalGauge.extendCurve zero_le_one (Φ' v))
              ((-act.toContinuousBilinearMap (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
                  connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v)).comp
                  (Φ p ⟨r, hr⟩) -
                (act.toContinuousBilinearMap (connectionAlongRay B s y p.1 p.2 r)).comp
                  (Φ' v ⟨r, hr⟩)) (Icc 0 1) r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : 0 < T - s := sub_pos.mpr hsT
  have hS₀u : UniqueDiffOn ℝ (Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc hc).prod uniqueDiffOn_univ
  let A0 : (ℝ × (Fin 2 → ℝ)) × ℝ → 𝔤 := fun z => connectionAlongRay B s y z.1.1 z.1.2 z.2
  have hA0 : ContDiffOn ℝ (⊤ : ℕ∞) A0 ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) :=
    contDiffOn_connectionAlongRay_lagWall hB y
  let K : (ℝ × (Fin 2 → ℝ)) × ℝ → E →L[ℝ] E := fun z => -act.toContinuousBilinearMap (A0 z)
  let J : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ E E E
  let C : (ℝ × (Fin 2 → ℝ)) × ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun z => J (K z)
  have hKdiff : ContDiffOn ℝ (⊤ : ℕ∞) K ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) :=
    (act.toContinuousBilinearMap.contDiff.comp_contDiffOn hA0).neg
  have hJ : ContDiff ℝ (⊤ : ℕ∞) (⇑J) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞))
      (E := E →L[ℝ] E) (F := (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) J
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) C ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) :=
    hJ.comp_contDiffOn hKdiff
  obtain ⟨Φ, hΦode, hΦder⟩ := exists_hasFDerivWithinAt_unitLinearSolution hc C
    (hC.of_le (by simp)) (ContinuousLinearMap.id ℝ E)
  refine ⟨Φ, ?_, fun p hp => ?_⟩
  · intro q hq Q hQ0 hQ r
    obtain ⟨hΦ0, hΦd⟩ := hΦode q hq
    have hK (τ : ℝ) : C (q, τ) = ContinuousLinearMap.compL ℝ E E E
        (-act.toContinuousBilinearMap (connectionAlongRay B s y q.1 q.2 τ)) := rfl
    have hCcont : ContinuousOn (fun τ => C (q, τ)) (Icc 0 1) :=
      hC.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hτ => ⟨hq, hτ⟩)
    have hQ' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt Q (C (q, τ) (Q τ)) (Icc 0 1) τ := by
      rw [hK τ]
      exact hQ τ hτ
    have hΦ' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (TemporalGauge.extendCurve zero_le_one (Φ q))
          (C (q, τ) (TemporalGauge.extendCurve zero_le_one (Φ q) τ)) (Icc 0 1) τ := by
      rw [TemporalGauge.extendCurve_of_mem zero_le_one _ hτ]
      exact hΦd τ hτ
    have hinit : Q 0 = TemporalGauge.extendCurve zero_le_one (Φ q) 0 := by
      rw [hQ0, TemporalGauge.extendCurve_of_mem zero_le_one _ ⟨le_rfl, zero_le_one⟩]
      exact hΦ0.symm
    have hEq := TemporalGauge.linearODE_Icc_unique (fun τ => C (q, τ)) hCcont Q
      (TemporalGauge.extendCurve zero_le_one (Φ q)) hQ' hΦ' hinit
    exact (hEq r.2).trans (TemporalGauge.extendCurve_of_mem zero_le_one _ r.2)
  · obtain ⟨Φ', hΦ', hder⟩ := hΦder p hp
    refine ⟨Φ', hΦ', fun v r hr => ?_⟩
    let f (q : ℝ × (Fin 2 → ℝ)) := connectionAlongRay B s y q.1 q.2 r
    have hF : HasFDerivWithinAt f
        ((fderivWithin ℝ A0 ((Icc 0 (T - s) ×ˢ univ) ×ˢ Icc 0 1) (p, r)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × (Fin 2 → ℝ)) ℝ)) (Icc 0 (T - s) ×ˢ univ) p :=
      RayDerivative.hasFDerivWithinAt_slab_slice_within A0 (hA0.of_le (by simp)) hp hr
    have hC' : HasFDerivWithinAt (fun q => C (q, r))
        (J.comp (-(act.toContinuousBilinearMap.comp
          (fderivWithin ℝ f (Icc 0 (T - s) ×ˢ univ) p)))) (Icc 0 (T - s) ×ˢ univ) p := by
      rw [hF.fderivWithin (hS₀u p hp)]
      exact J.hasFDerivAt.comp_hasFDerivWithinAt p
        (act.toContinuousBilinearMap.hasFDerivAt.comp_hasFDerivWithinAt p hF).neg
    have h := hder v r hr
    rw [hC'.fderivWithin (hS₀u p hp)] at h
    apply h.congr_deriv
    simp only [f, C, K, J, A0, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.neg_comp, sub_eq_add_neg]

/-- The variation of the actual transport within the closed lag slab, walls
`p.1 = 0` and `p.1 = T - s` included, solves the differentiated linear equation on the
closed ray interval; `r = 1` is the terminal evaluation. -/
theorem hasDerivWithinAt_fderivWithin_transportAlongRay_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    HasDerivWithinAt (fun t => fderivWithin ℝ (fun q => P q t) (Icc 0 (T - s) ×ˢ univ) p v)
      ((-act.toContinuousBilinearMap (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
            connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v)).comp (P p r) -
        (act.toContinuousBilinearMap (connectionAlongRay B s y p.1 p.2 r)).comp
          (fderivWithin ℝ (fun q => P q r) (Icc 0 (T - s) ×ˢ univ) p v)) (Icc 0 1) r := by
  intro P
  obtain ⟨Φ, hloc, hVar⟩ := exists_rayTransport_lagWall_core act hB y hsT
  have hpS : p ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hp, mem_univ _⟩
  have hS₀u : UniqueDiffOn ℝ (Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc (sub_pos.mpr hsT)).prod uniqueDiffOn_univ
  have hActual (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)))
      (t : Icc (0 : ℝ) 1) : P q t = Φ q t := by
    have hP := transportAlongRay_spec act hSkew hB.continuousOn y q.2 hq.1
    exact hloc q hq (P q) hP.1 hP.2.1 t
  obtain ⟨Φ', hΦ', hd⟩ := hVar p hpS
  have hD (t : Icc (0 : ℝ) 1) :
      fderivWithin ℝ (fun q => P q t) (Icc 0 (T - s) ×ˢ univ) p v = Φ' v t := by
    let ev : C(Icc (0 : ℝ) 1, E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousMap.evalCLM ℝ t
    have hEval : HasFDerivWithinAt (fun q => Φ q t) (ev.comp Φ')
        (Icc 0 (T - s) ×ˢ univ) p := by
      apply HasFDerivWithinAt.of_isLittleOTVS
      have he := ev.isBigOTVS_comp.trans_isLittleOTVS hΦ'.isLittleOTVS
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply,
        ContinuousMap.evalCLM_apply, ev] using he
    have hev := hEval.congr (f₁ := fun q => P q t)
      (fun q hq => hActual q hq t) (hActual p hpS t)
    rw [hev.fderivWithin (hS₀u p hpS)]
    rfl
  have hd' := hd v r hr
  rw [← hActual p hpS ⟨r, hr⟩, ← hD ⟨r, hr⟩] at hd'
  apply hd'.congr_of_mem _ hr
  intro t ht
  rw [TemporalGauge.extendCurve_of_mem zero_le_one _ ht]
  exact hD ⟨t, ht⟩

/-- Initial value at the walls: the variation of `P q 0 = id` within the slab is zero. -/
theorem fderivWithin_transportAlongRay_zero_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) (hsT : s < T) {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) :
    fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) => transportAlongRay act hSkew hB y q.1 q.2 0)
      (Icc 0 (T - s) ×ˢ univ) p = 0 := by
  have hSu : UniqueDiffOn ℝ (Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc (sub_pos.mpr hsT)).prod uniqueDiffOn_univ
  have h := (hasFDerivWithinAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E) p
    (Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)))).congr
    (f₁ := fun q : ℝ × (Fin 2 → ℝ) => transportAlongRay act hSkew hB y q.1 q.2 0)
    (fun q hq => (transportAlongRay_spec act hSkew hB y q.2 hq.1).1)
    (transportAlongRay_spec act hSkew hB y p.2 hp).1
  exact h.fderivWithin (hSu p ⟨hp, mem_univ _⟩)


end YangMillsGlobal


namespace YangMillsGlobal

open Filter Set
open scoped ContDiff Topology

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
theorem fderivWithin_connectionAlongRay_param_apply
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hsT : s < T) (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r)
      (Icc 0 (T - s) ×ˢ univ) p v =
      (∑ j : Fin 2, v.2 j • B (s + r * p.1) (torusProj (y + r • p.2)) j) +
        r • ∑ j : Fin 2, p.2 j • fderivWithin ℝ
          (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
          (s + r * p.1, y + r • p.2) v j := by
  let Bb : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 := fun z => B z.1 (torusProj z.2)
  let params : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 (T - s) ×ˢ univ
  let slab : Set (ℝ × (Fin 2 → ℝ)) := Icc s T ×ˢ univ
  let ray : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun q => (s + r * q.1, y + r • q.2)
  let D := fderivWithin ℝ Bb slab (ray p)
  have hray : HasFDerivAt ray (r • ContinuousLinearMap.id ℝ (ℝ × (Fin 2 → ℝ))) p := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul r).const_add ((s, y) : ℝ × (Fin 2 → ℝ))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp only [ray, Pi.smul_apply, id_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, and_self]
  have hMem : p ∈ params := ⟨hp, mem_univ _⟩
  have hMaps : MapsTo ray params slab := by
    intro q hq
    have hq' : q.1 ∈ Icc 0 (T - s) := hq.1
    have hle : r * q.1 ≤ q.1 := mul_le_of_le_one_left hq'.1 hr.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change s ≤ s + r * q.1
      exact le_add_of_nonneg_right (mul_nonneg hr.1 hq'.1)
    · change s + r * q.1 ≤ T
      linarith [hq'.2]
  have hBd : HasFDerivWithinAt Bb D slab (ray p) :=
    (hB.differentiableOn (by simp) (ray p) (hMaps hMem)).hasFDerivWithinAt
  have hAlong : HasFDerivWithinAt (fun q => Bb (ray q))
      (D.comp (r • ContinuousLinearMap.id ℝ (ℝ × (Fin 2 → ℝ)))) params p :=
    hBd.comp p hray.hasFDerivWithinAt hMaps
  have hCoord (j : Fin 2) :=
    ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).hasFDerivAt (x := p) |>.hasFDerivWithinAt |>.smul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasFDerivWithinAt p hAlong)
  have hConn : HasFDerivWithinAt
      (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) _ params p :=
    ((hCoord 0).add (hCoord 1)).congr'
      (fun q _ => by
        simp only [connectionAlongRay, Fin.sum_univ_two, ray, Bb, Pi.add_apply, Pi.smul_apply',
          Function.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, PiLp.proj_apply]) hMem
  have hUnique : UniqueDiffOn ℝ params :=
    (uniqueDiffOn_Icc (sub_pos.mpr hsT)).prod uniqueDiffOn_univ
  rw [hConn.fderivWithin (hUnique p hMem)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, PiLp.proj_apply, ContinuousLinearMap.id_apply,
    map_smul, Fin.sum_univ_two, Function.comp_apply, ray, Bb, D, slab]
  rw [smul_comm (p.2 0) r, smul_comm (p.2 1) r, smul_add]
  abel

end YangMillsGlobal


namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual ray transport is differentiable within the closed lag slab. -/
theorem differentiableWithinAt_transportAlongRay_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y q.1 q.2 r)
      (Icc 0 (T - s) ×ˢ univ) p := by
  obtain ⟨Φ, hloc, hVar⟩ := exists_rayTransport_lagWall_core act hB y hsT
  have hpS : p ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hp, mem_univ _⟩
  have hActual (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)))
      (t : Icc (0 : ℝ) 1) :
      transportAlongRay act hSkew hB.continuousOn y q.1 q.2 t = Φ q t := by
    have hP := transportAlongRay_spec act hSkew hB.continuousOn y q.2 hq.1
    exact hloc q hq _ hP.1 hP.2.1 t
  obtain ⟨Φ', hΦ', -⟩ := hVar p hpS
  let ev : C(Icc (0 : ℝ) 1, E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousMap.evalCLM ℝ ⟨r, hr⟩
  have hEval : HasFDerivWithinAt (fun q => Φ q ⟨r, hr⟩) (ev.comp Φ')
      (Icc 0 (T - s) ×ˢ univ) p := by
    apply HasFDerivWithinAt.of_isLittleOTVS
    have he := ev.isBigOTVS_comp.trans_isLittleOTVS hΦ'.isLittleOTVS
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply,
      ContinuousMap.evalCLM_apply, ev] using he
  exact (hEval.congr (f₁ := fun q : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y q.1 q.2 r)
    (fun q hq => hActual q hq ⟨r, hr⟩) (hActual p hpS ⟨r, hr⟩)).differentiableWithinAt

end YangMillsGlobal

end
