/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.TransportedFlatBandCovariance
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import YangMillsGlobal.Stochastic.FlatBandSigmaDefect
import YangMillsGlobal.YMFlow.Gauge.ParameterDependence
import YangMillsGlobal.Heat.RayTransport
import Mathlib.Tactic.Linarith

/-! # Measurability of the flat-band ray transport in the noise source

For a fixed target `(t, x)`, the transport `flatBandRayTransport act hSkew hB s y t x` is
strongly measurable in `(s, y)`. The background is only continuous. On the good domain
`0 ≤ s ≤ t ≤ T` the transport equals the endpoint value of one linear evolution. That
evolution depends continuously on `(s, centredCellLift 0 y, flatBandRayDisplacement y x)`.
Off the good domain the transport is the identity by definition.
-/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The centred cell lift at the origin is measurable. -/
private theorem measurable_centredCellLift_zero : Measurable (centredCellLift 0) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun θ : AddCircle (2 * Real.pi) =>
      (AddCircle.equivIco (2 * Real.pi) (0 - Real.pi) θ : ℝ)) :=
    measurable_subtype_coe.comp
      (AddCircle.measurableEquivIco (2 * Real.pi) (0 - Real.pi)).measurable
  simpa only [Function.comp_def, centredCellLift, Pi.zero_apply] using
    h.comp (measurable_pi_apply i)

/-- Off the good domain `0 ≤ s ≤ t ≤ T` the flat-band transport is the identity. -/
private theorem flatBandRayTransport_eq_id
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {s t : ℝ} (y x : Torus2)
    (h : ¬ (0 ≤ s ∧ s ≤ t ∧ t ≤ T)) :
    flatBandRayTransport act hSkew hB s y t x = ContinuousLinearMap.id ℝ Y := by
  unfold flatBandRayTransport
  split
  next hs =>
    have hLag : t - s ∉ Icc 0 (T - s) := fun hl =>
      h ⟨hs, by linarith [hl.1], by linarith [hl.2]⟩
    rw [transportAlongRay, dite_eq_right hLag]
  next => rfl

/-- Internal: the time clamp is inactive along a ray of the good domain. -/
private theorem flatBandRay_clamp_eq {s t r : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : r ∈ Icc (0 : ℝ) 1) : max 0 (min t (s + r * (t - s))) = s + r * (t - s) := by
  have h1 : r * (t - s) ≤ t - s := mul_le_of_le_one_left (sub_nonneg.mpr hst) hr.2
  have h0 : 0 ≤ r * (t - s) := mul_nonneg hr.1 (sub_nonneg.mpr hst)
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal: the ray coefficient of the time-clamped background is jointly continuous in
the source time, base lift, displacement and ray parameter. -/
private theorem continuous_clampedConnectionAlongRay
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Continuous (fun w : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ =>
      connectionAlongRay (fun τ θ => B (max 0 (min t τ)) θ) w.1.1 w.1.2.1 (t - w.1.1)
        w.1.2.2 w.2) := by
  let tm : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ → ℝ := fun w =>
    max 0 (min t (w.1.1 + w.2 * (t - w.1.1)))
  let ξ : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ → Fin 2 → ℝ := fun w =>
    w.1.2.1 + w.2 • w.1.2.2
  have hτ : Continuous tm :=
    continuous_const.max (continuous_const.min ((continuous_fst.comp continuous_fst).add
      (continuous_snd.mul (continuous_const.sub (continuous_fst.comp continuous_fst)))))
  have hξ : Continuous ξ :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hMaps : ∀ w, (tm w, ξ w) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ)) := fun w =>
    ⟨⟨le_max_left _ _, max_le (ht0.trans htT) ((min_le_left _ _).trans htT)⟩, mem_univ _⟩
  have hAlong : Continuous (fun w => B (tm w) (torusProj (ξ w))) :=
    hB.comp_continuous (hτ.prodMk hξ) hMaps
  have hδ (j : Fin 2) :
      Continuous (fun w : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ => w.1.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hSum : Continuous (fun w : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ =>
      w.1.2.2 0 • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0) (B (tm w) (torusProj (ξ w))) +
        w.1.2.2 1 • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1)
          (B (tm w) (torusProj (ξ w)))) :=
    ((hδ 0).smul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).continuous.comp hAlong)).add
      ((hδ 1).smul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).continuous.comp hAlong))
  refine hSum.congr fun w => ?_
  simp only [connectionAlongRay, Fin.sum_univ_two, PiLp.proj_apply, tm, ξ]

/-- The endpoint of a linear evolution depends continuously on its coefficient path. -/
private theorem continuous_linearSolution_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (v : E) :
    Continuous (fun A : C(Icc (0 : ℝ) 1, E →L[ℝ] E) =>
      TemporalGauge.linearSolution zero_le_one A v ⟨1, zero_le_one, le_rfl⟩) := by
  have hsolve : Continuous (fun z : C(Icc (0 : ℝ) 1, E →L[ℝ] E) × E =>
      TemporalGauge.linearSolution zero_le_one z.1 z.2) :=
    (TemporalGauge.contDiff_linearSolution (E := E)
      (show (0 : ℝ) ≤ 1 from zero_le_one) (m := 0)).continuous
  have hdata : Continuous (fun A : C(Icc (0 : ℝ) 1, E →L[ℝ] E) => (A, v)) :=
    continuous_id.prodMk continuous_const
  exact (continuous_eval_const ⟨1, zero_le_one, le_rfl⟩).comp (hsolve.comp hdata)

/-- Internal: for `0 ≤ t ≤ T`, the actual transport on `0 ≤ s ≤ t` is a continuous
function of `(s, centredCellLift 0 y, flatBandRayDisplacement y x)`. -/
private theorem exists_continuous_flatBandRayTransport_eq
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : Torus2) :
    ∃ g : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → Y →L[ℝ] Y, Continuous g ∧
      ∀ (s : ℝ) (y : Torus2), s ∈ Icc 0 t →
        flatBandRayTransport act hSkew hB s y t x =
          g (s, centredCellLift 0 y, flatBandRayDisplacement y x) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let K : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × Icc (0 : ℝ) 1 →
      (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) := fun w =>
    ContinuousLinearMap.compL ℝ Y Y Y
      (-act.toContinuousBilinearMap (connectionAlongRay (fun τ θ => B (max 0 (min t τ)) θ)
        w.1.1 w.1.2.1 (t - w.1.1) w.1.2.2 w.2))
  have hK : Continuous K :=
    (ContinuousLinearMap.compL ℝ Y Y Y).continuous.comp
      ((act.toContinuousBilinearMap.continuous.comp
        ((continuous_clampedConnectionAlongRay hB ht0 htT).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).neg)
  let Kc : C((ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × Icc (0 : ℝ) 1,
      (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y)) := ⟨K, hK⟩
  refine ⟨fun p => TemporalGauge.linearSolution h01 (Kc.curry p)
    (ContinuousLinearMap.id ℝ Y) ⟨1, h01, le_rfl⟩, ?_, ?_⟩
  · exact (continuous_linearSolution_one (ContinuousLinearMap.id ℝ Y)).comp Kc.curry.continuous
  · intro s y hs
    have hs0 : 0 ≤ s := hs.1
    have hLag : t - s ∈ Icc 0 (T - s) := ⟨sub_nonneg.mpr hs.2, by linarith [hs.2]⟩
    have hspec := transportAlongRay_spec act hSkew
      (hB.mono (prod_mono (Icc_subset_Icc_left hs0) Subset.rfl))
      (centredCellLift 0 y) (flatBandRayDisplacement y x) hLag
    let p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      (s, centredCellLift 0 y, flatBandRayDisplacement y x)
    let u := TemporalGauge.linearSolution h01 (Kc.curry p) (ContinuousLinearMap.id ℝ Y)
    have hQ0 : TemporalGauge.extendCurve h01 u 0 = ContinuousLinearMap.id ℝ Y := by
      rw [TemporalGauge.extendCurve_of_mem h01 u ⟨le_rfl, h01⟩]
      exact TemporalGauge.linearSolution_initial h01 _ _
    have hQ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (TemporalGauge.extendCurve h01 u)
        ((-act.toContinuousBilinearMap (connectionAlongRay B s (centredCellLift 0 y) (t - s)
          (flatBandRayDisplacement y x) r)).comp (TemporalGauge.extendCurve h01 u r))
        (Icc 0 1) r := by
      intro r hr
      have hconn : connectionAlongRay (fun τ θ => B (max 0 (min t τ)) θ) s
          (centredCellLift 0 y) (t - s) (flatBandRayDisplacement y x) r =
          connectionAlongRay B s (centredCellLift 0 y) (t - s)
            (flatBandRayDisplacement y x) r := by
        simp only [connectionAlongRay, flatBandRay_clamp_eq hs0 hs.2 hr]
      have hcoef : Kc.curry p ⟨r, hr⟩ = ContinuousLinearMap.compL ℝ Y Y Y
          (-act.toContinuousBilinearMap (connectionAlongRay B s (centredCellLift 0 y) (t - s)
            (flatBandRayDisplacement y x) r)) := by
        rw [← hconn]; rfl
      have hd := TemporalGauge.hasDerivWithinAt_linearSolution h01 (Kc.curry p)
        (ContinuousLinearMap.id ℝ Y) r hr
      rw [hcoef, ContinuousLinearMap.compL_apply] at hd
      rw [TemporalGauge.extendCurve_of_mem h01 u hr]
      exact hd
    have hEq := hspec.2.2.2 (TemporalGauge.extendCurve h01 u) hQ0 hQ
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨h01, le_rfl⟩)
    rw [flatBandRayTransport, dite_eq_left hs0]
    exact hEq.trans (TemporalGauge.extendCurve_of_mem h01 u ⟨h01, le_rfl⟩)

/-- For a fixed target, the flat-band transport is strongly measurable in the noise source. -/
theorem stronglyMeasurable_flatBandRayTransport
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (t : ℝ) (x : Torus2) :
    StronglyMeasurable
      (fun z : ℝ × Torus2 => flatBandRayTransport act hSkew hB z.1 z.2 t x) := by
  classical
  by_cases hgood : 0 ≤ t ∧ t ≤ T
  · obtain ⟨g, hg, hEq⟩ :=
      exists_continuous_flatBandRayTransport_eq act hSkew hB hgood.1 hgood.2 x
    have hφ : Measurable fun z : ℝ × Torus2 =>
        (z.1, centredCellLift 0 z.2, flatBandRayDisplacement z.2 x) :=
      measurable_fst.prodMk ((measurable_centredCellLift_zero.comp measurable_snd).prodMk
        ((measurable_flatBandRayDisplacement x).comp measurable_snd))
    have hS : MeasurableSet (Prod.fst ⁻¹' Icc (0 : ℝ) t : Set (ℝ × Torus2)) :=
      measurableSet_Icc.preimage measurable_fst
    have hpw : StronglyMeasurable ((Prod.fst ⁻¹' Icc (0 : ℝ) t).piecewise
        (fun z : ℝ × Torus2 => g (z.1, centredCellLift 0 z.2, flatBandRayDisplacement z.2 x))
        (fun _ => ContinuousLinearMap.id ℝ Y)) :=
      StronglyMeasurable.piecewise hS (hg.stronglyMeasurable.comp_measurable hφ)
        stronglyMeasurable_const
    convert hpw using 1
    funext z
    by_cases hz : z.1 ∈ Icc (0 : ℝ) t
    · simp only [Set.piecewise, mem_preimage, hz, ↓reduceIte]
      exact hEq z.1 z.2 hz
    · simp only [Set.piecewise, mem_preimage, hz, ↓reduceIte]
      exact flatBandRayTransport_eq_id act hSkew hB z.2 x fun h => hz ⟨h.1, h.2.1⟩
  · convert (stronglyMeasurable_const (b := ContinuousLinearMap.id ℝ Y) :
      StronglyMeasurable fun _ : ℝ × Torus2 => ContinuousLinearMap.id ℝ Y) using 1
    funext z
    exact flatBandRayTransport_eq_id act hSkew hB z.2 x
      fun h => hgood ⟨h.1.trans h.2.1, h.2.2⟩

end YangMillsGlobal

end
