/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.Compatibility
public import YangMillsGlobal.YMFlow.Gauge.AdjointAction
public import YangMillsGlobal.YMFlow.Gauge.MaurerCartan
public import YangMillsGlobal.YMFlow.Gauge.SpatialAdjoint

/-! # Removal of the DeTurck term from a smooth classical solution -/

public section

namespace YangMillsGlobal.TemporalGauge

open Set

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth temporal gauge transport converts a classical DeTurck solution into
a Yang–Mills solution with the same initial connection. -/
theorem undoDeTurckSmooth (S : YMHSetting n 𝔤 V) {T : ℝ}
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T)
    (hU : IsDeTurckOn S (Icc 0 T) U) :
    ∃ B, IsYMFlowOn S (Icc 0 T) B ∧ B 0 = U 0 := by
  let w := fun t => divFlat (U t)
  have hw : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => w z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    contDiffOn_divFlat hT hU.1
  obtain ⟨P, q, hP, hq, hP0, hq0, hPt, hqt, hbr⟩ :=
    exists_smooth_temporalTransport S hT w hw
  have hp := spatial_rightAdTransport S hT P q w hP hq hw hP0 hq0 hPt hqt
  have hmc := logarithmic_curvature_zero S hT q w hq
    (fun t ht => (contDiff_torus_slice hw (interior_subset ht)).of_le (by simp)) hq0 hqt
  refine ⟨fun t => transformedConnection (P t) (q t) (U t),
    transformed_isYMFlowOn S hU P q hP hq hPt hqt
      (fun t ht => hp t (interior_subset ht))
      (fun t ht => hbr t (interior_subset ht))
      (fun t ht => hmc t (interior_subset ht)), ?_⟩
  funext x
  apply PiLp.ext
  intro i
  simp [transformedConnection, hP0, hq0]

end YangMillsGlobal.TemporalGauge

end
