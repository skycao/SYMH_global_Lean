/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalIntegration

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Maps.OpenQuotient
import YangMillsGlobal.Stochastic.SlabTestDensity
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Slab functions in the cylindrical integration domain -/

public section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace YangMillsGlobal

/-- A square-integrable function supported in a positive-time slab belongs to the
closed cylindrical step submodule. Smooth time-supported tests approximate the
restriction to the slab, and extension by zero preserves the approximation error. -/
theorem mem_cylindricalIntervalClosure_of_memLp_slab {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {f : ℝ × Torus2 → Y} (t : ℝ)
    (hf : MemLp f 2 (volume : Measure (ℝ × Torus2)))
    (hsupp : ∀ z, z.1 ∉ Ioc (0 : ℝ) t → f z = 0) :
    hf.toLp f ∈ cylindricalIntervalClosure Y := by
  classical
  by_cases ht : 0 ≤ t
  swap
  · have hf0 : f = 0 := by
      funext z
      exact hsupp z (fun hz => ht (hz.1.le.trans hz.2))
    subst f
    simpa only [MemLp.toLp_zero] using (cylindricalIntervalClosure Y).zero_mem
  let T : ℝ≥0 := ⟨t, ht⟩
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 t
  let μ : Measure (ℝ × Torus2) := volume
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hclosed : IsClosed (cylindricalIntervalClosure Y : Set (Lp Y 2 μ)) :=
    Submodule.isClosed_topologicalClosure _
  change hf.toLp f ∈ (cylindricalIntervalClosure Y : Set (Lp Y 2 μ))
  rw [← hclosed.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hfD : MemLp f 2 (μ.restrict D) := hf.restrict D
  obtain ⟨u, ⟨h, ⟨hsmooth, _⟩, hae⟩, hdist⟩ := Metric.mem_closure_iff.1
    (dense_contDiff_timeSupport_Lp_two 0 t Y (hfD.toLp f)) ε hε
  have hcont : Continuous h := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
      IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    exact hq.continuous_comp_iff.mp hsmooth.continuous
  have hK : ContinuousOn h (Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2)) :=
    hcont.continuousOn
  have hslice (r : ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => h (r, torusProj x)) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  let v := (memLp_cylindricalTimeWindow hK).toLp (cylindricalTimeWindow T h)
  have hv : v ∈ cylindricalIntervalClosure Y :=
    cylindricalTimeWindow_toLp_mem_closure hK (fun r _ => hslice r)
  refine ⟨v, hv, ?_⟩
  have hwin : cylindricalTimeWindow T h = D.indicator h := rfl
  have hdiff : eLpNorm (⇑(hf.toLp f - v)) 2 μ =
      eLpNorm (D.indicator (f - h)) 2 μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) v, hf.coeFn_toLp,
      (memLp_cylindricalTimeWindow hK).coeFn_toLp] with z hz hzf hzv
    rw [hz, Pi.sub_apply, hzf, show v z = _ from hzv, hwin]
    by_cases hzD : z ∈ D
    · simp [indicator_of_mem hzD]
    · simp [indicator_of_notMem hzD, hsupp z hzD]
  have hrestrict : eLpNorm (⇑(hfD.toLp f - u)) 2 (μ.restrict D) =
      eLpNorm (f - h) 2 (μ.restrict D) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hfD.toLp f) u, hfD.coeFn_toLp, hae] with z hz hzf hzu
    simp only [hz, Pi.sub_apply, hzf, hzu]
  calc
    dist (hf.toLp f) v = ‖hf.toLp f - v‖ := dist_eq_norm _ _
    _ = (eLpNorm (f - h) 2 (μ.restrict D)).toReal := by
      rw [Lp.norm_def, hdiff, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    _ = ‖hfD.toLp f - u‖ := by rw [Lp.norm_def, hrestrict]
    _ = dist (hfD.toLp f) u := (dist_eq_norm _ _).symm
    _ < ε := hdist

end YangMillsGlobal

end
