/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalSmoothKernel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Initial-time limits for cylindrical kernel integrals

Square-integrability of the actual deterministic matrix row gives an
`L²` limit of its cutoff integrals at the initial face. Smooth positive
tails give membership in the closed step submodule and connect each
cutoff to the frozen path integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The deterministic integrand for output coordinate `j` in the basis
used by the frozen distribution pairing. -/
@[expose] noncomputable def cylindricalKernelRow (K : ℝ → Torus2 → Y →L[ℝ] Y)
    (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) : Y :=
  ∑ i, inner ℝ (stdOrthonormalBasis ℝ Y j)
    (K z.1 z.2 (stdOrthonormalBasis ℝ Y i)) • stdOrthonormalBasis ℝ Y i

/-- A kernel row cut off to the interval `(r,t]`. -/
@[expose] noncomputable def cylindricalKernelRowOn (K : ℝ → Torus2 → Y →L[ℝ] Y)
    (j : Fin (Module.finrank ℝ Y)) (r t : ℝ) : ℝ × Torus2 → Y :=
  (Prod.fst ⁻¹' Ioc r t).indicator (cylindricalKernelRow K j)

/-- The local joint smoothness required of the lifted kernel on each
positive compact tail of the time window. -/
@[expose] def KernelSmoothOnPositiveTails (K : ℝ → Torus2 → Y →L[ℝ] Y) (T : ℝ≥0) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) (T : ℝ), ∃ U : Set ℝ, IsOpen U ∧ Icc r (T : ℝ) ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))

/-- The local joint smoothness required of the lifted kernel on each
compact tail `[r,T]` with `a < r ≤ T`. At `a = 0` its body is that of
`KernelSmoothOnPositiveTails`. -/
@[expose] def KernelSmoothOnTailsFrom (K : ℝ → Torus2 → Y →L[ℝ] Y) (a : ℝ) (T : ℝ≥0) : Prop :=
  ∀ r ∈ Ioc a (T : ℝ), ∃ U : Set ℝ, IsOpen U ∧ Icc r (T : ℝ) ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))

/-- The cutoff of a square-integrable initial-time row as an element of
the ambient time-space `L²`. -/
@[expose] noncomputable def cylindricalKernelTruncationLp
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) (r : ℝ) :
    Lp Y 2 (volume : Measure (ℝ × Torus2)) :=
  (hF.indicator (measurableSet_Ioi.preimage measurable_fst).nullMeasurableSet).toLp
    ((Prod.fst ⁻¹' Ioi r).indicator (cylindricalKernelRowOn K j 0 T))

/-- The cutoff to `(r,T]` of a square-integrable row on `(a,T]`, as an
element of the ambient time-space `L²`. At `a = 0` its body is that of
`cylindricalKernelTruncationLp`. -/
@[expose] noncomputable def cylindricalKernelTruncationLpFrom
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {a : ℝ} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) (r : ℝ) :
    Lp Y 2 (volume : Measure (ℝ × Torus2)) :=
  (hF.indicator (measurableSet_Ioi.preimage measurable_fst).nullMeasurableSet).toLp
    ((Prod.fst ⁻¹' Ioi r).indicator (cylindricalKernelRowOn K j a T))

private theorem coe_truncationLpFrom_raw
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {a : ℝ} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) (r : ℝ) :
    cylindricalKernelTruncationLpFrom hF r =ᵐ[volume]
      (Prod.fst ⁻¹' Ioi r).indicator (cylindricalKernelRowOn K j a T) :=
  (hF.indicator (measurableSet_Ioi.preimage measurable_fst).nullMeasurableSet).coeFn_toLp

/-- A cutoff at or above the lower endpoint `a` has the expected
representative on `(r,T]`. -/
theorem coe_cylindricalKernelTruncationLpFrom
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {a : ℝ} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) {r : ℝ} (hr : a ≤ r) :
    cylindricalKernelTruncationLpFrom hF r =ᵐ[volume] cylindricalKernelRowOn K j r T := by
  refine (coe_truncationLpFrom_raw hF r).trans ?_
  have hset : (Prod.fst ⁻¹' Ioi r : Set (ℝ × Torus2)) ∩ (Prod.fst ⁻¹' Ioc a (T : ℝ)) =
      Prod.fst ⁻¹' Ioc r (T : ℝ) := by
    ext z
    change (r < z.1 ∧ (a < z.1 ∧ z.1 ≤ T)) ↔ (r < z.1 ∧ z.1 ≤ T)
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hr.trans_lt h.1, h.2⟩⟩
  rw [cylindricalKernelRowOn, indicator_indicator, hset]
  rfl

/-- A nonnegative cutoff has the expected representative on `(r,T]`. -/
theorem coe_cylindricalKernelTruncationLp
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) {r : ℝ} (hr : 0 ≤ r) :
    cylindricalKernelTruncationLp hF r =ᵐ[volume] cylindricalKernelRowOn K j r T :=
  coe_cylindricalKernelTruncationLpFrom hF hr

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
private theorem sub_indicator_Ioi_of_le_base (a : ℝ) (F : ℝ × Torus2 → Y)
    (hF : ∀ z : ℝ × Torus2, z.1 ≤ a → F z = 0) (r : ℝ) :
    F - (Prod.fst ⁻¹' Ioi r).indicator F = (Prod.fst ⁻¹' Ioc a r).indicator F := by
  funext z
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioi r
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a r
  change F z - A.indicator F z = D.indicator F z
  by_cases hr : r < z.1
  · have hA : z ∈ A := hr
    have hD : z ∉ D := fun h => hr.not_ge h.2
    rw [indicator_of_mem hA, indicator_of_notMem hD, sub_self]
  · have hA : z ∉ A := hr
    rw [indicator_of_notMem hA, sub_zero]
    by_cases hp : a < z.1
    · have hD : z ∈ D := ⟨hp, le_of_not_gt hr⟩
      rw [indicator_of_mem hD]
    · have hD : z ∉ D := fun h => hp h.1
      rw [indicator_of_notMem hD, hF z (le_of_not_gt hp)]

private theorem tendsto_volume_timeStrip (a : ℝ) :
    Tendsto (fun r : ℝ => (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc a r))
      (𝓝 a) (𝓝 0) := by
  let c := (volume : Measure Torus2) univ
  have hc : c ≠ ∞ := measure_ne_top _ _
  have he (r : ℝ) : (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc a r) =
      ENNReal.ofReal (r - a) * c := by
    have h : (Prod.fst ⁻¹' Ioc a r : Set (ℝ × Torus2)) = Ioc a r ×ˢ univ := by
      ext z
      simp
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  have hs : Tendsto (fun r : ℝ => r - a) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right a).tendsto a
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (r - a) * c) (𝓝 a) (𝓝 0) := by
    have hmul := (ENNReal.continuousAt_mul_const (a := c) (b := ENNReal.ofReal 0) (Or.inl hc))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using
      hmul.tendsto.comp ((ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hs)
  exact ht.congr fun r => (he r).symm

/-- The omitted strip `(a,r]` has vanishing time-space `L²` norm as `r → a`. -/
theorem tendsto_cylindricalKernelTruncationLpFrom
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {a : ℝ} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) :
    Tendsto (cylindricalKernelTruncationLpFrom hF) (𝓝 a)
      (𝓝 (hF.toLp (cylindricalKernelRowOn K j a T))) := by
  let F := cylindricalKernelRowOn K j a T
  let μ : Measure (ℝ × Torus2) := volume
  let R (r : ℝ) : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a r
  have hz (z : ℝ × Torus2) (hs : z.1 ≤ a) : F z = 0 := by
    have hno : z ∉ Prod.fst ⁻¹' Ioc a (T : ℝ) := fun h => (not_lt_of_ge hs) h.1
    exact indicator_of_notMem hno _
  have hd (r : ℝ) : edist (cylindricalKernelTruncationLpFrom hF r) (hF.toLp F) =
      eLpNorm ((R r).indicator F) 2 μ := by
    have htr : cylindricalKernelTruncationLpFrom hF r =ᵐ[μ]
        (Prod.fst ⁻¹' Ioi r).indicator F :=
      coe_truncationLpFrom_raw hF r
    rw [edist_comm, Lp.edist_def,
      eLpNorm_congr_ae (hF.coeFn_toLp.sub htr), sub_indicator_Ioi_of_le_base a F hz]
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη₀, hηε⟩ := exists_between hε
  obtain ⟨δ, hδ, hsmall⟩ := hF.eLpNorm_indicator_le (by norm_num) (by simp) hη₀
  filter_upwards [(tendsto_volume_timeStrip a).eventually (gt_mem_nhds hδ)] with r hr
  rw [hd]
  have hR : NullMeasurableSet (R r) μ :=
    (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet
  exact (hsmall (R r) hR hr.le).trans_lt hηε

/-- The omitted initial-time strip has vanishing time-space `L²` norm. -/
theorem tendsto_cylindricalKernelTruncationLp
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {T : ℝ≥0}
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) :
    Tendsto (cylindricalKernelTruncationLp hF) (𝓝 0)
      (𝓝 (hF.toLp (cylindricalKernelRowOn K j 0 T))) :=
  tendsto_cylindricalKernelTruncationLpFrom hF

private theorem continuousOn_of_continuousOn_torusLift {E : Type*} [TopologicalSpace E]
    {F : ℝ × Torus2 → E} {A : Set ℝ}
    (hF : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => F (p.1, torusProj p.2))
      (A ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContinuousOn F (A ×ˢ (univ : Set Torus2)) := by
  let π : (ℝ × (Fin 2 → ℝ)) → ℝ × Torus2 := Prod.map id torusProj
  let S := A ×ˢ (univ : Set Torus2)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  apply continuousOn_iff_continuous_domRestrict.2
  apply (hπ.restrictPreimage S).continuous_comp_iff.1
  exact continuousOn_iff_continuous_domRestrict.1 hF

private theorem contDiffOn_cylindricalKernelRow_lift
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) (j : Fin (Module.finrank ℝ Y)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => cylindricalKernelRow K j (z.1, torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  unfold cylindricalKernelRow
  apply ContDiffOn.sum
  intro i _
  let b := stdOrthonormalBasis ℝ Y
  exact ((innerSL ℝ (b j)).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ Y (b i)).contDiff.comp_contDiffOn hK)).smul contDiffOn_const

private theorem exists_slabInput_of_continuousOn {F : ℝ × Torus2 → Y} {r t : ℝ≥0}
    (hrt : r ≤ t) (hc : ContinuousOn F (Icc (r : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2)))
    (hsmooth : ∀ s ∈ Icc (r : ℝ) (t : ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun x => F (s, torusProj x))) :
    ∃ G : cylindricalIntervalClosure Y,
      (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)).indicator F := by
  have hle : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  let c (s : ℝ) : ℝ := max (r : ℝ) (min (t : ℝ) s)
  let π (z : ℝ × Torus2) := (c z.1, z.2)
  have hπ : Continuous π :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hcs (s : ℝ) : c s ∈ Icc (r : ℝ) (t : ℝ) :=
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  let F' := F ∘ π
  have hc' : Continuous F' :=
    continuousOn_univ.1 (hc.comp hπ.continuousOn (fun z _ => ⟨hcs z.1, mem_univ z.2⟩))
  have hs' (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => F' (s, torusProj x)) :=
    hsmooth (c s) (hcs s)
  let window (u : ℝ≥0) := cylindricalTimeWindow u F'
  have hwindow (u : ℝ≥0) : MemLp (window u) 2 (volume : Measure (ℝ × Torus2)) :=
    memLp_cylindricalTimeWindow hc'.continuousOn
  let f₁ := (hwindow t).toLp (window t)
  let f₀ := (hwindow r).toLp (window r)
  have h₁ : f₁ ∈ cylindricalIntervalClosure Y :=
    cylindricalTimeWindow_toLp_mem_closure hc'.continuousOn (fun s _ => hs' s)
  have h₀ : f₀ ∈ cylindricalIntervalClosure Y :=
    cylindricalTimeWindow_toLp_mem_closure hc'.continuousOn (fun s _ => hs' s)
  refine ⟨⟨f₁ - f₀, (cylindricalIntervalClosure Y).sub_mem h₁ h₀⟩, ?_⟩
  change ((f₁ - f₀ : Lp Y 2 _) : (ℝ × Torus2) → Y) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub f₁ f₀, (hwindow t).coeFn_toLp, (hwindow r).coeFn_toLp]
    with z hz hzt hzr
  rw [hz, Pi.sub_apply, hzt, hzr]
  let A (u : ℝ≥0) : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc 0 (u : ℝ)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  change (A t).indicator F' z - (A r).indicator F' z = D.indicator F z
  by_cases hr : z ∈ A r
  · have ht : z ∈ A t := ⟨hr.1, hr.2.trans hle⟩
    have hd : z ∉ D := fun h => h.1.not_ge hr.2
    rw [indicator_of_mem ht, indicator_of_mem hr, indicator_of_notMem hd, sub_self]
  · by_cases ht : z ∈ A t
    · have hd : z ∈ D := ⟨lt_of_not_ge fun hx => hr ⟨ht.1, hx⟩, ht.2⟩
      rw [indicator_of_mem ht, indicator_of_notMem hr, indicator_of_mem hd, sub_zero]
      have hπz : π z = z := by
        rcases z with ⟨s, x⟩
        change (c s, x) = (s, x)
        have hs₁ : (r : ℝ) ≤ s := hd.1.le
        have hs₂ : s ≤ (t : ℝ) := hd.2
        simp only [c, min_eq_right hs₂, max_eq_right hs₁]
      exact congrArg F hπz
    · have hd : z ∉ D := fun h => ht ⟨r.coe_nonneg.trans_lt h.1, h.2⟩
      rw [indicator_of_notMem ht, indicator_of_notMem hr, indicator_of_notMem hd, sub_zero]

/-- Joint smoothness around a compact nonnegative slab admits its actual
matrix row to the closed step submodule. -/
theorem exists_cylindricalKernelSlabInput
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y))
    {r t : ℝ≥0} (hrt : r ≤ t) {U : Set ℝ} (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ G : cylindricalIntervalClosure Y,
      (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j r t := by
  have hrow := contDiffOn_cylindricalKernelRow_lift hK j
  have hsmooth (s : ℝ) (hs : s ∈ Icc (r : ℝ) (t : ℝ)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => cylindricalKernelRow K j (s, torusProj x)) := by
    rw [← contDiffOn_univ]
    exact hrow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨hS hs, mem_univ x⟩)
  have hc : ContinuousOn (cylindricalKernelRow K j)
      (Icc (r : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2)) :=
    continuousOn_of_continuousOn_torusLift
      (hrow.continuousOn.mono (fun z hz => ⟨hS hz.1, hz.2⟩))
  exact exists_slabInput_of_continuousOn hrt hc hsmooth

variable {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0} {j : Fin (Module.finrank ℝ Y)}

private theorem truncationLpFrom_mem_closure_of_tail (ha : 0 ≤ a)
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {r : ℝ} (hr : r ∈ Ioc a (T : ℝ)) :
    cylindricalKernelTruncationLpFrom hF r ∈ cylindricalIntervalClosure Y := by
  obtain ⟨U, _, hS, hK⟩ := hSmooth r hr
  let s : ℝ≥0 := ⟨r, ha.trans hr.1.le⟩
  obtain ⟨G, hG⟩ := exists_cylindricalKernelSlabInput K j
    (show s ≤ T from NNReal.coe_le_coe.mp hr.2) hS hK
  have he : cylindricalKernelTruncationLpFrom hF r = (G : Lp Y 2 volume) :=
    Lp.ext ((coe_cylindricalKernelTruncationLpFrom hF hr.1.le).trans hG.symm)
  rw [he]
  exact G.property

/-- The full matrix row on `(a,T]` belongs to the closed step submodule
when it is square-integrable and smooth on compact tails above `a`. -/
theorem cylindricalKernelInputFromLp_mem_closure
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) :
    hF.toLp (cylindricalKernelRowOn K j a T) ∈ cylindricalIntervalClosure Y := by
  have hc : IsClosed
      ((cylindricalIntervalClosure Y) : Set (Lp Y 2 (volume : Measure (ℝ × Torus2)))) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure
  refine hc.mem_of_tendsto ((tendsto_cylindricalKernelTruncationLpFrom hF).mono_left
    (nhdsWithin_le_nhds (s := Ioi a))) ?_
  filter_upwards [Ioc_mem_nhdsGT haT] with r hr
  exact truncationLpFrom_mem_closure_of_tail ha hSmooth hF hr

/-- The full initial-time matrix row belongs to the closed step submodule
when it is square-integrable and smooth on positive compact tails. -/
theorem cylindricalKernelInitialLp_mem_closure
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) :
    hF.toLp (cylindricalKernelRowOn K j 0 T) ∈ cylindricalIntervalClosure Y :=
  cylindricalKernelInputFromLp_mem_closure (a := 0) le_rfl (NNReal.coe_pos.mpr hT) hSmooth hF

private theorem truncationLpFrom_mem_closure
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) (r : ℝ) :
    cylindricalKernelTruncationLpFrom hF r ∈ cylindricalIntervalClosure Y := by
  by_cases hr : a < r
  · by_cases hrT : r ≤ T
    · exact truncationLpFrom_mem_closure_of_tail ha hSmooth hF ⟨hr, hrT⟩
    · have hz : cylindricalKernelTruncationLpFrom hF r = 0 := by
        apply Lp.ext
        refine (coe_cylindricalKernelTruncationLpFrom hF hr.le).trans ?_
        have hempty : Ioc r (T : ℝ) = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hrT)
        rw [cylindricalKernelRowOn, hempty, preimage_empty, indicator_empty]
        exact (Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))).symm
      rw [hz]
      exact (cylindricalIntervalClosure Y).zero_mem
  · have hz : cylindricalKernelTruncationLpFrom hF r =
        hF.toLp (cylindricalKernelRowOn K j a T) := by
      apply Lp.ext
      refine ((coe_truncationLpFrom_raw hF r).trans ?_).trans hF.coeFn_toLp.symm
      have hset : (Prod.fst ⁻¹' Ioi r : Set (ℝ × Torus2)) ∩ (Prod.fst ⁻¹' Ioc a (T : ℝ)) =
          Prod.fst ⁻¹' Ioc a (T : ℝ) :=
        inter_eq_right.mpr fun z hz => (le_of_not_gt hr).trans_lt hz.1
      rw [cylindricalKernelRowOn, indicator_indicator, hset]
    rw [hz]
    exact cylindricalKernelInputFromLp_mem_closure ha haT hSmooth hF

/-- The deterministic row on `(a,T]` in the closed `L²` domain. -/
@[expose] noncomputable def cylindricalKernelInputFrom
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) : cylindricalIntervalClosure Y :=
  ⟨hF.toLp (cylindricalKernelRowOn K j a T),
    cylindricalKernelInputFromLp_mem_closure ha haT hSmooth hF⟩

/-- The deterministic cutoff of the row on `(a,T]` in the closed `L²` domain. -/
@[expose] noncomputable def cylindricalKernelTruncatedInputFrom
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) (r : ℝ) :
    cylindricalIntervalClosure Y :=
  ⟨cylindricalKernelTruncationLpFrom hF r, by
    exact truncationLpFrom_mem_closure ha haT hSmooth hF r⟩

/-- The deterministic initial-time row in the closed `L²` domain. -/
@[expose] noncomputable def cylindricalKernelInitialInput
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) : cylindricalIntervalClosure Y :=
  ⟨hF.toLp (cylindricalKernelRowOn K j 0 T), cylindricalKernelInitialLp_mem_closure hT hSmooth hF⟩

/-- The deterministic truncated row in the closed `L²` domain. -/
@[expose] noncomputable def cylindricalKernelTruncatedInput
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) (r : ℝ) :
    cylindricalIntervalClosure Y :=
  ⟨cylindricalKernelTruncationLp hF r, by
    exact truncationLpFrom_mem_closure (a := 0) le_rfl (NNReal.coe_pos.mpr hT) hSmooth hF r⟩

/-- The truncated deterministic rows converge in the closed step domain as `r → a`. -/
theorem tendsto_cylindricalKernelTruncatedInputFrom
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) :
    Tendsto (cylindricalKernelTruncatedInputFrom ha haT hSmooth hF) (𝓝 a)
      (𝓝 (cylindricalKernelInputFrom ha haT hSmooth hF)) :=
  tendsto_subtype_rng.2 (tendsto_cylindricalKernelTruncationLpFrom hF)

/-- The truncated deterministic rows converge in the closed step domain. -/
theorem tendsto_cylindricalKernelTruncatedInput
    (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) :
    Tendsto (cylindricalKernelTruncatedInput hT hSmooth hF) (𝓝 0)
      (𝓝 (cylindricalKernelInitialInput hT hSmooth hF)) :=
  tendsto_subtype_rng.2 (tendsto_cylindricalKernelTruncationLp hF)

section Wiener

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- Each fixed cutoff `r ∈ (a,T]` of the frozen path integral equals the
stochastic integral of its deterministic truncated row. -/
theorem IsCylindricalWiener.ae_inner_noisePathIntegral_eq_truncatedInputFrom
    (hW : IsCylindricalWiener 𝓕 P W) (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {r : ℝ} (hr : r ∈ Ioc a (T : ℝ)) :
    (fun ω => inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) K r T)) =ᵐ[P]
      (hW.cylindricalIntegration (cylindricalKernelTruncatedInputFrom ha haT hSmooth hF r) :
        Ω → ℝ) := by
  obtain ⟨U, hU, hS, hK⟩ := hSmooth r hr
  let u : ℝ≥0 := ⟨r, ha.trans hr.1.le⟩
  obtain ⟨G, hG, he⟩ := hW.exists_ae_inner_noisePathIntegral_eq_cylindricalIntegration K hU
    (r := u) (t := T) (show u ≤ T from NNReal.coe_le_coe.mp hr.2) hS hK j
  have hEq : cylindricalKernelTruncatedInputFrom ha haT hSmooth hF r = G := by
    apply Subtype.ext
    apply Lp.ext
    exact (coe_cylindricalKernelTruncationLpFrom hF hr.1.le).trans hG.symm
  rw [hEq]
  exact he

/-- Each fixed positive truncation of the frozen path integral equals
the stochastic integral of its deterministic truncated row. -/
theorem IsCylindricalWiener.ae_inner_noisePathIntegral_eq_truncatedInput
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) :
    (fun ω => inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) K r T)) =ᵐ[P]
      (hW.cylindricalIntegration (cylindricalKernelTruncatedInput hT hSmooth hF r) : Ω → ℝ) :=
  hW.ae_inner_noisePathIntegral_eq_truncatedInputFrom (a := 0) le_rfl
    (NNReal.coe_pos.mpr hT) hSmooth hF hr

/-- The stochastic cutoff integrals converge in `L²(P)` as the cutoff
decreases to the lower endpoint `a`. -/
theorem IsCylindricalWiener.tendsto_cylindricalIntegration_truncatedInputFrom
    (hW : IsCylindricalWiener 𝓕 P W) (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) :
    Tendsto (fun r =>
        hW.cylindricalIntegration (cylindricalKernelTruncatedInputFrom ha haT hSmooth hF r))
      (𝓝[>] a)
      (𝓝 (hW.cylindricalIntegration (cylindricalKernelInputFrom ha haT hSmooth hF))) :=
  (hW.cylindricalIntegration.continuous.tendsto _).comp
    ((tendsto_cylindricalKernelTruncatedInputFrom ha haT hSmooth hF).mono_left nhdsWithin_le_nhds)

/-- The stochastic cutoff integrals converge in `L²(P)` as the cutoff
decreases to the initial face. -/
theorem IsCylindricalWiener.tendsto_cylindricalIntegration_truncatedInput
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) :
    Tendsto (fun r => hW.cylindricalIntegration (cylindricalKernelTruncatedInput hT hSmooth hF r))
      (𝓝[>] (0 : ℝ))
      (𝓝 (hW.cylindricalIntegration (cylindricalKernelInitialInput hT hSmooth hF))) :=
  (hW.cylindricalIntegration.continuous.tendsto _).comp
    ((tendsto_cylindricalKernelTruncatedInput hT hSmooth hF).mono_left nhdsWithin_le_nhds)

/-- A single deterministic sequence of cutoff times `rₙ ↓ a` gives almost
sure convergence of the corresponding frozen path integrals. -/
theorem IsCylindricalWiener.exists_seq_ae_inner_noisePathIntegral_tendsto_from
    (hW : IsCylindricalWiener 𝓕 P W) (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioc a (T : ℝ)) ∧ Tendsto r atTop (𝓝[>] a) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => inner ℝ (stdOrthonormalBasis ℝ Y j)
        (noisePathIntegral (W ω) K (r n) T)) atTop
        (𝓝 (hW.cylindricalIntegration (cylindricalKernelInputFrom ha haT hSmooth hF) ω)) := by
  let q (n : ℕ) : ℝ := a + ((T : ℝ) - a) / ((n : ℝ) + 1)
  have hTa : (0 : ℝ) < (T : ℝ) - a := sub_pos.2 haT
  have hq (n : ℕ) : q n ∈ Ioc a (T : ℝ) := by
    have h₁ : 0 < ((T : ℝ) - a) / ((n : ℝ) + 1) := div_pos hTa (by positivity)
    have h₂ : ((T : ℝ) - a) / ((n : ℝ) + 1) ≤ (T : ℝ) - a :=
      div_le_self hTa.le (le_add_of_nonneg_left (by positivity))
    refine ⟨?_, ?_⟩
    · change a < a + ((T : ℝ) - a) / ((n : ℝ) + 1)
      linarith
    · change a + ((T : ℝ) - a) / ((n : ℝ) + 1) ≤ (T : ℝ)
      linarith
  have ht : Tendsto q atTop (𝓝[>] a) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Eventually.of_forall fun n => (hq n).1⟩
    simpa only [q, mul_zero, add_zero, mul_one_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (T : ℝ) - a) atTop (𝓝 ((T : ℝ) - a))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hL := (hW.tendsto_cylindricalIntegration_truncatedInputFrom ha haT hSmooth hF).comp ht
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hcut (n : ℕ) :=
    hW.ae_inner_noisePathIntegral_eq_truncatedInputFrom ha haT hSmooth hF (hq n)
  refine ⟨q ∘ k, fun n => hq (k n), ht.comp hk.tendsto_atTop, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hcut] with ω hω he
  exact hω.congr fun n => (he (k n)).symm

/-- A single deterministic sequence of positive cutoff times gives almost
sure convergence of the corresponding frozen path integrals. -/
theorem IsCylindricalWiener.exists_seq_ae_inner_noisePathIntegral_tendsto
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioc (0 : ℝ) (T : ℝ)) ∧ Tendsto r atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => inner ℝ (stdOrthonormalBasis ℝ Y j)
        (noisePathIntegral (W ω) K (r n) T)) atTop
        (𝓝 (hW.cylindricalIntegration (cylindricalKernelInitialInput hT hSmooth hF) ω)) :=
  hW.exists_seq_ae_inner_noisePathIntegral_tendsto_from (a := 0) le_rfl
    (NNReal.coe_pos.mpr hT) hSmooth hF

/-- Internal conditional identification: any almost-sure full right limit
at `a` of the frozen path integrals agrees with the `L²(P)` limit. -/
theorem IsCylindricalWiener.ae_eq_inputFrom_of_pathwise_tendsto
    (hW : IsCylindricalWiener 𝓕 P W) (ha : 0 ≤ a) (haT : a < (T : ℝ))
    (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : MemLp (cylindricalKernelRowOn K j a T) 2 volume) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => inner ℝ (stdOrthonormalBasis ℝ Y j)
      (noisePathIntegral (W ω) K r T)) (𝓝[>] a) (𝓝 (L ω))) :
    L =ᵐ[P] (hW.cylindricalIntegration (cylindricalKernelInputFrom ha haT hSmooth hF) :
      Ω → ℝ) := by
  obtain ⟨r, _, ht, hseq⟩ :=
    hW.exists_seq_ae_inner_noisePathIntegral_tendsto_from ha haT hSmooth hF
  filter_upwards [hL, hseq] with ω hω hω'
  exact tendsto_nhds_unique (hω.comp ht) hω'

/-- Any almost-sure full right limit of the frozen path integrals agrees
with the `L²(P)` limit. -/
theorem IsCylindricalWiener.ae_eq_initialInput_of_pathwise_tendsto
    (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T)
    (hSmooth : KernelSmoothOnPositiveTails K T)
    (hF : MemLp (cylindricalKernelRowOn K j 0 T) 2 volume) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => inner ℝ (stdOrthonormalBasis ℝ Y j)
      (noisePathIntegral (W ω) K r T)) (𝓝[>] (0 : ℝ)) (𝓝 (L ω))) :
    L =ᵐ[P] (hW.cylindricalIntegration (cylindricalKernelInitialInput hT hSmooth hF) : Ω → ℝ) :=
  hW.ae_eq_inputFrom_of_pathwise_tendsto (a := 0) le_rfl (NNReal.coe_pos.mpr hT) hSmooth hF hL

end Wiener

/-- Endpoint convergence at `a` and integrability of the paired time
derivative on `(a,t]` give a full right limit at `a` of the frozen path
integral for a fixed path. -/
theorem tendsto_noisePathIntegral_at_lower_of_integrable_derivative
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → Y →L[ℝ] Y) {a t : ℝ} (ht : a < t)
    {L : Y} (hL : Tendsto (fun r => pairKernel (w r) (K r)) (𝓝[>] a) (𝓝 L))
    (hD : IntegrableOn (fun s => pairKernel (w s) (torusTimeDeriv K s)) (Ioc a t) volume) :
    Tendsto (fun r => noisePathIntegral w K r t) (𝓝[>] a)
      (𝓝 (pairKernel (w t) (K t) - L -
        ∫ s in a..t, pairKernel (w s) (torusTimeDeriv K s))) := by
  let d (s : ℝ) := pairKernel (w s) (torusTimeDeriv K s)
  have hI : IntervalIntegrable d volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 hD
  have hc : ContinuousOn (fun r => ∫ s in t..r, d s) (Icc a t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hI right_mem_uIcc
    rwa [uIcc_of_le ht.le] at h
  have hsmall : (𝓝[>] a) ≤ 𝓝[Icc a t] a := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    exact Ioc_subset_Icc_self hr
  have hp : Tendsto (fun r => ∫ s in t..r, d s) (𝓝[>] a) (𝓝 (∫ s in t..a, d s)) :=
    (hc a ⟨le_rfl, ht.le⟩).mono_left hsmall
  have hd : Tendsto (fun r => ∫ s in r..t, d s) (𝓝[>] a) (𝓝 (∫ s in a..t, d s)) := by
    simpa only [← intervalIntegral.integral_symm] using hp.neg
  exact (tendsto_const_nhds.sub hL).sub hd

/-- Endpoint convergence and integrability of the paired time derivative
give a full right limit of the frozen path integral for a fixed path. -/
theorem tendsto_noisePathIntegral_at_zero_of_integrable_derivative
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → Y →L[ℝ] Y) {t : ℝ} (ht : 0 < t)
    {L : Y} (hL : Tendsto (fun r => pairKernel (w r) (K r)) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hD : IntegrableOn (fun s => pairKernel (w s) (torusTimeDeriv K s)) (Ioc 0 t) volume) :
    Tendsto (fun r => noisePathIntegral w K r t) (𝓝[>] (0 : ℝ))
      (𝓝 (pairKernel (w t) (K t) - L -
        ∫ s in (0 : ℝ)..t, pairKernel (w s) (torusTimeDeriv K s))) :=
  tendsto_noisePathIntegral_at_lower_of_integrable_derivative w K ht hL hD

end YangMillsGlobal
