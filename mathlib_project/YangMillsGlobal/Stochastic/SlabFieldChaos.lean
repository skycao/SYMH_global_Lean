/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # First chaos of a slab field

Internal helpers for issue #107, `Yang-Mills_Global.tex` §10.3, L13136–13261.
These connect the pathwise slab field to the first cylindrical chaos.
Under the W5 convention the results hold for every jointly measurable version.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section SlabFieldChaos

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

private theorem volume_slab_lt_top (a t : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc a t) < ∞ := by
  rw [show (Prod.fst ⁻¹' Ioc a t : Set (ℝ × Torus2)) = Ioc a t ×ˢ univ by ext; simp,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem norm_slabFieldRow_le {K : ℝ → Torus2 → Y →L[ℝ] Y}
    {a t : ℝ} {C : ℝ} (hC : ∀ s ∈ Ioc a t, ∀ y, ‖K s y‖ ≤ C)
    (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    ‖cylindricalKernelRowOn K j a t z‖ ≤ (Prod.fst ⁻¹' Ioc a t).indicator (fun _ => C) z := by
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc a t
  · rw [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hz,
      cylindricalKernelRow_eq_adjoint]
    refine ((K z.1 z.2).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
    exact hC z.1 hz z.2
  · simp only [cylindricalKernelRowOn, indicator_of_notMem hz, norm_zero, le_refl]

/-- Internal. Bounded measurable slab rows are continuous in the field point in `L²`
when the kernel is continuous in that point at each point of the slab. -/
theorem tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_measurable
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {σ : ℝ} {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a σ, ∀ y, Continuous fun x => K x s y)
    (j : Fin (Module.finrank ℝ Y))
    (hrow : ∀ x, AEStronglyMeasurable (cylindricalKernelRowOn (K x) j a σ) volume)
    (x₀ : Torus2) :
    Tendsto (fun x => eLpNorm (cylindricalKernelRowOn (K x) j a σ -
      cylindricalKernelRowOn (K x₀) j a σ) 2 volume) (𝓝 x₀) (𝓝 0) := by
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let R (x : Torus2) := cylindricalKernelRowOn (K x) j a σ
  let B := D.indicator (fun _ => (ENNReal.ofReal (2 * max C 0)) ^ (2 : ℝ))
  have hm (x : Torus2) : AEStronglyMeasurable (R x - R x₀) μ :=
    (hrow x).sub (hrow x₀)
  have hR (z : ℝ × Torus2) : Continuous fun x => R x z := by
    by_cases hz : z ∈ D
    · simpa only [R, cylindricalKernelRowOn, indicator_of_mem (show
        z ∈ Prod.fst ⁻¹' Ioc a σ from hz), cylindricalKernelRow_eq_adjoint,
        Function.comp_def]
        using (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
          (hcont z.1 hz z.2)).clm_apply (continuous_const (y := stdOrthonormalBasis ℝ Y j)))
    · simpa only [R, cylindricalKernelRowOn, indicator_of_notMem (show
        z ∉ Prod.fst ⁻¹' Ioc a σ from hz)] using
        (continuous_const : Continuous fun _ : Torus2 => (0 : Y))
  have hlim : Tendsto (fun x => ∫⁻ z, ‖(R x - R x₀) z‖ₑ ^ (2 : ℝ) ∂μ) (𝓝 x₀) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' B
    · exact Eventually.of_forall fun x => (hm x).enorm.pow_const _
    · refine Eventually.of_forall fun x => ae_of_all _ fun z => ?_
      by_cases hz : z ∈ D
      · change ‖(R x - R x₀) z‖ₑ ^ (2 : ℝ) ≤ D.indicator _ z
        rw [indicator_of_mem hz, Pi.sub_apply]
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have h₁ := norm_slabFieldRow_le (hC x) j z
        have h₂ := norm_slabFieldRow_le (hC x₀) j z
        rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc a σ from hz)] at h₁ h₂
        exact (norm_sub_le _ _).trans (by linarith [le_max_left C 0])
      · have hz' : z ∉ Prod.fst ⁻¹' Ioc a σ := hz
        simp only [B, R, cylindricalKernelRowOn, Pi.sub_apply, indicator_of_notMem hz,
          indicator_of_notMem hz', sub_zero, enorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), le_refl]
    · dsimp only [B]
      rw [lintegral_indicator_const hD]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top).ne (volume_slab_lt_top a σ).ne
    · refine ae_of_all _ fun z => ?_
      simpa only [Function.comp_def, Pi.sub_apply, sub_self, enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          (((hR z).sub (continuous_const (y := R x₀ z))).enorm)).tendsto x₀
  change Tendsto (fun x => eLpNorm (R x - R x₀) 2 μ) (𝓝 x₀) (𝓝 0)
  have hnorm (x : Torus2) := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) (hm x)
  simp_rw [hnorm, ENNReal.toReal_ofNat]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    using ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim

/-- Internal (L12450–12459 and L13146–13261, `L²`-continuity of the rows of the field in the
field point). Let `K_x` be smooth on the tails of `(a, σ]` and bounded there uniformly in `x`, and
let `x ↦ K_x(s, y)` be continuous for each `(s, y)` in the slab. Then for each `x₀` the row
`cylindricalKernelRowOn K_x j a σ` tends to the row of `K_{x₀}` in `L²((a, σ] × 𝕋²)` as `x → x₀`.
Proof by dominated convergence (`tendsto_eLpNorm_of_dominated`-type, or
`tendsto_Lp_finite_of_tendsto_ae`): the rows converge pointwise on the slab
(`cylindricalKernelRow` is a finite sum of continuous coordinates), they are dominated by
`2 · dim Y · C` times the slab indicator, and the slab has finite measure. Row measurability is
as in `memLp_cylindricalKernelRowOn_of_norm_le`. -/
theorem tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_continuous
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {σ : ℝ≥0}
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y)
    (j : Fin (Module.finrank ℝ Y)) (x₀ : Torus2) :
    Tendsto (fun x => eLpNorm (cylindricalKernelRowOn (K x) j a σ -
      cylindricalKernelRowOn (K x₀) j a σ) 2 volume) (𝓝 x₀) (𝓝 0) := by
  exact tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_measurable hC hcont j
    (fun x =>
      (memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hC x) j).aestronglyMeasurable) x₀

/-- Internal. The deterministic rows of a slab field depend continuously on the field point
as elements of the closed cylindrical integration domain. -/
theorem continuous_cylindricalKernelInputFrom_slabField
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {σ : ℝ≥0}
    (ha : 0 ≤ a) (haσ : a < (σ : ℝ)) (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ)
    {C : ℝ} (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y)
    (j : Fin (Module.finrank ℝ Y))
    (hF : ∀ x, MemLp (cylindricalKernelRowOn (K x) j a σ) 2 volume) :
    Continuous (fun x => cylindricalKernelInputFrom ha haσ (hSmooth x) (hF x)) := by
  let μ : Measure (ℝ × Torus2) := volume
  let R (x : Torus2) := cylindricalKernelRowOn (K x) j a σ
  let f (x : Torus2) : Lp Y 2 μ := (hF x).toLp (R x)
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro x₀
  change Tendsto f (𝓝 x₀) (𝓝 (f x₀))
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' R hF (R x₀) (hF x₀)).2
    (tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_continuous hSmooth hC hcont j x₀)

/-- Internal (L12450–12459, Q1; W5 decision: versions of the field agree). Two
`(x, ω)`-a.e.-strongly measurable maps that are both, at every `x`, the a.s. pathwise limit
`r ↓ a` of the frozen `∫_r^σ K_x ξ` agree `vol ⊗ P`-a.e. For each `x`, limits along
`𝓝[>] a` (which is `NeBot`) are unique, so `U(x, ·) = U'(x, ·)` a.s. Then pass to strongly
measurable modifications and apply Tonelli to the indicator of `{U ≠ U'}`
(`Measure.prod_apply`, `ae_ae_of_ae_prod`). -/
theorem ae_eq_of_pathwise_tendsto_slabField {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} {U U' : Torus2 × Ω → Y}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hU' : AEStronglyMeasurable U' ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))))
    (hlim' : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U' (x, ω)))) :
    U =ᵐ[(volume : Measure Torus2).prod P] U' := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hsection (x : Torus2) : (fun ω => U (x, ω)) =ᵐ[P] fun ω => U' (x, ω) := by
    filter_upwards [hlim x, hlim' x] with ω hω hω'
    exact tendsto_nhds_unique hω hω'
  have hmk : hU.mk U =ᵐ[(volume : Measure Torus2).prod P] hU'.mk U' := by
    apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hU.stronglyMeasurable_mk.measurable
      hU'.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hU.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hU'.ae_eq_mk] with x hx hx'
    filter_upwards [hx, hx', hsection x] with ω h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans h₂)
  exact hU.ae_eq_mk.trans (hmk.trans hU'.ae_eq_mk.symm)

/-- Internal (L12450–12459, Q1; W5 decision: a jointly measurable version exists). Under the
hypotheses of `tendsto_eLpNorm_sub_cylindricalKernelRowOn_of_continuous`, there is a strongly
measurable `U : 𝕋² × Ω → Y` that is, at every `x`, the a.s. pathwise limit `r ↓ a` of
`∫_r^σ K_x ξ`. Route: `L²`-continuity of the rows into `cylindricalIntervalClosure Y` (previous
lemma, membership by `cylindricalKernelInputFromLp_mem_closure`), then
`IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_family_of_continuous` on the
compact `𝕋²` (with `borel Y` locally), then at each `x`
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_of_norm_le_from` and
`IsCylindricalWiener.ae_eq_vectorIntegralFrom_of_pathwise_tendsto`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y) :
    ∃ U : Torus2 × Ω → Y, StronglyMeasurable U ∧ ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let hF (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hC x) j
  let F (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelInputFrom ha haσ (hSmooth x) (hF x j)
  obtain ⟨U, hU, hRep⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F
      (fun j => continuous_cylindricalKernelInputFrom_slabField ha haσ hSmooth hC hcont j
        (fun x => hF x j))
  refine ⟨U, hU.stronglyMeasurable, fun x => ?_⟩
  obtain ⟨L, hL⟩ := hW.exists_ae_tendsto_noisePathIntegral_of_norm_le_from ha haσ (hSmooth x) (hC x)
  have hEq := hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth x) (hF x) hL
  filter_upwards [hL, hEq, hRep x] with ω hω hωEq hωRep
  change L ω = hW.cylindricalVectorIntegral (F x) ω at hωEq
  change U (x, ω) = hW.cylindricalVectorIntegral (F x) ω at hωRep
  rwa [hωRep, ← hωEq]

/-- Internal. A map on the torus times a measurable space is jointly measurable if
it is continuous in the torus variable and measurable in the other variable. -/
theorem measurable_uncurry_of_measurable_of_continuous_torus
    {S E : Type*} [MeasurableSpace S] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {J : Torus2 → S → E}
    (hz : ∀ x, Measurable (J x)) (hx : ∀ z, Continuous fun x => J x z) :
    Measurable (Function.uncurry J) := by
  let d := TopologicalSpace.denseSeq Torus2
  let F (n : ℕ) (p : Torus2 × S) := J (SimpleFunc.nearestPt d n p.1) p.2
  change Measurable (fun p : Torus2 × S => J p.1 p.2)
  refine measurable_of_tendsto_metrizable (f := F) (fun n => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · have hm : Measurable fun p : ℕ × S => J (d p.1) p.2 :=
      measurable_from_prod_countable_right (fun k => hz (d k))
    exact hm.comp (((SimpleFunc.nearestPtInd d n).measurable.comp measurable_fst).prodMk
      measurable_snd)
  · exact (hx p.2).continuousAt.tendsto.comp
      (SimpleFunc.tendsto_nearestPt ((TopologicalSpace.denseRange_denseSeq Torus2) p.1))

omit [FiniteDimensional ℝ Y] in
/-- Internal. A slab kernel, extended by zero off its time slab, is jointly measurable
in the field point and the integration variables. -/
theorem measurable_indicator_slabFieldKernel
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {σ : ℝ≥0}
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y) :
    @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a (σ : ℝ)).indicator (fun z => K p.1 z.1 z.2) p.2) := by
  classical
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a (σ : ℝ)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let J (x : Torus2) := D.indicator (fun z => K x z.1 z.2)
  have hz (x : Torus2) : Measurable (J x) := by
    have hc : ContinuousOn (fun z : ℝ × Torus2 => K x z.1 z.2) D := by
      intro z hz
      obtain ⟨V, hV, htail, hLift⟩ := hSmooth x z.1 hz
      have hπ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
        IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
      have hV' : ContinuousOn (fun p : ℝ × Torus2 => K x p.1 p.2) (V ×ˢ univ) := by
        apply continuousOn_iff_continuous_domRestrict.2
        apply (hπ.restrictPreimage (V ×ˢ univ)).continuous_comp_iff.1
        exact continuousOn_iff_continuous_domRestrict.1 hLift.continuousOn
      exact (hV'.continuousAt ((hV.prod isOpen_univ).mem_nhds
        ⟨htail ⟨le_rfl, hz.2⟩, mem_univ _⟩)).continuousWithinAt
    exact hc.measurable_piecewise continuousOn_const hD
  have hx (z : ℝ × Torus2) : Continuous fun x => J x z := by
    by_cases h : z ∈ D
    · simpa only [J, indicator_of_mem h] using hcont z.1 h z.2
    · simpa only [J, indicator_of_notMem h] using
        (continuous_const : Continuous fun _ : Torus2 => (0 : Y →L[ℝ] Y))
  exact measurable_uncurry_of_measurable_of_continuous_torus hz hx

/-- Internal. Every jointly a.e.-strongly measurable pathwise slab version is square-integrable
for the product of spatial volume and the Wiener probability measure. -/
theorem IsCylindricalWiener.memLp_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω)))) :
    MemLp U 2 ((volume : Measure Torus2).prod P) := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a (σ : ℝ)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let μ := (volume : Measure (ℝ × Torus2)).restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_slab_lt_top a σ).ne
  let hF (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hC x) j
  let F (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelInputFrom ha haσ (hSmooth x) (hF x j)
  have hEq (x : Torus2) : (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x) :=
    hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth x) (hF x) (hlim x)
  have hInt (x : Torus2) : Integrable (fun ω => ‖U (x, ω)‖ ^ 2) P := by
    have hm := (hW.memLp_cylindricalVectorIntegral (F x)).ae_eq (hEq x).symm
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hm : AEStronglyMeasurable (fun p => ‖U p‖ ^ 2) ((volume : Measure Torus2).prod P) :=
    hU.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm hU, integrable_prod_iff hm]
  refine ⟨ae_of_all _ hInt, ?_⟩
  apply Integrable.mono' (g := fun _ => ∫ _z, (Module.finrank ℝ Y : ℝ) * (max C 0) ^ 2 ∂μ)
    (integrable_const _) hm.norm.integral_prod_right'
  refine ae_of_all _ fun x => ?_
  simp only [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hMoment : (∫ ω, ‖U (x, ω)‖ ^ 2 ∂P) =
      ∫ ω, ‖hW.cylindricalVectorIntegral (F x) ω‖ ^ 2 ∂P :=
    integral_congr_ae ((hEq x).fun_comp (fun y => ‖y‖ ^ 2))
  rw [hMoment]
  rw [hW.integral_sq_norm_kernelVectorIntegral (K x) a σ (F x) (fun j => (hF x j).coeFn_toLp)]
  have hrow (j : Fin (Module.finrank ℝ Y)) :
      Integrable (fun z : ℝ × Torus2 => ‖(K x z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ^ 2)
        μ := by
    have hi := (memLp_two_iff_integrable_sq_norm (hF x j).aestronglyMeasurable).1 (hF x j)
    refine (hi.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem hD] with z hz
    change z ∈ Prod.fst ⁻¹' Ioc a (σ : ℝ) at hz
    rw [cylindricalKernelRowOn, indicator_of_mem hz, cylindricalKernelRow_eq_adjoint]
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => hrow j)) (integrable_const _)
  filter_upwards [ae_restrict_mem hD] with z hz
  calc
    _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), (max C 0) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hb := norm_slabFieldRow_le (hC x) j z
      change z ∈ Prod.fst ⁻¹' Ioc a (σ : ℝ) at hz
      rw [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hz,
        cylindricalKernelRow_eq_adjoint] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) (hb.trans (le_max_left _ _)) _
    _ = _ := by simp

private theorem norm_sq_integral_eq_slabFieldKernel
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Torus2 → E} (hf : Integrable f)
    {B : Torus2 → Z → Y} (hB : StronglyMeasurable (Function.uncurry B))
    {d : Torus2 → ℝ} (hd : Integrable d) (hd₀ : ∀ x, 0 ≤ d x)
    (hbd : ∀ x z, ‖B x z‖ ≤ d x)
    (hinner : ∀ x y, inner ℝ (f x) (f y) = ∫ z, inner ℝ (B x z) (B y z) ∂μ) :
    (∀ z, Integrable (fun x => B x z)) ∧ Integrable (fun z => ‖∫ x, B x z‖ ^ 2) μ ∧
      ‖∫ x, f x‖ ^ 2 = ∫ z, ‖∫ x, B x z‖ ^ 2 ∂μ := by
  let Q (z : Z) := ∫ x, B x z
  have hcol (z : Z) : Integrable (fun x => B x z) :=
    hd.mono' (hB.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => hbd x z)
  have hQ : StronglyMeasurable Q := hB.integral_prod_left'
  have hQbd (z : Z) : ‖Q z‖ ≤ ∫ x, d x :=
    norm_integral_le_of_norm_le hd (ae_of_all _ fun x => hbd x z)
  have hInt (x : Torus2) :
      Integrable (fun p : Torus2 × Z => inner ℝ (B x p.2) (B p.1 p.2)) (volume.prod μ) := by
    have hm : StronglyMeasurable (fun p : Torus2 × Z => B x p.2) :=
      hB.comp_measurable (measurable_const.prodMk measurable_snd)
    apply (hd.mul_prod (μ := volume) (ν := μ) (integrable_const (d x))).mono'
      (hm.inner hB).aestronglyMeasurable
    exact ae_of_all _ fun p => (abs_real_inner_le_norm _ _).trans
      (mul_comm ‖B x p.2‖ ‖B p.1 p.2‖ ▸
        mul_le_mul (hbd p.1 p.2) (hbd x p.2) (norm_nonneg _) (hd₀ _))
  have hIntQ :
      Integrable (fun p : Torus2 × Z => inner ℝ (B p.1 p.2) (Q p.2)) (volume.prod μ) := by
    apply (hd.mul_prod (μ := volume) (ν := μ) (integrable_const (∫ x, d x))).mono'
      (hB.inner (hQ.comp_measurable measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun p => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hbd p.1 p.2) (hQbd p.2) (norm_nonneg _) (hd₀ _))
  refine ⟨hcol, (integrable_const ((∫ x, d x) ^ 2)).mono'
    (hQ.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_), ?_⟩
  · change ‖‖Q z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQbd z) _
  calc
    ‖∫ x, f x‖ ^ 2 = ∫ x, ∫ y, inner ℝ (f x) (f y) := by
      rw [← real_inner_self_eq_norm_sq, ← integral_inner hf]
      exact integral_congr_ae (ae_of_all _ fun x => by
        exact (real_inner_comm _ _).trans (integral_inner hf (f x)).symm)
    _ = ∫ x, ∫ z, inner ℝ (B x z) (Q z) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [hinner]
        rw [integral_integral_swap (hInt x)]
        exact integral_congr_ae (ae_of_all _ fun z => integral_inner (hcol z) (B x z))
    _ = ∫ z, ‖Q z‖ ^ 2 ∂μ := by
      rw [integral_integral_swap hIntQ]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change (∫ x, inner ℝ (B x z) (Q z)) = ‖Q z‖ ^ 2
        calc
          _ = ∫ x, inner ℝ (Q z) (B x z) :=
            integral_congr_ae (ae_of_all _ fun x => real_inner_comm (Q z) (B x z))
          _ = _ := (integral_inner (hcol z) (Q z)).trans (real_inner_self_eq_norm_sq _)

private theorem integrable_cylindricalVectorTest_slabField
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous fun x => F x j) {G : Torus2 → Y} (hG : Integrable G) :
    Integrable (fun x => cylindricalVectorTest (F x) (innerSL ℝ (G x))) := by
  classical
  unfold cylindricalVectorTest
  refine integrable_finsetSum Finset.univ
    (f := fun j x => inner ℝ (G x) (stdOrthonormalBasis ℝ Y j) • F x j) ?_
  intro j _
  obtain ⟨M, hM⟩ := (isCompact_range (hF j).norm).bddAbove
  have hcoord : Integrable (fun x => inner ℝ (G x) (stdOrthonormalBasis ℝ Y j)) :=
    hG.inner_const _
  exact hcoord.smul_bdd M (hF j).aestronglyMeasurable (ae_of_all _ fun x =>
    hM (mem_range_self x))

private theorem ae_integral_inner_slabField_of_ae_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hrep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {G : Torus2 → Y} (hG : StronglyMeasurable G)
    (hInt : Integrable (fun x => cylindricalVectorTest (F x) (innerSL ℝ (G x)))) :
    ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω))) ∧
      (∫ x, inner ℝ (G x) (U (x, ω))) =
        hW.cylindricalIntegration (∫ x, cylindricalVectorTest (F x) (innerSL ℝ (G x))) ω := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let I := hW.cylindricalIntegration.toContinuousLinearMap
  let f (x : Torus2) := cylindricalVectorTest (F x) (innerSL ℝ (G x))
  let U' := hU.mk U
  let X (p : Torus2 × Ω) := inner ℝ (G p.1) (U' p)
  have hX : Measurable X :=
    ((hG.comp_measurable measurable_fst).inner hU.stronglyMeasurable_mk).measurable
  have hRep : ∀ᵐ x ∂(volume : Measure Torus2), (fun ω => X (x, ω)) =ᵐ[P] I (f x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hU.ae_eq_mk, hrep] with x hx hxrep
    filter_upwards [hx, hxrep, hW.ae_apply_cylindricalVectorIntegral (F x) (innerSL ℝ (G x))]
      with ω hω hωrep hωtest
    change U (x, ω) = U' (x, ω) at hω
    change inner ℝ (G x) (U' (x, ω)) = _
    rw [← hω, hωrep]
    exact hωtest
  obtain ⟨hProd, hEq⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint (I.integrable_comp hInt) hX hRep
  have : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  rw [I.integral_comp_comm hInt] at hEq
  have hSwap : MeasurePreserving Prod.swap (P.prod (volume : Measure Torus2)) (volume.prod P) :=
    Measure.measurePreserving_swap
  have hU' : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), U (x, ω) = U' (x, ω) :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hU.ae_eq_mk)
  filter_upwards [hProd.prod_left_ae, hEq, hU'] with ω h₁ h₂ h₃
  have hEqX : (fun x => inner ℝ (G x) (U (x, ω))) =ᵐ[volume] fun x => X (x, ω) :=
    h₃.mono fun _ h => congrArg (inner ℝ (G _)) h
  exact ⟨h₁.congr hEqX.symm, (integral_congr_ae hEqX).trans h₂⟩

private theorem ae_integral_inner_slabField_of_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hrep : ∀ x, (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {G : Torus2 → Y} (hG : StronglyMeasurable G)
    (hInt : Integrable (fun x => cylindricalVectorTest (F x) (innerSL ℝ (G x)))) :
    ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω))) ∧
      (∫ x, inner ℝ (G x) (U (x, ω))) =
        hW.cylindricalIntegration (∫ x, cylindricalVectorTest (F x) (innerSL ℝ (G x))) ω :=
  ae_integral_inner_slabField_of_ae_rows hW F hU (ae_of_all _ hrep) hG hInt

private theorem norm_sq_integral_cylindricalVectorTest_slabField
    {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hJoint : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K p.1 z.1 z.2) p.2))
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j a σ)
    {G : Torus2 → Y} (hG : StronglyMeasurable G) (hGInt : Integrable G)
    (hf : Integrable (fun x => cylindricalVectorTest (F x) (innerSL ℝ (G x))))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    IntegrableOn (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2)
      (Prod.fst ⁻¹' Ioc a σ) ∧
    ‖∫ x, cylindricalVectorTest (F x) (innerSL ℝ (G x))‖ ^ 2 =
      ∫ z in Prod.fst ⁻¹' Ioc a σ,
        ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2 := by
  let ν : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let μ := ν.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_slab_lt_top a σ).ne
  let S := cylindricalIntervalClosure Y
  let : CompleteSpace S :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  let f (x : Torus2) := cylindricalVectorTest (F x) (innerSL ℝ (G x))
  let J (x : Torus2) := D.indicator (fun z => K x z.1 z.2)
  let B (x : Torus2) (z : ℝ × Torus2) := (J x z).adjoint (G x)
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  have hJ : Measurable (Function.uncurry J) := hJoint
  have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1.adjoint p.2) :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp continuous_fst).clm_apply
      continuous_snd)
  have hB : StronglyMeasurable (Function.uncurry B) :=
    hEval.comp_stronglyMeasurable
      (hJ.stronglyMeasurable.prodMk (hG.comp_measurable measurable_fst))
  have hBOn (x : Torus2) (z : ℝ × Torus2) (hz : z ∈ D) :
      B x z = (K x z.1 z.2).adjoint (G x) := by
    dsimp only [B, J]
    rw [indicator_of_mem hz]
  have hBOff (x : Torus2) (z : ℝ × Torus2) (hz : z ∉ D) : B x z = 0 := by
    simp only [B, J, indicator_of_notMem hz, map_zero, zero_apply]
  have hBbd (x : Torus2) (z : ℝ × Torus2) : ‖B x z‖ ≤ max C 0 * ‖G x‖ := by
    by_cases hz : z ∈ D
    · rw [hBOn x z hz]
      refine ((K x z.1 z.2).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_right ((hC x z.1 hz z.2).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [hBOff x z hz, norm_zero]
      positivity
  have hRep (x : Torus2) : (f x : Lp Y 2 ν) =ᵐ[ν] B x := by
    refine (ae_cylindricalVectorTest_eq_adjoint (K x) a σ (F x) (G x) (hF x)).trans ?_
    refine ae_of_all _ fun z => ?_
    change D.indicator _ z = B x z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz, hBOn x z hz]
    · rw [indicator_of_notMem hz, hBOff x z hz]
  have hInner (x y : Torus2) :
      inner ℝ (f x : Lp Y 2 ν) (f y : Lp Y 2 ν) = ∫ z, inner ℝ (B x z) (B y z) ∂μ := by
    rw [L2.inner_def, ← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hRep x, hRep y] with z hx hy
    rw [hx, hy]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hBOff x z hz, inner_zero_left]
  obtain ⟨hCol, hSq, hNorm⟩ :=
    norm_sq_integral_eq_slabFieldKernel (μ := μ) (S.subtypeL.integrable_comp hf) hB
      (hGInt.norm.const_mul (max C 0)) (fun x => mul_nonneg (le_max_right _ _) (norm_nonneg _))
      hBbd hInner
  have hBasis : (fun z => ‖∫ x, B x z‖ ^ 2) =ᵐ[μ]
      (fun z => ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2) := by
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [← e.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    calc
      inner ℝ (∫ x, B x z) (e i) = ∫ x, inner ℝ (B x z) (e i) := by
        rw [real_inner_comm, ← integral_inner (hCol z)]
        exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
      _ = _ := integral_congr_ae (ae_of_all _ fun x => by
        change inner ℝ (B x z) (e i) = _
        rw [hBOn x z hz, ContinuousLinearMap.adjoint_inner_left])
  refine ⟨hSq.congr hBasis, ?_⟩
  change ‖S.subtypeL (∫ x, f x)‖ ^ 2 = _
  rw [← S.subtypeL.integral_comp_comm hf, hNorm]
  exact integral_congr_ae hBasis

/-- Internal. The spatial pairing of a jointly measurable field represented by continuous
cylindrical rows is the scalar cylindrical integral of the spatially integrated test row.
Its variance is the squared kernel pairing integrated on the slab. -/
theorem IsCylindricalWiener.exists_cylindricalIntegration_ae_eq_integral_inner_slabField_of_rows
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K x s y‖ ≤ C)
    (hJoint : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K p.1 z.1 z.2) p.2))
    (F : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hFc : ∀ j, Continuous fun x => F x j)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j a σ)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hUrep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {G : Torus2 → Y} (hG : MemLp G 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    (∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω)))) ∧
      IntegrableOn (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2)
        (Prod.fst ⁻¹' Ioc a σ) ∧
      ∃ h : cylindricalIntervalClosure Y,
        (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) =ᵐ[P] (hW.cylindricalIntegration h : Ω → ℝ) ∧
        ‖h‖ ^ 2 = ∫ z in Prod.fst ⁻¹' Ioc a σ,
          ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2 := by
  let G' := hG.aestronglyMeasurable.mk G
  have hG' : StronglyMeasurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hGG' : G =ᵐ[volume] G' := hG.aestronglyMeasurable.ae_eq_mk
  have hGa : Integrable G' := (hG.integrable (by norm_num)).congr hGG'
  have hInt := integrable_cylindricalVectorTest_slabField F hFc hGa
  let h := ∫ x, cylindricalVectorTest (F x) (innerSL ℝ (G' x))
  have hId := ae_integral_inner_slabField_of_ae_rows hW F hU hUrep hG' hInt
  have hPath : ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω))) ∧
      (∫ x, inner ℝ (G x) (U (x, ω))) = hW.cylindricalIntegration h ω := by
    filter_upwards [hId] with ω hω
    have hPair : (fun x => inner ℝ (G x) (U (x, ω))) =ᵐ[volume]
        fun x => inner ℝ (G' x) (U (x, ω)) :=
      hGG'.mono fun _ hx => congrArg (fun v => inner ℝ v (U (_, ω))) hx
    exact ⟨hω.1.congr hPair.symm, (integral_congr_ae hPair).trans hω.2⟩
  obtain ⟨hKn, hNorm⟩ := norm_sq_integral_cylindricalVectorTest_slabField
    hC hJoint F hF hG' hGa hInt e
  have hKernel (z : ℝ × Torus2) :
      (∑ i, (∫ x, inner ℝ (G' x) (K x z.1 z.2 (e i))) ^ 2) =
        ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact integral_congr_ae (hGG'.symm.mono fun _ hx =>
      congrArg (fun v => inner ℝ v (K _ z.1 z.2 (e i))) hx)
  exact ⟨hPath.mono fun _ hω => hω.1, hKn.congr (ae_of_all _ hKernel),
    h, hPath.mono (fun _ hω => hω.2), hNorm.trans (integral_congr_ae (ae_of_all _ hKernel))⟩

/-- Internal (L13146–13156 and L13169–13181, first chaos: the spatial pairing of the field is a
cylindrical integral). For every version `U` of the field and `G ∈ L²(𝕋²; Y)`, for a.e. `ω` the
map `x ↦ ⟨G(x), U(x, ω)⟩` is integrable, and `∫_x ⟨G, U(·, ω)⟩ = I(h)(ω)` a.s. with
`h(s, y) = ∫_x K_x(s, y)^* G(x) dx` on the slab, so
`‖h‖² = ∫∫_{(a,σ] × 𝕋²} Σ_i (∫_x ⟨G(x), K_x(s, y) e_i⟩ dx)²` (integrable). Route: at each `x`,
`U(x, ·) = Σ_j I(row_j(x)) e_j` a.s. (`ae_eq_vectorIntegralFrom_of_pathwise_tendsto`); the
`L²(P)`-valued `x ↦ Σ_j ⟨G(x), e_j⟩ I(row_j(x))` is Bochner integrable (continuous rows, `G ∈ L¹`);
the real-valued `integrable_and_ae_integral_eq_integral_Lp_two_of_joint` (it needs `Measurable X`:
use `mk` versions of `U` and `G`) identifies the pathwise `x`-integral, and `I` commutes with the
Bochner integral (`ContinuousLinearMap.integral_comp_comm`). Compute the norm by the scalar
double-integral route, not a `Y`-valued ω-Fubini (which does not exist): `integral_inner` twice,
then the scalar `integral_integral_swap`; joint measurability of `(x, z) ↦ K_x(z)` by
Carathéodory (continuous in `x`, continuous in `z` on the slab). Parseval in `e`. -/
theorem IsCylindricalWiener.exists_cylindricalIntegration_ae_eq_integral_inner_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))))
    {G : Torus2 → Y} (hG : MemLp G 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    (∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω)))) ∧
      IntegrableOn (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2)
        (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ∧
      ∃ h : cylindricalIntervalClosure Y,
        (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) =ᵐ[P] (hW.cylindricalIntegration h : Ω → ℝ) ∧
        ‖h‖ ^ 2 = ∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
          ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2 := by
  let hF (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth x) (hC x) j
  let F (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelInputFrom ha haσ (hSmooth x) (hF x j)
  have hFc (j : Fin (Module.finrank ℝ Y)) : Continuous fun x => F x j :=
    continuous_cylindricalKernelInputFrom_slabField ha haσ hSmooth hC hcont j (fun x => hF x j)
  have hUrep (x : Torus2) : (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x) :=
    hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth x) (hF x) (hlim x)
  exact hW.exists_cylindricalIntegration_ae_eq_integral_inner_slabField_of_rows
    hC (measurable_indicator_slabFieldKernel hSmooth hcont) F hFc
    (fun x j => (hF x j).coeFn_toLp) hU (ae_of_all _ hUrep) hG e

/-- Internal (L13146–13148 and L13169–13171, "by Gaussian hypercontractivity", first chaos). In
the setting of the previous lemma, for `p ≥ 2` the spatial pairing `X = ∫_x ⟨G, U(·, ω)⟩` is in
`L^p(P)` and `‖X‖_{L^p} ≤ √(p + 2) (∫∫_{(a,σ] × 𝕋²} Σ_i (∫_x ⟨G, K_x e_i⟩)²)^{1/2}`. Route: the
previous lemma, `eLpNorm_congr_ae`, and
`IsCylindricalWiener.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two` with `g = 0`. -/
theorem IsCylindricalWiener.eLpNorm_integral_inner_slabField_le
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))))
    {G : Torus2 → Y} (hG : MemLp G 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => ∫ x, inner ℝ (G x) (U (x, ω))) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) * Real.sqrt (∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
          ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2)) := by
  obtain ⟨_, _, h, hEq, hNorm⟩ :=
    hW.exists_cylindricalIntegration_ae_eq_integral_inner_slabField
      ha haσ hSmooth hC hcont hU hlim hG e
  have hn := hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two h 0 hp
  have hZero : (hW.cylindricalIntegration (0 : cylindricalIntervalClosure Y) : Ω → ℝ) =ᵐ[P] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  have hSub : (fun ω => hW.cylindricalIntegration h ω - hW.cylindricalIntegration 0 ω) =ᵐ[P]
      (hW.cylindricalIntegration h : Ω → ℝ) := by
    filter_upwards [hZero] with ω hω₀
    rw [hω₀, Pi.zero_apply, sub_zero]
  rw [eLpNorm_congr_ae hSub, sub_zero] at hn
  have hSqrt : Real.sqrt (∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
      ∑ i, (∫ x, inner ℝ (G x) (K x z.1 z.2 (e i))) ^ 2) = ‖h‖ := by
    rw [← hNorm, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · rw [memLp_iff, eLpNorm_congr_ae hEq]
    exact hn.trans_lt ENNReal.ofReal_lt_top
  · rwa [eLpNorm_congr_ae hEq, hSqrt]

end SlabFieldChaos

section SlabFieldSemigroup

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- Internal (L11643–11647 and L12433–12434, the semigroup acting on a slab field on the same
Wiener process; stochastic Fubini against an operator weight). Let `U` be any version of the
slab field of `K_z` (W5), `G : 𝕋² → End(Y)` continuous, and `J` a kernel smooth on the tails of
`(a, σ]` with `J(s, y) = ∫_z G(z) K_z(s, y) dz` there. If `V` is the a.s. pathwise field of `J`,
then a.s. `z ↦ G(z) U(z, ω)` is integrable and `∫_z G(z) U(z, ω) dz = V(ω)`. Route: coordinatewise,
`⟨e_i, ∫_z G U⟩ = ∫_z ⟨G(z)^* e_i, U(z, ω)⟩`;
`IsCylindricalWiener.exists_cylindricalIntegration_ae_eq_integral_inner_slabField` with the
continuous test `G(·)^* e_i` gives `I(h_i)`, and `h_i = row_i(J)` a.e. on the slab by `hJ`
(`ContinuousLinearMap.adjoint` of the Bochner integral). On the other side
`IsCylindricalWiener.ae_eq_vectorIntegralFrom_of_pathwise_tendsto` for `J` (rows in `L²`: `‖J‖`
is bounded by `sup ‖G‖ · C · vol 𝕋²` through `hJ`) gives `⟨e_i, V⟩ = I(row_i J)` a.s.
The proof uses `ae_integral_inner_slabField_of_rows` to identify the test as a Bochner integral
in the closed cylindrical step space and then compares its representative to the row of `J`. -/
theorem IsCylindricalWiener.ae_integral_clm_slabField_eq
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ z, KernelSmoothOnTailsFrom (K z) a σ) {C : ℝ}
    (hC : ∀ z, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K z s y‖ ≤ C)
    (hcont : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun z => K z s y)
    {U : Torus2 × Ω → Y} (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ z, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K z) r σ) (𝓝[>] a) (𝓝 (U (z, ω))))
    {G : Torus2 → Y →L[ℝ] Y} (hG : Continuous G) {J : ℝ → Torus2 → Y →L[ℝ] Y}
    (hJs : KernelSmoothOnTailsFrom J a σ)
    (hJ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, J s y = ∫ z, (G z).comp (K z s y))
    {V : Ω → Y}
    (hV : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r σ) (𝓝[>] a) (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Integrable (fun z => G z (U (z, ω))) ∧ ∫ z, G z (U (z, ω)) = V ω := by
  let Z := ℝ × Torus2
  let D : Set Z := Prod.fst ⁻¹' Ioc a (σ : ℝ)
  let μ : Measure Z := volume
  let η : Measure Torus2 := volume
  let e := stdOrthonormalBasis ℝ Y
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  let B := max M 0
  have hB₀ : 0 ≤ B := le_max_right _ _
  have hB (z : Torus2) : ‖G z‖ ≤ B := (hM z (mem_univ _)).trans (le_max_left _ _)
  have hInt (s : ℝ) (hs : s ∈ Ioc a (σ : ℝ)) (y : Torus2) :
      Integrable (fun z => (G z).comp (K z s y)) :=
    (hG.clm_comp (hcont s hs y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hJbd (s : ℝ) (hs : s ∈ Ioc a (σ : ℝ)) (y : Torus2) :
      ‖J s y‖ ≤ (B * max C 0) * η.real univ := by
    rw [hJ s hs y]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun z => ((G z).opNorm_comp_le _).trans
      (mul_le_mul (hB z) ((hC z s hs y).trans (le_max_left _ _)) (norm_nonneg _) hB₀)
  let hF (z : Torus2) (i : Fin (Module.finrank ℝ Y)) :=
    memLp_cylindricalKernelRowOn_of_norm_le (hSmooth z) (hC z) i
  let F (z : Torus2) (i : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelInputFrom ha haσ (hSmooth z) (hF z i)
  let hRow (i : Fin (Module.finrank ℝ Y)) := memLp_cylindricalKernelRowOn_of_norm_le hJs hJbd i
  let Row (i : Fin (Module.finrank ℝ Y)) := cylindricalKernelInputFrom ha haσ hJs (hRow i)
  have hFc (i : Fin (Module.finrank ℝ Y)) : Continuous fun z => F z i :=
    continuous_cylindricalKernelInputFrom_slabField ha haσ hSmooth hC hcont i (fun z => hF z i)
  have hUrep (z : Torus2) : (fun ω => U (z, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F z) :=
    hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth z) (hF z) (hlim z)
  have hVrep : V =ᵐ[P] hW.cylindricalVectorIntegral Row :=
    hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ hJs hRow hV
  have hWeighted : Integrable (fun p : Torus2 × Ω => G p.1 (U p)) (η.prod P) := by
    have hUi := (hW.memLp_slabField ha haσ hSmooth hC hU hlim).integrable (by norm_num)
    have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hm := (hG.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable.prodMk hU
    apply Integrable.mono' (hUi.norm.const_mul B) (hEval.comp_aestronglyMeasurable hm)
    exact ae_of_all _ fun p => ((G p.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB p.1) (norm_nonneg _))
  have hCoord (i : Fin (Module.finrank ℝ Y)) : ∀ᵐ ω ∂P,
      (∫ z, inner ℝ (e i) (G z (U (z, ω)))) = hW.cylindricalIntegration (Row i) ω := by
    let v (z : Torus2) := (G z).adjoint (e i)
    have hv : Continuous v :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hG).clm_apply continuous_const
    let f (z : Torus2) := cylindricalVectorTest (F z) (innerSL ℝ (v z))
    have hf : Integrable f := integrable_cylindricalVectorTest_slabField F hFc
      (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hId := ae_integral_inner_slabField_of_rows hW F hU hUrep hv.stronglyMeasurable hf
    let R (p : Torus2 × Z) := (D.indicator (fun w => K p.1 w.1 w.2) p.2).adjoint (v p.1)
    let : MeasurableSpace (Y →L[ℝ] Y) := borel _
    let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
    have hEval : Continuous (fun p : (Y →L[ℝ] Y) × Y => p.1.adjoint p.2) :=
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp continuous_fst).clm_apply
        continuous_snd)
    have hRm : StronglyMeasurable R := hEval.comp_stronglyMeasurable
      ((measurable_indicator_slabFieldKernel hSmooth hcont).stronglyMeasurable.prodMk
        (hv.stronglyMeasurable.comp_measurable measurable_fst))
    have hRoff (p : Torus2 × Z) (hp : p.2 ∉ D) : R p = 0 := by
      simp only [R, indicator_of_notMem hp, map_zero, zero_apply]
    have hRI : Integrable R (η.prod μ) := by
      have hFin : (η.prod μ) (univ ×ˢ D) ≠ ∞ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (volume_slab_lt_top a σ).ne
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := univ ×ˢ D) ?_ (fun p hp =>
        hRoff p fun h => hp ⟨mem_univ _, h⟩)
      apply (integrableOn_const (C := max C 0 * B) hFin).mono' hRm.aestronglyMeasurable
      refine ae_of_all _ fun p => ?_
      by_cases hp : p.2 ∈ D
      · rw [show R p = (K p.1 p.2.1 p.2.2).adjoint (v p.1) by simp only [R, indicator_of_mem hp]]
        refine ((K p.1 p.2.1 p.2.2).adjoint.le_opNorm _).trans ?_
        rw [ContinuousLinearMap.adjoint.norm_map]
        apply mul_le_mul ((hC p.1 p.2.1 hp p.2.2).trans (le_max_left _ _)) _
          (norm_nonneg _) (le_max_right _ _)
        exact ((G p.1).adjoint.le_opNorm _).trans (by
          rw [ContinuousLinearMap.adjoint.norm_map, e.norm_eq_one, mul_one]
          exact hB p.1)
      · rw [hRoff p hp, norm_zero]
        exact mul_nonneg (le_max_right _ _) hB₀
    have hRrep (z : Torus2) : (f z : Lp Y 2 μ) =ᵐ[μ] fun w => R (z, w) := by
      refine (ae_cylindricalVectorTest_eq_adjoint (K z) a σ (F z) (v z)
        (fun j => (hF z j).coeFn_toLp)).trans (ae_of_all _ fun w => ?_)
      change D.indicator (fun p => (K z p.1 p.2).adjoint (v z)) w = R (z, w)
      by_cases hw : w ∈ D
      · simp only [R, indicator_of_mem hw]
      · rw [indicator_of_notMem hw, hRoff (z, w) hw]
    have hEq : (∫ z, f z) = Row i := by
      apply Subtype.ext
      apply Lp.ext
      refine (ae_integral_cylindricalIntervalClosure hf hRI
        (ae_of_all _ fun z => (hRrep z).symm)).trans ?_
      have hIntegral (w : Z) : (∫ z, R (z, w)) = cylindricalKernelRowOn J i a σ w := by
        by_cases hw : w ∈ D
        · rw [cylindricalKernelRowOn, indicator_of_mem hw, cylindricalKernelRow_eq_adjoint,
            hJ w.1 hw w.2]
          let L : (Y →L[ℝ] Y) →L[ℝ] Y := (ContinuousLinearMap.apply ℝ Y (e i)).comp
            (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
          change (∫ z, R (z, w)) = L (∫ z, (G z).comp (K z w.1 w.2))
          rw [← L.integral_comp_comm (hInt w.1 hw w.2)]
          exact integral_congr_ae (ae_of_all _ fun z => by
            change R (z, w) = ((G z).comp (K z w.1 w.2)).adjoint (e i)
            simp only [R, indicator_of_mem hw, ContinuousLinearMap.adjoint_comp,
              ContinuousLinearMap.comp_apply, v])
        · rw [cylindricalKernelRowOn, indicator_of_notMem hw]
          exact integral_eq_zero_of_ae (ae_of_all _ fun z => hRoff (z, w) hw)
      filter_upwards [(hRow i).coeFn_toLp] with w hw
      exact (hIntegral w).trans hw.symm
    filter_upwards [hId] with ω hω
    have hω' := hω.2
    change (∫ z, inner ℝ (v z) (U (z, ω))) = hW.cylindricalIntegration (∫ z, f z) ω at hω'
    simpa only [hEq, v, ContinuousLinearMap.adjoint_inner_left] using hω'
  filter_upwards [hWeighted.prod_left_ae, hVrep, ae_all_iff.2 hCoord] with ω hωI hωV hωCoord
  refine ⟨hωI, ?_⟩
  apply e.repr.injective
  apply PiLp.ext
  intro i
  rw [e.repr_apply_apply, e.repr_apply_apply, ← integral_inner hωI, hωCoord i, hωV]
  exact (hW.inner_basis_cylindricalVectorIntegral Row i ω).symm

/-- Internal (L11597–11604, L14155: the positive-lag field is a continuous function of `x`; W5,
a sample-continuous version exists). If the kernels are Lipschitz in the field point uniformly on
the noise window, the slab field has a strongly measurable version continuous in `x` for every
`ω`. Route: parametrize `𝕋²` by the unit box, `θ ↦ torusProj (2π θ)` (Lipschitz);
`IsCylindricalWiener.exists_continuous_unitBox_varyingTerminal_noisePathIntegralFrom_of_power`
with `d = 2`, constant terminal `u ≡ σ`, `γ = 0`; then descend through the quotient as in
`exists_continuous_slab_noisePathIntegral_of_unitBox` (opposite faces have the same kernel, so
`ae_eq_of_same_kernel_of_tendsto` and `ae_forall_eq_of_continuous_of_forall_ae_eq` give one null
set), with `borel Y` locally.
The proof uses the existing three-dimensional box descent on the degenerate slab `[σ, σ]`. -/
theorem IsCylindricalWiener.exists_continuous_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth : ∀ x, KernelSmoothOnTailsFrom (K x) a σ) {C : ℝ}
    (hC : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C) {D : ℝ}
    (hD : ∀ x x' : Torus2, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y - K x' s y‖ ≤ D * dist x x') :
    ∃ U : Torus2 × Ω → Y, StronglyMeasurable U ∧ (∀ ω, Continuous fun x => U (x, ω)) ∧
      ∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (K x) r σ) (𝓝[>] a) (𝓝 (U (x, ω))) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let u (θ : Fin 3 → unitInterval) : Icc a (σ : ℝ) := ⟨σ, haσ.le, le_rfl⟩
  let x (θ : Fin 3 → unitInterval) := torusProj (boxCellPoint θ)
  have hProj : LipschitzWith 1 torusProj := by
    apply LipschitzWith.of_dist_le_mul
    intro ξ ξ'
    simp only [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    apply le_trans _ (dist_le_pi_dist ξ ξ' j)
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(ξ j : AddCircle (2 * Real.pi)) - (ξ' j : AddCircle (2 * Real.pi))‖ ≤ _
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have hx := hProj.comp lipschitzWith_boxCellPoint
  obtain ⟨V, hV, hVc, hVlim, _⟩ :=
    hW.exists_continuous_unitBox_varyingTerminal_noisePathIntegralFrom_of_power 3 ha u
      (K ∘ x) 0 C.toNNReal (D.toNNReal * (1 * (2 * Real.pi).toNNReal))
      (LipschitzWith.const _) (γ := 0) le_rfl (by norm_num)
      (fun θ _ => hSmooth (x θ)) (fun θ s hs y => by
        simpa only [Function.comp_apply, neg_zero, Real.rpow_zero, mul_one] using
          (hC (x θ) s hs y).trans (Real.le_coe_toNNReal C))
      (fun θ θ' s hs y => by
        have hs' : s ∈ Ioc a (σ : ℝ) := by simpa only [u, min_self] using hs
        simp only [Function.comp_apply, neg_zero, Real.rpow_zero, mul_one, NNReal.coe_mul]
        calc
          _ ≤ D * dist (x θ) (x θ') := hD _ _ s hs' y
          _ ≤ (D.toNNReal : ℝ) * dist (x θ) (x θ') :=
            mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal D) dist_nonneg
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hx.dist_le_mul θ θ') (by positivity))
  obtain ⟨A, hA, hAc, hAlim, _⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox (P := P) (W := W)
      (a := a) (t₀ := (σ : ℝ)) (t₁ := (σ : ℝ)) le_rfl (Φ := fun _ => K) hV hVc
      (fun θ => by
        simpa only [boxTerminalTime, sub_self, mul_zero, add_zero, u, Function.comp_apply, x] using
          hVlim θ haσ)
  let b : Icc (σ : ℝ) σ := ⟨σ, le_rfl, le_rfl⟩
  refine ⟨fun p => A ((b, p.1), p.2), ?_, ?_, fun z => hAlim (b, z)⟩
  · exact
      (hA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  · exact fun ω => (hAc ω).comp (continuous_const.prodMk continuous_id)

end SlabFieldSemigroup

section SlabFieldLinearity

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

private theorem noisePathIntegral_congr_on_slab_Icc
    (w : ℝ → TestDual Y) {K J : ℝ → Torus2 → Y →L[ℝ] Y} {r t : ℝ}
    (hrt : r ≤ t) (h : EqOn K J (Icc r t)) :
    noisePathIntegral w K r t = noisePathIntegral w J r t := by
  have hh (s : ℝ) (hs : s ∈ Ioo r t) :
      (fun y => deriv (fun u => K u y) s) = fun y => deriv (fun u => J u y) s := by
    funext y
    have hn : ∀ᶠ u in 𝓝 s, u ∈ Ioo r t := isOpen_Ioo.mem_nhds hs
    have he : (fun u => K u y) =ᶠ[𝓝 s] fun u => J u y :=
      hn.mono fun u hu => congrFun (h ⟨hu.1.le, hu.2.le⟩) y
    exact he.deriv_eq
  have hi : (∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => K u y) s)) =
      ∫ s in r..t, pairKernel (w s) (fun y => deriv (fun u => J u y) s) :=
    intervalIntegral.integral_congr_Ioo_of_le hrt fun s hs => congrArg (pairKernel (w s)) (hh s hs)
  have ht : K t = J t := h ⟨hrt, le_rfl⟩
  have hr : K r = J r := h ⟨le_rfl, hrt⟩
  unfold noisePathIntegral
  rw [ht, hr, hi]

/-- Internal (U-B2; L12450–12459 Q1 mode, no jump: the a.s. pathwise slab limit is linear in
the kernel). Let `Kᵢ` be smooth on the tails of `(a, σ]`, `J = Σᵢ Λᵢ ∘ Kᵢ` on `(a, σ]`, and
`∫_r^σ Kᵢ ξ → Lᵢ` a.s. as `r ↓ a`. Then a.s. `∫_r^σ J ξ → Σᵢ Λᵢ Lᵢ`. Route: for `r ∈ (a, σ]`,
the open set `⋂ᵢ Uᵢ` of the `KernelSmoothOnTailsFrom` witnesses (finite, `isOpen_iInter_of_finite`),
the private `noisePathIntegral_congr_of_eqOn_Icc` (copy) with `hJ` on `Icc r σ ⊆ Ioc a σ`, and
`IsCylindricalWiener.noisePathIntegral_sum_clm_comp`, for every `ω`; on `⋂ᵢ` of the a.s. events
(`ae_all_iff`, finite `ι`), `tendsto_finsetSum` of `(Λ i).continuous.tendsto` composed, and
`Tendsto.congr'` with `self_mem_nhdsWithin`-eventual `r ∈ (a, σ]`. -/
theorem IsCylindricalWiener.ae_tendsto_noisePathIntegral_slab_sum_clm
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) {K : ι → ℝ → Torus2 → Y →L[ℝ] Y}
    (hSmooth : ∀ i, KernelSmoothOnTailsFrom (K i) a σ)
    {J : ℝ → Torus2 → Y →L[ℝ] Y}
    (hJ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, J s y = ∑ i, (Λ i).comp (K i s y))
    {L : ι → Ω → Y}
    (hL : ∀ i, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K i) r σ) (𝓝[>] a) (𝓝 (L i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r σ) (𝓝[>] a)
      (𝓝 (∑ i, Λ i (L i ω))) := by
  obtain ⟨N, hSubset, hN, hNull⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 hL))
  have hGood : Nᶜ ∈ ae P :=
    (mem_ae_iff_prob_eq_one hN.compl).2 ((prob_compl_eq_one_iff hN).2 hNull)
  filter_upwards [hGood] with ω hωNotMem
  have hω := not_not.mp (mt (@hSubset ω) hωNotMem)
  have hSum : Tendsto (fun r => ∑ i, Λ i (noisePathIntegral (W ω) (K i) r σ))
      (𝓝[>] a) (𝓝 (∑ i, Λ i (L i ω))) :=
    tendsto_finsetSum Finset.univ fun i _ => ((Λ i).continuous.tendsto (L i ω)).comp (hω i)
  refine Tendsto.congr' ?_ hSum
  filter_upwards [Ioc_mem_nhdsGT haσ] with r hr
  choose U hOpen hCover hDiff using fun i => hSmooth i r hr
  let rNonneg : ℝ≥0 := ⟨r, ha.trans hr.1.le⟩
  have hTail : Icc r (σ : ℝ) ⊆ ⋂ i, U i :=
    fun _ hs => mem_iInter.2 fun i => hCover i hs
  calc
    _ = noisePathIntegral (W ω) (fun s y => ∑ i, (Λ i).comp (K i s y)) r σ :=
      (hW.noisePathIntegral_sum_clm_comp ω Λ K (isOpen_iInter_of_finite hOpen)
        (r := rNonneg) (t := σ) (NNReal.coe_le_coe.mp hr.2) hTail
        (fun i => (hDiff i).mono fun _ hz => ⟨mem_iInter.1 hz.1 i, hz.2⟩)).symm
    _ = _ := (noisePathIntegral_congr_on_slab_Icc (W ω) hr.2
      (fun s hs => funext (hJ s ⟨hr.1.trans_le hs.1, hs.2⟩))).symm

/-- Internal (U-C3; Q1 mode, no jump, W5: every family of versions). As U-C2 for the a.s.
pathwise slab limits: at every `x`, a.s. `V(x, ·) = Σᵢ Λᵢ Uᵢ(x, ·)`; `vol ⊗ P`-a.e.; and on one
full-measure `ω`-event for a.e. `x`. Route: U-B2 at every `x` and `tendsto_nhds_unique` (the
filter `𝓝[>] a` is `NeBot`); then Tonelli as in `ae_eq_of_pathwise_tendsto_slabField`
(`Stochastic/SlabFieldChaos`) and the `ω`-first form as in U-C2. -/
theorem IsCylindricalWiener.ae_eq_sum_clm_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    {ι : Type*} [Fintype ι] (Λ : ι → Y →L[ℝ] Y) {K : ι → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hSmooth : ∀ i x, KernelSmoothOnTailsFrom (K i x) a σ)
    {J : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hJ : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, J x s y = ∑ i, (Λ i).comp (K i x s y))
    {U : ι → Torus2 × Ω → Y} {V : Torus2 × Ω → Y}
    (hU : ∀ i, AEStronglyMeasurable (U i) ((volume : Measure Torus2).prod P))
    (hV : AEStronglyMeasurable V ((volume : Measure Torus2).prod P))
    (hUlim : ∀ i x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K i x) r σ) (𝓝[>] a) (𝓝 (U i (x, ω))))
    (hVlim : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (J x) r σ) (𝓝[>] a) (𝓝 (V (x, ω)))) :
    (∀ x, ∀ᵐ ω ∂P, V (x, ω) = ∑ i, Λ i (U i (x, ω))) ∧
      V =ᵐ[(volume : Measure Torus2).prod P] (fun z => ∑ i, Λ i (U i z)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), V (x, ω) = ∑ i, Λ i (U i (x, ω)) := by
  let S (z : Torus2 × Ω) := ∑ i, Λ i (U i z)
  have hS : AEStronglyMeasurable S ((volume : Measure Torus2).prod P) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (Λ i).continuous.comp_aestronglyMeasurable (hU i)
  have hSlim (x : Torus2) : ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (J x) r σ) (𝓝[>] a) (𝓝 (S (x, ω))) :=
    hW.ae_tendsto_noisePathIntegral_slab_sum_clm ha haσ Λ (fun i => hSmooth i x)
      (hJ x) (fun i => hUlim i x)
  have hsection (x : Torus2) : (fun ω => V (x, ω)) =ᵐ[P] fun ω => S (x, ω) := by
    filter_upwards [hVlim x, hSlim x] with ω hVω hSω
    exact tendsto_nhds_unique hVω hSω
  have heq := ae_eq_of_pathwise_tendsto_slabField hV hS hVlim hSlim
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure Torus2))
  exact ⟨hsection, heq, Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae heq)⟩

end SlabFieldLinearity

end YangMillsGlobal
