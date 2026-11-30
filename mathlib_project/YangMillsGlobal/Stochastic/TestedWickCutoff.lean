/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
public import YangMillsGlobal.Stochastic.FlatHeatCovarianceEnvelope
public import Mathlib.MeasureTheory.Function.L2Space
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
public import Mathlib.Analysis.InnerProductSpace.Basic

import YangMillsGlobal.Stochastic.CylindricalCutoffResponse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import Mathlib.Analysis.Real.Sqrt

/-!
# Spatially tested Wick products of cutoff curvature rows

We identify the mixed-cutoff Hilbert covariance, obtain an integrable spatial
majorant for its square, and use both Isserlis pairings to construct the
fixed-time second-chaos limit of a spatially tested centered pair.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Hilbert inner product of two tested rows on the slab `(r,t]`, extracted from
`IsCylindricalWiener.integral_mul_inner_kernelVectorIntegral` (no Wiener process). -/
private theorem inner_cylindricalVectorTest_eq_setIntegral
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (r t : ℝ)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (u v : Y)
    (hF : ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K i r t)
    (hG : ∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J i r t) :
    inner ℝ (cylindricalVectorTest F (innerSL ℝ u)) (cylindricalVectorTest G (innerSL ℝ v)) =
      ∫ z in Prod.fst ⁻¹' Ioc r t,
        inner ℝ ((K z.1 z.2).adjoint u) ((J z.1 z.2).adjoint v) := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  change inner ℝ (cylindricalVectorTest F (innerSL ℝ u) :
      Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (cylindricalVectorTest G (innerSL ℝ v) :
      Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [ae_cylindricalVectorTest_eq_adjoint K r t F u hF,
    ae_cylindricalVectorTest_eq_adjoint J r t G v hG] with z hz hw
  rw [hz, hw]
  by_cases hzD : z ∈ D
  · rw [indicator_of_mem hzD, indicator_of_mem hzD, indicator_of_mem hzD]
  · rw [indicator_of_notMem hzD, indicator_of_notMem hzD, indicator_of_notMem hzD,
      inner_zero_left]

/-- Removing the terminal slice `{r=t}` changes the time window by a null set. -/
private theorem preimage_Ioo_ae_eq_preimage_Ioc (r t : ℝ) :
    (Prod.fst ⁻¹' Ioo r t : Set (ℝ × Torus2)) =ᵐ[(volume : Measure (ℝ × Torus2))]
      Prod.fst ⁻¹' Ioc r t :=
  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure Torus2))).preimage_ae_eq Ioo_ae_eq_Ioc

/-- Internal: mixed-cutoff covariance of two actual closed rows (`ε`, `δ` may be equal or
different; no hypothesis on `ρ, σ, ε, δ` is needed because `{b}×Torus2` is null). -/
theorem inner_cylindricalVectorTest_cutoffRows
    (q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ σ : ℝ → ℝ) (ε δ b : ℝ) (x x' : Torus2)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (u v : Y)
    (hF : ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps ρ ε (b - r) • q r y b x) i 0 b)
    (hG : ∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps σ δ (b - r) • q r y b x') i 0 b) :
    inner ℝ (cylindricalVectorTest F (innerSL ℝ u)) (cylindricalVectorTest G (innerSL ℝ v)) =
      ∫ z in Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2),
        rhoEps ρ ε (b - z.1) * rhoEps σ δ (b - z.1) *
          inner ℝ ((q z.1 z.2 b x).adjoint u) ((q z.1 z.2 b x').adjoint v) := by
  rw [inner_cylindricalVectorTest_eq_setIntegral
    (fun r y => rhoEps ρ ε (b - r) • q r y b x) (fun r y => rhoEps σ δ (b - r) • q r y b x')
    0 b F G u v hF hG, Set.prod_univ,
    setIntegral_congr_set (preimage_Ioo_ae_eq_preimage_Ioc 0 b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  ring

end YangMillsGlobal

/-!
# Two-cutoff dominated convergence

For an integrable `g` and a lag `τ` that is almost everywhere positive, the product of two
cutoffs `rhoEps ρ ε₁ (τ ω) * rhoEps σ ε₂ (τ ω)` built from the same lag
integrates against `g` to `∫ g` as `(ε₁, ε₂) → (0⁺, 0⁺)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

private theorem rhoEps_eq_div_lag_aux (ρ : ℝ → ℝ) (ε τ : ℝ) :
    rhoEps ρ ε τ = ρ (τ / ε ^ 2) := by
  unfold rhoEps
  rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm]

private theorem rhoEps_mem_Icc_aux {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hτ : 0 ≤ τ) :
    rhoEps ρ ε τ ∈ Icc (0 : ℝ) 1 := by
  rw [rhoEps_eq_div_lag_aux]
  exact hρ.2.1 _ (div_nonneg hτ (sq_nonneg ε))

private theorem measurable_rhoEps_comp_aux {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ} (hτ : Measurable τ) (ε : ℝ) :
    Measurable fun ω => rhoEps ρ ε (τ ω) := by
  have hc : Continuous (rhoEps ρ ε) :=
    hρ.1.continuous.comp (continuous_const.mul continuous_id)
  exact hc.measurable.comp hτ

/-- Two-cutoff dominated convergence on a common lag with independently chosen profiles. -/
theorem tendsto_integral_rhoEps_mul_rhoEps_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ σ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    {g : Ω → ℝ} (hg : Integrable g μ)
    {τ : Ω → ℝ} (hτ : Measurable τ) (hpos : ∀ᵐ ω ∂μ, 0 < τ ω) :
    Tendsto (fun p : ℝ × ℝ => ∫ ω, rhoEps ρ p.1 (τ ω) * rhoEps σ p.2 (τ ω) * g ω ∂μ)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, g ω ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖g ω‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun p => ?_
    exact (((measurable_rhoEps_comp_aux hρ hτ p.1).mul
      (measurable_rhoEps_comp_aux hσ hτ p.2)).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    filter_upwards [hpos] with ω hω
    have ha := rhoEps_mem_Icc_aux hρ (ε := p.1) hω.le
    have hb := rhoEps_mem_Icc_aux hσ (ε := p.2) hω.le
    have hab : rhoEps ρ p.1 (τ ω) * rhoEps σ p.2 (τ ω) ≤ 1 := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha.2 hb.1).trans
        (show 1 * rhoEps σ p.2 (τ ω) ≤ 1 by simpa only [one_mul] using hb.2)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg ha.1 hb.1)]
    exact mul_le_of_le_one_left (norm_nonneg _) hab
  · filter_upwards [hpos] with ω hω
    have hc : Tendsto (fun ε : ℝ => 2 * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ => 2 * ε ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε ^ 2 ≤ τ ω :=
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
        ((hc.eventually (gt_mem_nhds hω)).mono fun _ h => h.le)
    have hp := Eventually.prod_mk h1 h1
    refine (tendsto_const_nhds (x := g ω)).congr' (hp.mono fun p hp => ?_)
    simp only [rhoEps_eq_one_of_two_sq_le_lag hρ hp.1.1 hp.1.2,
      rhoEps_eq_one_of_two_sq_le_lag hσ hp.2.1 hp.2.2, one_mul]

end YangMillsGlobal

end

/-! ## Integrable cross rows of the cutoff curvature covariance -/

open Filter MeasureTheory Set

namespace YangMillsGlobal

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal: at fixed terminal points whose displacement has an integrable
flat envelope, the unscaled cross row integrand on the positive lag window
is integrable, with absolute integral bounded by the envelope. -/
private theorem integrable_and_integral_abs_inner_adjoint_cross_le
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T b M : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) b, ∀ y x : Torus2,
      ‖q r y b x‖ ≤ M * torusHeatKernel (b - r) (x - y))
    (u v : E) {x x' : Torus2}
    (hx : IntervalIntegrable (fun s => torusHeatKernel (2 * s) (x - x')) volume 0 b) :
    Integrable (fun z : ℝ × Torus2 =>
        inner ℝ ((q z.1 z.2 b x).adjoint u) ((q z.1 z.2 b x').adjoint v))
      (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) ∧
    (∫ z : ℝ × Torus2,
        |inner ℝ ((q z.1 z.2 b x).adjoint u) ((q z.1 z.2 b x').adjoint v)|
        ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤
      M ^ 2 * ‖u‖ * ‖v‖ * flatHeatEnvelope b (x - x') := by
  let F : ℝ × Torus2 → ℝ := fun z =>
    inner ℝ ((q z.1 z.2 b x).adjoint u) ((q z.1 z.2 b x').adjoint v)
  have H := continuous_fundamentalSol_terminal_slice hq hbT
  have hrow (w : Torus2) (e : E) :
      Continuous (fun z : Ioo (0 : ℝ) b × Torus2 => (q z.1 z.2 b w).adjoint e) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
      (H.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := w)))))).clm_apply
      continuous_const
  have hcontF : Continuous (fun z : Ioo (0 : ℝ) b × Torus2 =>
      inner ℝ ((q z.1 z.2 b x).adjoint u) ((q z.1 z.2 b x').adjoint v)) :=
    (hrow x u).inner (hrow x' v)
  have hFm : AEStronglyMeasurable F
      (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) := by
    have hD : MeasurableSet (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have hFC : ContinuousOn F (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let π (w : ↥(Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2))) : Ioo (0 : ℝ) b × Torus2 :=
        (⟨w.1.1, w.2.1⟩, w.1.2)
      have hπ : Continuous π := by unfold π; fun_prop
      exact hcontF.comp hπ
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact hFC.aestronglyMeasurable hD
  have hwinR : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) b)), r ∈ Ioo (0 : ℝ) b :=
    ae_restrict_mem measurableSet_Ioo
  have hslice {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) b) : Continuous (fun y : Torus2 => F (r, y)) :=
    hcontF.comp ((continuous_const (y := (⟨r, hr⟩ : Ioo (0 : ℝ) b))).prodMk continuous_id)
  have hsliceInt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) b) :
      Integrable (fun y : Torus2 => F (r, y)) (volume : Measure Torus2) :=
    (hslice hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpw {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) b) (y : Torus2) :
      |F (r, y)| ≤ M ^ 2 * ‖u‖ * ‖v‖ *
        (torusHeatKernel (b - r) (y - x) * torusHeatKernel (b - r) (y - x')) := by
    have hlag : 0 < b - r := sub_pos.2 hr.2
    have h₁ := hbound r hr y x
    have h₂ := hbound r hr y x'
    rw [← neg_sub y x, torusHeatKernel_neg hlag] at h₁
    rw [← neg_sub y x', torusHeatKernel_neg hlag] at h₂
    have hA : ‖(q r y b x).adjoint u‖ ≤ M * torusHeatKernel (b - r) (y - x) * ‖u‖ :=
      ((q r y b x).adjoint.le_opNorm u).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg u))
    have hB : ‖(q r y b x').adjoint v‖ ≤ M * torusHeatKernel (b - r) (y - x') * ‖v‖ :=
      ((q r y b x').adjoint.le_opNorm v).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg v))
    calc
      |F (r, y)| ≤ ‖(q r y b x).adjoint u‖ * ‖(q r y b x').adjoint v‖ :=
        abs_real_inner_le_norm ((q r y b x).adjoint u) ((q r y b x').adjoint v)
      _ ≤ (M * torusHeatKernel (b - r) (y - x) * ‖u‖) *
          (M * torusHeatKernel (b - r) (y - x') * ‖v‖) :=
        mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)
      _ = _ := by ring
  have hrowInt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) b) :
      (∫ y, |F (r, y)|) ≤ M ^ 2 * ‖u‖ * ‖v‖ * torusHeatKernel (2 * (b - r)) (x - x') := by
    have hlag : 0 < b - r := sub_pos.2 hr.2
    have hcont₂ : Continuous (fun y : Torus2 => M ^ 2 * ‖u‖ * ‖v‖ *
        (torusHeatKernel (b - r) (y - x) * torusHeatKernel (b - r) (y - x'))) :=
      continuous_const.mul
        (((continuous_torusHeatKernel hlag).comp (continuous_id.sub continuous_const)).mul
          ((continuous_torusHeatKernel hlag).comp (continuous_id.sub continuous_const)))
    calc
      (∫ y, |F (r, y)|) ≤ ∫ y, M ^ 2 * ‖u‖ * ‖v‖ *
          (torusHeatKernel (b - r) (y - x) * torusHeatKernel (b - r) (y - x')) :=
        integral_mono (hsliceInt hr).abs
          (hcont₂.integrable_of_hasCompactSupport (.of_compactSpace _)) (hpw hr)
      _ = M ^ 2 * ‖u‖ * ‖v‖ * torusHeatKernel (2 * (b - r)) (x - x') := by
        rw [integral_const_mul, integral_torusHeatKernel_mul_sub_sub hlag hlag,
          show b - r + (b - r) = 2 * (b - r) by ring]
  have hhInt : Integrable
      (fun r => M ^ 2 * ‖u‖ * ‖v‖ * torusHeatKernel (2 * (b - r)) (x - x'))
      ((volume : Measure ℝ).restrict (Ioo 0 b)) := by
    have h1 : IntervalIntegrable (fun r => torusHeatKernel (2 * (b - r)) (x - x')) volume 0 b := by
      simpa only [sub_zero, sub_self] using (hx.comp_sub_left b).symm
    exact Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).1 h1) _
  have hInt : Integrable F
      (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) := by
    refine (integrable_prod_iff hFm).2 ⟨hwinR.mono fun r hr => hsliceInt hr, ?_⟩
    refine hhInt.mono' hFm.norm.integral_prod_right' (hwinR.mono fun r hr => ?_)
    have h0 : 0 ≤ ∫ y, ‖F (r, y)‖ := integral_nonneg fun y => norm_nonneg _
    rw [Real.norm_of_nonneg h0]
    simpa only [Real.norm_eq_abs] using hrowInt hr
  have hEnv : (∫ r in Ioo (0 : ℝ) b, torusHeatKernel (2 * (b - r)) (x - x')) =
      flatHeatEnvelope b (x - x') := by
    have h3 : flatHeatEnvelope b (x - x') =
        ∫ s in (0 : ℝ)..b, torusHeatKernel (2 * s) (x - x') := by
      unfold flatHeatEnvelope
      exact (intervalIntegral.integral_of_le hb).symm
    rw [h3, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_sub_left (fun s => torusHeatKernel (2 * s) (x - x')) b,
      sub_self, sub_zero]
  refine ⟨hInt, ?_⟩
  calc
    (∫ z, |F z| ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) =
        ∫ r, ∫ y, |F (r, y)| ∂(volume : Measure Torus2)
          ∂((volume : Measure ℝ).restrict (Ioo 0 b)) :=
      integral_prod (fun z => |F z|) hInt.abs
    _ ≤ ∫ r, M ^ 2 * ‖u‖ * ‖v‖ * torusHeatKernel (2 * (b - r)) (x - x')
          ∂((volume : Measure ℝ).restrict (Ioo 0 b)) :=
      integral_mono_ae hInt.abs.integral_prod_left hhInt (hwinR.mono fun r hr => hrowInt hr)
    _ = M ^ 2 * ‖u‖ * ‖v‖ * flatHeatEnvelope b (x - x') := by
      rw [integral_const_mul, hEnv]

/-- Internal conditional helper (carries a kernel estimate as hypothesis; never a
source result): under a positive-lag Gaussian bound, for almost every pair of
terminal points the unscaled cross row integrand is integrable on the positive
lag window, with absolute integral at most `M² ‖u‖ ‖v‖` times the flat envelope
of the displacement. -/
theorem ae_integrable_inner_adjoint_cross_of_heatKernelBound
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T b M : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) b, ∀ y x : Torus2,
      ‖q r y b x‖ ≤ M * torusHeatKernel (b - r) (x - y))
    (u v : E) :
    ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
      Integrable (fun z : ℝ × Torus2 =>
          inner ℝ ((q z.1 z.2 b p.1).adjoint u) ((q z.1 z.2 b p.2).adjoint v))
        (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) ∧
      (∫ z : ℝ × Torus2,
          |inner ℝ ((q z.1 z.2 b p.1).adjoint u) ((q z.1 z.2 b p.2).adjoint v)|
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤
        M ^ 2 * ‖u‖ * ‖v‖ * flatHeatEnvelope b (p.1 - p.2) := by
  have hs : MeasurePreserving (fun w : Torus2 × Torus2 => (w.1 - w.2, w.2))
      ((volume : Measure Torus2).prod volume) ((volume : Measure Torus2).prod volume) :=
    measurePreserving_sub_prod (volume : Measure Torus2) volume
  have hfst : MeasurePreserving (Prod.fst : Torus2 × Torus2 → Torus2)
      ((volume : Measure Torus2).prod volume)
      ((volume : Measure Torus2) univ • (volume : Measure Torus2)) :=
    ⟨measurable_fst, Measure.map_fst_prod⟩
  have hpair : ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
      IntervalIntegrable (fun s => torusHeatKernel (2 * s) (p.1 - p.2)) volume 0 b :=
    (hfst.comp hs).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_intervalIntegrable_flatHeatEnvelope hb) _)
  filter_upwards [hpair] with p hp
  exact integrable_and_integral_abs_inner_adjoint_cross_le hq hb hbT hbound u v hp
/-- Internal: an a.e. property of a torus displacement holds at `x - x'` for a.e. pair. -/
private theorem ae_prod_of_ae_sub {P : Torus2 → Prop}
    (h : ∀ᵐ z ∂(volume : Measure Torus2), P z) :
    ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)), P (p.1 - p.2) := by
  have hs : MeasurePreserving (fun w : Torus2 × Torus2 => (w.1 - w.2, w.2))
      ((volume : Measure Torus2).prod volume) ((volume : Measure Torus2).prod volume) :=
    measurePreserving_sub_prod (volume : Measure Torus2) volume
  have hfst : MeasurePreserving (Prod.fst : Torus2 × Torus2 → Torus2)
      ((volume : Measure Torus2).prod volume)
      ((volume : Measure Torus2) univ • (volume : Measure Torus2)) :=
    ⟨measurable_fst, Measure.map_fst_prod⟩
  exact (hfst.comp hs).quasiMeasurePreserving.ae (Measure.ae_smul_measure h _)

/-- Internal conditional helper (carries a kernel estimate as hypothesis; never a source
result): under a positive-lag Gaussian bound uniform over terminal times `b ∈ [0, t₁]`, one
a.e. set of terminal pairs, independent of `b`, carries integrability of the unscaled cross
integrand on `(0, b)` with absolute integral at most `M² ‖u‖ ‖v‖ · flatHeatEnvelope t₁`. -/
theorem ae_integrable_inner_adjoint_cross_of_heatKernelBound_uniform
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T t₁ M : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    (hbound : ∀ b ∈ Icc (0 : ℝ) t₁, ∀ r ∈ Ioo (0 : ℝ) b, ∀ y x : Torus2,
      ‖q r y b x‖ ≤ M * torusHeatKernel (b - r) (x - y))
    (u v : E) :
    ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
      ∀ b ∈ Icc (0 : ℝ) t₁,
      Integrable (fun z : ℝ × Torus2 =>
          inner ℝ ((q z.1 z.2 b p.1).adjoint u) ((q z.1 z.2 b p.2).adjoint v))
        (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) ∧
      (∫ z : ℝ × Torus2,
          |inner ℝ ((q z.1 z.2 b p.1).adjoint u) ((q z.1 z.2 b p.2).adjoint v)|
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤
        M ^ 2 * ‖u‖ * ‖v‖ * flatHeatEnvelope t₁ (p.1 - p.2) := by
  have hpair : ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
      IntervalIntegrable (fun s => torusHeatKernel (2 * s) (p.1 - p.2)) volume 0 t₁ :=
    ae_prod_of_ae_sub (ae_intervalIntegrable_flatHeatEnvelope ht₁)
  have hmono : ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
      ∀ b, b ≤ t₁ → flatHeatEnvelope b (p.1 - p.2) ≤ flatHeatEnvelope t₁ (p.1 - p.2) :=
    ae_prod_of_ae_sub (ae_flatHeatEnvelope_le_of_le ht₁)
  filter_upwards [hpair, hmono] with p hp hpm
  intro b hb
  have hx : IntervalIntegrable (fun s => torusHeatKernel (2 * s) (p.1 - p.2)) volume 0 b :=
    hp.mono_set (by rw [uIcc_of_le hb.1, uIcc_of_le ht₁]; exact Icc_subset_Icc_right hb.2)
  obtain ⟨hInt, hEnv⟩ := integrable_and_integral_abs_inner_adjoint_cross_le hq hb.1
    (hb.2.trans ht₁T) (hbound b hb) u v hx
  exact ⟨hInt, hEnv.trans (mul_le_mul_of_nonneg_left (hpm b hb.2) (by positivity))⟩


end Generic

section Curvature

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106): one constant `M` for every terminal time `b ∈ [0, t₁]` (`t₁ ≤ T`), and
one a.e. set of terminal pairs independent of `b`, on which the unscaled cross rows are
integrable on `(0, b)` with absolute integral at most `M² · flatHeatEnvelope t₁ (x - x')`. -/
theorem IsInitialClassFlow.ae_integrable_curvatureCrossRow_uniform
    {S : YMHSetting n 𝔤 V} {κ T t₁ : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
        ∀ b ∈ Icc (0 : ℝ) t₁,
        Integrable (fun z : ℝ × Torus2 => inner ℝ
            (cylindricalKernelRow (fun r y => q r y b p.1) j z)
            (cylindricalKernelRow (fun r y => q r y b p.2) k z))
          (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) ∧
        (∫ z : ℝ × Torus2, |inner ℝ
            (cylindricalKernelRow (fun r y => q r y b p.1) j z)
            (cylindricalKernelRow (fun r y => q r y b p.2) k z)|
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤
          M ^ 2 * flatHeatEnvelope t₁ (p.1 - p.2) := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  have hα : 0 < 1 - (1 + κ) / 2 := by linarith
  let M := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((C : ℝ) * t₁ ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)))
  refine ⟨M, Real.exp_nonneg _, fun j k => ?_⟩
  have hbound : ∀ b ∈ Icc (0 : ℝ) t₁, ∀ r ∈ Ioo (0 : ℝ) b, ∀ y x : Torus2,
      ‖q r y b x‖ ≤ M * torusHeatKernel (b - r) (x - y) := by
    intro b hb r hr y x
    have hbT : b ≤ T := hb.2.trans ht₁T
    have hpow : b ^ (1 - (1 + κ) / 2) ≤ t₁ ^ (1 - (1 + κ) / 2) :=
      Real.rpow_le_rpow hb.1 hb.2 hα.le
    have hGrowth : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ s in r..b, ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖)) ≤ M :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        ((hC r b hr.1.le hr.2.le hbT).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow C.coe_nonneg) hα.le))
        (by positivity))
    exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
      S hI.1.2.1 hq hr.1 hr.2 hbT y x).trans
        (mul_le_mul_of_nonneg_right hGrowth (torusHeatKernel_pos (sub_pos.2 hr.2) _).le)
  have hq' : IsFundamentalSolOn _ _ _ := hq
  filter_upwards [ae_integrable_inner_adjoint_cross_of_heatKernelBound_uniform hq' ht₁ ht₁T
    hbound (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j) (stdOrthonormalBasis ℝ (OneFormVal 𝔤) k)]
    with p hp
  intro b hb
  simpa only [cylindricalKernelRow_eq_adjoint, OrthonormalBasis.norm_eq_one, mul_one]
    using hp b hb

/-- For the actual initial-class curvature kernel, for almost every pair of
terminal points `(x, x')` (unnormalized product torus measure) the unscaled
scalar cross integrand of the closed Hilbert rows `j` at `x` and `k` at `x'`
is integrable in lag and noise position on the open window `(0, b)`, with
absolute integral at most `M² · flatHeatEnvelope b (x - x')`. -/
theorem IsInitialClassFlow.ae_integrable_curvatureCrossRow
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hb : 0 ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
        Integrable (fun z : ℝ × Torus2 => inner ℝ
            (cylindricalKernelRow (fun r y => q r y b p.1) j z)
            (cylindricalKernelRow (fun r y => q r y b p.2) k z))
          (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) ∧
        (∫ z : ℝ × Torus2, |inner ℝ
            (cylindricalKernelRow (fun r y => q r y b p.1) j z)
            (cylindricalKernelRow (fun r y => q r y b p.2) k z)|
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤
          M ^ 2 * flatHeatEnvelope b (p.1 - p.2) := by
  obtain ⟨M, hM, hU⟩ := hI.ae_integrable_curvatureCrossRow_uniform hκ hb hbT hq
  refine ⟨M, hM, fun j k => ?_⟩
  filter_upwards [hU j k] with p hp
  exact hp b ⟨hb, le_rfl⟩

end Curvature

end YangMillsGlobal

/-! # Two-cutoff convergence of curvature row covariances -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

section BasisTest

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Testing the vector rows against the `j`-th standard basis vector returns the `j`-th row. -/
theorem cylindricalVectorTest_innerSL_stdOrthonormalBasis
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (j : Fin (Module.finrank ℝ Y)) :
    cylindricalVectorTest F (innerSL ℝ (stdOrthonormalBasis ℝ Y j)) = F j := by
  simp only [cylindricalVectorTest, innerSL_apply_apply,
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ Y).orthonormal]
  simp
/-- Internal (#106) conditional helper: once the uncut cross integrand of rows `j` at `x` and
`k` at `x'` is integrable on the lag window with absolute integral at most `c`, the cutoff
Hilbert covariances converge to its integral and are bounded by `c` for all cutoffs. -/
private theorem tendsto_and_abs_inner_cutoffRows_le
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {b c : ℝ} {x x' : Torus2}
    {j k : Fin (Module.finrank ℝ Y)}
    (hInt : Integrable (fun z : ℝ × Torus2 => inner ℝ
        (cylindricalKernelRow (fun r y => q r y b x) j z)
        (cylindricalKernelRow (fun r y => q r y b x') k z))
      (((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)))
    (hEnv : (∫ z : ℝ × Torus2, |inner ℝ
        (cylindricalKernelRow (fun r y => q r y b x) j z)
        (cylindricalKernelRow (fun r y => q r y b x') k z)|
      ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2))) ≤ c)
    {ρ σ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    {F G : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y}
    (hF : ∀ ε, 0 < ε → ∀ i, (F ε i : Lp Y 2 (volume : Measure (ℝ × Torus2)))
      =ᵐ[volume] cylindricalKernelRowOn (fun r y => rhoEps ρ ε (b - r) • q r y b x) i 0 b)
    (hG : ∀ δ, 0 < δ → ∀ i, (G δ i : Lp Y 2 (volume : Measure (ℝ × Torus2)))
      =ᵐ[volume] cylindricalKernelRowOn (fun r y => rhoEps σ δ (b - r) • q r y b x') i 0 b) :
    Tendsto (fun e : ℝ × ℝ => inner ℝ (F e.1 j) (G e.2 k))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 (∫ z : ℝ × Torus2, inner ℝ
            (cylindricalKernelRow (fun r y => q r y b x) j z)
            (cylindricalKernelRow (fun r y => q r y b x') k z)
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)))) ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → |inner ℝ (F ε j) (G δ k)| ≤ c := by
  have hμ : (volume : Measure (ℝ × Torus2)).restrict (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) =
      ((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2) := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hτ : Measurable (fun z : ℝ × Torus2 => b - z.1) := measurable_const.sub measurable_fst
  have hpos : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)),
      0 < b - z.1 := by
    rw [← hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    exact sub_pos.2 hz.1.2
  have hformula : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      inner ℝ (F ε j) (G δ k) =
        ∫ z : ℝ × Torus2, rhoEps ρ ε (b - z.1) * rhoEps σ δ (b - z.1) * inner ℝ
            (cylindricalKernelRow (fun r y => q r y b x) j z)
            (cylindricalKernelRow (fun r y => q r y b x') k z)
          ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)) := by
    intro ε δ hε hδ
    have h := inner_cylindricalVectorTest_cutoffRows q ρ σ ε δ b x x' (F ε) (G δ)
      (stdOrthonormalBasis ℝ Y j) (stdOrthonormalBasis ℝ Y k) (hF ε hε) (hG δ hδ)
    rw [cylindricalVectorTest_innerSL_stdOrthonormalBasis,
      cylindricalVectorTest_innerSL_stdOrthonormalBasis, hμ] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [cylindricalKernelRow_eq_adjoint]
  have hT := tendsto_integral_rhoEps_mul_rhoEps_mul hρ hσ hInt hτ hpos
  refine ⟨hT.congr' ?_, ?_⟩
  · filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))] with e he
    exact (hformula e.1 e.2 he.1 he.2).symm
  · intro ε δ hε hδ
    rw [hformula ε δ hε hδ, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hInt.abs ?_).trans hEnv
    filter_upwards [hpos] with z hz
    have ha := rhoEps_mem_Icc_aux hρ (ε := ε) hz.le
    have hb' := rhoEps_mem_Icc_aux hσ (ε := δ) hz.le
    have hab : rhoEps ρ ε (b - z.1) * rhoEps σ δ (b - z.1) ≤ 1 := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha.2 hb'.1).trans
        (show 1 * rhoEps σ δ (b - z.1) ≤ 1 by simpa only [one_mul] using hb'.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ha.1 hb'.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) hab


end BasisTest

section Curvature

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106): for a.e. pair of torus points, the Hilbert covariance of the actual
`ε`- and `δ`-cutoff curvature rows converges as `(ε, δ) → (0⁺, 0⁺)` to the integral of the
uncut kernel-row product. It is bounded uniformly in both cutoffs by an envelope that does
not depend on either profile. -/
theorem IsInitialClassFlow.ae_tendsto_inner_cutoffCurvatureRows
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hb : 0 ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
        ∀ ρ σ : ℝ → ℝ, ρ ∈ mollifierClass → σ ∈ mollifierClass →
        ∀ F G : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
            cylindricalIntervalClosure (OneFormVal 𝔤),
          (∀ ε, 0 < ε → ∀ i, (F ε i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
            =ᵐ[volume] cylindricalKernelRowOn
              (fun r y => rhoEps ρ ε (b - r) • q r y b p.1) i 0 b) →
          (∀ δ, 0 < δ → ∀ i, (G δ i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
            =ᵐ[volume] cylindricalKernelRowOn
              (fun r y => rhoEps σ δ (b - r) • q r y b p.2) i 0 b) →
          Tendsto (fun e : ℝ × ℝ => inner ℝ (F e.1 j) (G e.2 k))
              (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
              (𝓝 (∫ z : ℝ × Torus2, inner ℝ
                  (cylindricalKernelRow (fun r y => q r y b p.1) j z)
                  (cylindricalKernelRow (fun r y => q r y b p.2) k z)
                ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)))) ∧
            ∀ ε δ : ℝ, 0 < ε → 0 < δ →
              |inner ℝ (F ε j) (G δ k)| ≤ M ^ 2 * flatHeatEnvelope b (p.1 - p.2) := by
  obtain ⟨M, hM, hRow⟩ := hI.ae_integrable_curvatureCrossRow hκ hb hbT hq
  refine ⟨M, hM, fun j k => ?_⟩
  filter_upwards [hRow j k] with p hp
  intro ρ σ hρ hσ F G hF hG
  exact tendsto_and_abs_inner_cutoffRows_le hp.1 hp.2 hρ hσ hF hG

/-- Internal (#106): finite-horizon uniform form of
`IsInitialClassFlow.ae_tendsto_inner_cutoffCurvatureRows`. One constant `M` and one a.e. set
of terminal pairs serve every terminal time `b ∈ [0, t₁]`, both profiles, both cutoffs and
both row orientations; the signed domination uses the horizon envelope
`M² · flatHeatEnvelope t₁ (x - x')`. -/
theorem IsInitialClassFlow.ae_tendsto_inner_cutoffCurvatureRows_uniform
    {S : YMHSetting n 𝔤 V} {κ T t₁ : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
      ∀ᵐ p ∂((volume : Measure Torus2).prod (volume : Measure Torus2)),
        ∀ b ∈ Icc (0 : ℝ) t₁,
        ∀ ρ σ : ℝ → ℝ, ρ ∈ mollifierClass → σ ∈ mollifierClass →
        ∀ F G : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
            cylindricalIntervalClosure (OneFormVal 𝔤),
          (∀ ε, 0 < ε → ∀ i, (F ε i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
            =ᵐ[volume] cylindricalKernelRowOn
              (fun r y => rhoEps ρ ε (b - r) • q r y b p.1) i 0 b) →
          (∀ δ, 0 < δ → ∀ i, (G δ i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
            =ᵐ[volume] cylindricalKernelRowOn
              (fun r y => rhoEps σ δ (b - r) • q r y b p.2) i 0 b) →
          Tendsto (fun e : ℝ × ℝ => inner ℝ (F e.1 j) (G e.2 k))
              (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
              (𝓝 (∫ z : ℝ × Torus2, inner ℝ
                  (cylindricalKernelRow (fun r y => q r y b p.1) j z)
                  (cylindricalKernelRow (fun r y => q r y b p.2) k z)
                ∂(((volume : Measure ℝ).restrict (Ioo 0 b)).prod (volume : Measure Torus2)))) ∧
            ∀ ε δ : ℝ, 0 < ε → 0 < δ →
              |inner ℝ (F ε j) (G δ k)| ≤ M ^ 2 * flatHeatEnvelope t₁ (p.1 - p.2) := by
  obtain ⟨M, hM, hRow⟩ := hI.ae_integrable_curvatureCrossRow_uniform hκ ht₁ ht₁T hq
  refine ⟨M, hM, fun j k => ?_⟩
  filter_upwards [hRow j k] with p hp
  intro b hb ρ σ hρ hσ F G hF hG
  obtain ⟨hInt, hEnv⟩ := hp b hb
  exact tendsto_and_abs_inner_cutoffRows_le hInt hEnv hρ hσ hF hG

end Curvature

end YangMillsGlobal

end

/-!
# Gram identity for spatially tested Wick products

Test the centered pair at the same spatial point before integration. The mixed Gram
identity uses only pairings between the two spatial variables, so it is suited to
cutoff limits where the separate pointwise variances need not converge.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

namespace YangMillsGlobal

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- The inner product of two tested centered-pair integrals on the same cylindrical noise
has one direct and one crossed row pairing. -/
theorem IsCylindricalWiener.inner_integral_smul_centeredPairLp_eq
    (hW : IsCylindricalWiener 𝓕 P w) {a b c d : Torus2 → cylindricalIntervalClosure Y}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (f g : C(Torus2, ℝ)) :
    ⟪∫ x, f x • hW.centeredPairLp (a x) (b x),
      ∫ y, g y • hW.centeredPairLp (c y) (d y)⟫_ℝ =
      ∫ z : Torus2 × Torus2, (f z.1 * g z.2) *
        (⟪a z.1, c z.2⟫_ℝ * ⟪b z.1, d z.2⟫_ℝ +
          ⟪a z.1, d z.2⟫_ℝ * ⟪b z.1, c z.2⟫_ℝ) ∂((volume : Measure Torus2).prod volume) := by
  let U (x : Torus2) := f x • hW.centeredPairLp (a x) (b x)
  let V (y : Torus2) := g y • hW.centeredPairLp (c y) (d y)
  have hU : Continuous U := f.continuous.smul (continuous_centeredPairLp_of_continuous hW ha hb)
  have hV : Continuous V := g.continuous.smul (continuous_centeredPairLp_of_continuous hW hc hd)
  have hUI : Integrable U := hU.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hVI : Integrable V := hV.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hUV : Continuous (fun p : Torus2 × Torus2 => ⟪U p.1, V p.2⟫_ℝ) :=
    (hU.comp continuous_fst).inner (hV.comp continuous_snd)
  have hUVI : Integrable (fun p : Torus2 × Torus2 => ⟪U p.1, V p.2⟫_ℝ)
      ((volume : Measure Torus2).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hUV.integrable_of_hasCompactSupport (.of_compactSpace _)
  change ⟪∫ x, U x, ∫ y, V y⟫_ℝ = _
  calc
    _ = ∫ x, ⟪U x, ∫ y, V y⟫_ℝ := by
      calc
        _ = ⟪∫ y, V y, ∫ x, U x⟫_ℝ := real_inner_comm _ _
        _ = ∫ x, ⟪∫ y, V y, U x⟫_ℝ := (integral_inner hUI _).symm
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    _ = ∫ x, ∫ y, ⟪U x, V y⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (integral_inner hVI (U x)).symm)
    _ = ∫ p : Torus2 × Torus2, ⟪U p.1, V p.2⟫_ℝ ∂((volume : Measure Torus2).prod volume) :=
      (integral_prod _ hUVI).symm
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [U, V, real_inner_smul_left, real_inner_smul_right, inner_centeredPairLp_eq]
      ring

end YangMillsGlobal

end

/-!
# Hilbert convergence from convergence of mixed inner products

This is used for a family of spatially tested Wick products. Their mixed second moments can
converge even when the pointwise fields have no Hilbert-space limit at zero cutoff.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

/-- A Hilbert-space family converges if its two-parameter Gram function has a finite limit.
The limit of the Gram function determines the squared norm of the limit vector. -/
theorem exists_tendsto_of_inner_tendsto {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {l : Filter ι} [l.NeBot]
    {Z : ι → H} {L : ℝ}
    (h : Tendsto (fun p : ι × ι => ⟪Z p.1, Z p.2⟫_ℝ) (l ×ˢ l) (𝓝 L)) :
    ∃ Z₀ : H, Tendsto Z l (𝓝 Z₀) ∧ ‖Z₀‖ ^ 2 = L := by
  have hDiag : Tendsto (fun x => ‖Z x‖ ^ 2) l (𝓝 L) := by
    simpa only [Function.comp_def, id_eq, real_inner_self_eq_norm_sq] using
      h.comp (tendsto_id.prodMk tendsto_id : Tendsto (fun x : ι => (x, x)) l (l ×ˢ l))
  have hSq : Tendsto (fun p : ι × ι => ‖Z p.1 - Z p.2‖ ^ 2) (l ×ˢ l) (𝓝 0) := by
    have hFirst := hDiag.comp (tendsto_fst : Tendsto Prod.fst (l ×ˢ l) l)
    have hSecond := hDiag.comp (tendsto_snd : Tendsto Prod.snd (l ×ˢ l) l)
    have hSum := (hFirst.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul h)).add hSecond
    rw [show L - 2 * L + L = 0 by ring] at hSum
    exact hSum.congr' (Eventually.of_forall fun p => (norm_sub_sq_real (Z p.1) (Z p.2)).symm)
  have hDist : Tendsto (fun p : ι × ι => dist (Z p.1) (Z p.2)) (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.sqrt_zero, dist_eq_norm]
      using (Real.continuous_sqrt.tendsto 0).comp hSq
  obtain ⟨Z₀, hZ₀⟩ := cauchy_map_iff_exists_tendsto.mp
    (cauchy_map_iff'.mpr (tendsto_uniformity_iff_dist_tendsto_zero.mpr hDist))
  exact ⟨Z₀, hZ₀, tendsto_nhds_unique (hZ₀.norm.pow 2) hDiag⟩

end YangMillsGlobal

end

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- A continuous spatially weighted centered pair integrates into the second chaos. -/
theorem IsCylindricalWiener.integral_smul_centeredPairLp_mem_secondChaos
    (hW : IsCylindricalWiener 𝓕 P w) {a b : Torus2 → cylindricalIntervalClosure Y}
    (ha : Continuous a) (hb : Continuous b) (f : C(Torus2, ℝ)) :
    ∫ x, f x • hW.centeredPairLp (a x) (b x) ∈ hW.secondChaos := by
  have hV : Continuous (fun x => f x • hW.centeredPairLp (a x) (b x)) :=
    f.continuous.smul (continuous_centeredPairLp_of_continuous hW ha hb)
  refine hW.integral_mem_secondChaos
    (hV.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun x => ?_)
  exact Submodule.smul_mem _ _ (hW.centeredPairLp_mem_secondChaos _ _)

/-- The inner product of two spatially tested centered pairs converges when the four cross-row
covariances have dominated limits. Either cutoff family may use a different profile. -/
theorem IsCylindricalWiener.tendsto_inner_integral_smul_centeredPairLp_of_dominated
    (hW : IsCylindricalWiener 𝓕 P w)
    {Fρ Gρ Fσ Gσ : ℝ → Torus2 → cylindricalIntervalClosure Y}
    {l m : Filter ℝ} [l.NeBot] [m.NeBot] [l.IsCountablyGenerated] [m.IsCountablyGenerated]
    (hl : ∀ᶠ ε in l, 0 < ε) (hm : ∀ᶠ ε in m, 0 < ε)
    (hFρ : ∀ ε, 0 < ε → Continuous (Fρ ε)) (hGρ : ∀ ε, 0 < ε → Continuous (Gρ ε))
    (hFσ : ∀ ε, 0 < ε → Continuous (Fσ ε)) (hGσ : ∀ ε, 0 < ε → Continuous (Gσ ε))
    (f g : C(Torus2, ℝ))
    (pFF pGG pFG pGF E : Torus2 × Torus2 → ℝ)
    (hE : Integrable (fun z => E z ^ 2) ((volume : Measure Torus2).prod volume))
    (hFF : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ) (l ×ˢ m) (𝓝 (pFF z)))
    (hGG : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ) (l ×ˢ m) (𝓝 (pGG z)))
    (hFG : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ) (l ×ˢ m) (𝓝 (pFG z)))
    (hGF : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ) (l ×ˢ m) (𝓝 (pGF z)))
    (hbd : ∀ᶠ p in l ×ˢ m, ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      |⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ| ≤ E z ∧ |⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ| ≤ E z ∧
      |⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ| ≤ E z ∧ |⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ| ≤ E z) :
    Tendsto (fun p : ℝ × ℝ =>
        ⟪∫ x, f x • hW.centeredPairLp (Fρ p.1 x) (Gρ p.1 x),
          ∫ y, g y • hW.centeredPairLp (Fσ p.2 y) (Gσ p.2 y)⟫_ℝ) (l ×ˢ m)
      (𝓝 (∫ z : Torus2 × Torus2, (f z.1 * g z.2) * (pFF z * pGG z + pFG z * pGF z)
        ∂((volume : Measure Torus2).prod volume))) := by
  set μ : Measure (Torus2 × Torus2) := (volume : Measure Torus2).prod volume with hμ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |f x| ≤ M :=
    ⟨‖f‖, fun x => by simpa using f.norm_coe_le_norm x⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ x, |g x| ≤ N :=
    ⟨‖g‖, fun x => by simpa using g.norm_coe_le_norm x⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary _))
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN (Classical.arbitrary _))
  have hlp : ∀ᶠ p in l ×ˢ m, 0 < p.1 ∧ 0 < p.2 :=
    (tendsto_fst.eventually hl).and (tendsto_snd.eventually hm)
  have hgram : ∀ᶠ p in l ×ˢ m,
      ⟪∫ x, f x • hW.centeredPairLp (Fρ p.1 x) (Gρ p.1 x),
        ∫ y, g y • hW.centeredPairLp (Fσ p.2 y) (Gσ p.2 y)⟫_ℝ =
      ∫ z : Torus2 × Torus2, (f z.1 * g z.2) *
        (⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ +
          ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ) ∂μ := by
    filter_upwards [hlp] with p hp
    exact hW.inner_integral_smul_centeredPairLp_eq (hFρ _ hp.1) (hGρ _ hp.1) (hFσ _ hp.2)
      (hGσ _ hp.2) f g
  have hdom : Tendsto (fun p : ℝ × ℝ => ∫ z : Torus2 × Torus2, (f z.1 * g z.2) *
        (⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ +
          ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ) ∂μ) (l ×ˢ m)
      (𝓝 (∫ z : Torus2 × Torus2, (f z.1 * g z.2) * (pFF z * pGG z + pFG z * pGF z) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (M * N * 2) * E z ^ 2) ?_ ?_ (hE.const_mul _) ?_
    · filter_upwards [hlp] with p hp
      have h1 := hFρ _ hp.1
      have h2 := hFσ _ hp.2
      have h3 := hGρ _ hp.1
      have h4 := hGσ _ hp.2
      refine Continuous.aestronglyMeasurable ?_
      have hc : ∀ {a b : Torus2 → cylindricalIntervalClosure Y}, Continuous a → Continuous b →
          Continuous (fun z : Torus2 × Torus2 => ⟪a z.1, b z.2⟫_ℝ) :=
        fun ha hb => (ha.comp continuous_fst).inner (hb.comp continuous_snd)
      exact ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
        (((hc h1 h2).mul (hc h3 h4)).add ((hc h1 h4).mul (hc h3 h2)))
    · filter_upwards [hbd] with p hp
      filter_upwards [hp] with z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have hE0 : 0 ≤ E z := (abs_nonneg _).trans h1
      have hff : |f z.1 * g z.2| ≤ M * N := by
        rw [abs_mul]
        exact mul_le_mul (hM _) (hN _) (abs_nonneg _) hM0
      have hs : |⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ +
          ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ| ≤ E z * E z * 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul h1 h2 (abs_nonneg _) hE0
        have := mul_le_mul h3 h4 (abs_nonneg _) hE0
        linarith
      calc ‖(f z.1 * g z.2) * (⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ +
            ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ)‖
          = |f z.1 * g z.2| * |⟪Fρ p.1 z.1, Fσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Gσ p.2 z.2⟫_ℝ +
            ⟪Fρ p.1 z.1, Gσ p.2 z.2⟫_ℝ * ⟪Gρ p.1 z.1, Fσ p.2 z.2⟫_ℝ| := by
            rw [Real.norm_eq_abs, abs_mul]
        _ ≤ (M * N) * (E z * E z * 2) :=
            mul_le_mul hff hs (abs_nonneg _) (mul_nonneg hM0 hN0)
        _ = (M * N * 2) * E z ^ 2 := by ring
    · filter_upwards [hFF, hGG, hFG, hGF] with z a b c d
      exact tendsto_const_nhds.mul ((a.mul b).add (c.mul d))
  exact hdom.congr' (hgram.mono fun p hp => hp.symm)

/-- The same-family Gram limit gives an `L²` limit in the second chaos. -/
theorem IsCylindricalWiener.exists_tendsto_integral_smul_centeredPairLp_of_dominated
    (hW : IsCylindricalWiener 𝓕 P w)
    {F G : ℝ → Torus2 → cylindricalIntervalClosure Y}
    {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] (hl : ∀ᶠ ε in l, 0 < ε)
    (hF : ∀ ε, 0 < ε → Continuous (F ε)) (hG : ∀ ε, 0 < ε → Continuous (G ε))
    (f : C(Torus2, ℝ))
    (pFF pGG pFG pGF E : Torus2 × Torus2 → ℝ)
    (hE : Integrable (fun z => E z ^ 2) ((volume : Measure Torus2).prod volume))
    (hFF : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪F p.1 z.1, F p.2 z.2⟫_ℝ) (l ×ˢ l) (𝓝 (pFF z)))
    (hGG : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪G p.1 z.1, G p.2 z.2⟫_ℝ) (l ×ˢ l) (𝓝 (pGG z)))
    (hFG : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪F p.1 z.1, G p.2 z.2⟫_ℝ) (l ×ˢ l) (𝓝 (pFG z)))
    (hGF : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      Tendsto (fun p : ℝ × ℝ => ⟪G p.1 z.1, F p.2 z.2⟫_ℝ) (l ×ˢ l) (𝓝 (pGF z)))
    (hbd : ∀ᶠ p in l ×ˢ l, ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      |⟪F p.1 z.1, F p.2 z.2⟫_ℝ| ≤ E z ∧ |⟪G p.1 z.1, G p.2 z.2⟫_ℝ| ≤ E z ∧
      |⟪F p.1 z.1, G p.2 z.2⟫_ℝ| ≤ E z ∧ |⟪G p.1 z.1, F p.2 z.2⟫_ℝ| ≤ E z) :
    ∃ Z₀ : Lp ℝ 2 P,
      Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp (F ε x) (G ε x)) l (𝓝 Z₀) ∧
      Z₀ ∈ hW.secondChaos ∧
      ‖Z₀‖ ^ 2 = ∫ z : Torus2 × Torus2, (f z.1 * f z.2) * (pFF z * pGG z + pFG z * pGF z)
        ∂((volume : Measure Torus2).prod volume) := by
  have hlim := hW.tendsto_inner_integral_smul_centeredPairLp_of_dominated
    (Fρ := F) (Gρ := G) (Fσ := F) (Gσ := G) (l := l) (m := l) hl hl hF hG hF hG f f
    pFF pGG pFG pGF E hE hFF hGG hFG hGF hbd
  obtain ⟨Z₀, hZ₀, hnorm⟩ := exists_tendsto_of_inner_tendsto
    (Z := fun ε => ∫ x, f x • hW.centeredPairLp (F ε x) (G ε x)) hlim
  refine ⟨Z₀, hZ₀, ?_, hnorm⟩
  have hclosed : IsClosed (hW.secondChaos : Set (Lp ℝ 2 P)) :=
    Submodule.isClosed_topologicalClosure _
  refine hclosed.mem_of_tendsto hZ₀ ?_
  filter_upwards [hl] with ε hε
  exact hW.integral_smul_centeredPairLp_mem_secondChaos (hF ε hε) (hG ε hε) f

/-- Two Hilbert-space families with limits `x`, `y` whose two self Gram functions and mixed Gram
function all converge to the same `L` have equal limits. -/
theorem eq_of_tendsto_of_gram_tendsto {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {l : Filter ι} [l.NeBot]
    {X Y : ι → H} {x y : H} {L : ℝ}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hXX : Tendsto (fun p : ι × ι => ⟪X p.1, X p.2⟫_ℝ) (l ×ˢ l) (𝓝 L))
    (hYY : Tendsto (fun p : ι × ι => ⟪Y p.1, Y p.2⟫_ℝ) (l ×ˢ l) (𝓝 L))
    (hXY : Tendsto (fun p : ι × ι => ⟪X p.1, Y p.2⟫_ℝ) (l ×ˢ l) (𝓝 L)) :
    x = y := by
  have hx1 : Tendsto (fun p : ι × ι => X p.1) (l ×ˢ l) (𝓝 x) := hx.comp tendsto_fst
  have hx2 : Tendsto (fun p : ι × ι => X p.2) (l ×ˢ l) (𝓝 x) := hx.comp tendsto_snd
  have hy2 : Tendsto (fun p : ι × ι => Y p.2) (l ×ˢ l) (𝓝 y) := hy.comp tendsto_snd
  have hy1 : Tendsto (fun p : ι × ι => Y p.1) (l ×ˢ l) (𝓝 y) := hy.comp tendsto_fst
  have h1 : ⟪x, x⟫_ℝ = L := tendsto_nhds_unique (hx1.inner hx2) hXX
  have h2 : ⟪x, y⟫_ℝ = L := tendsto_nhds_unique (hx1.inner hy2) hXY
  have h3 : ⟪y, y⟫_ℝ = L := tendsto_nhds_unique (hy1.inner hy2) hYY
  rw [real_inner_self_eq_norm_sq] at h1 h3
  have h4 : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h1, h2, h3]; ring
  have h5 : ‖x - y‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

/-- Two-profile corollary: if the three two-parameter Gram functions converge to the same `L`,
both families converge (by `exists_tendsto_of_inner_tendsto`) and to the same limit. -/
theorem exists_tendsto_eq_of_gram_tendsto {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {l : Filter ι} [l.NeBot]
    {X Y : ι → H} {L : ℝ}
    (hXX : Tendsto (fun p : ι × ι => ⟪X p.1, X p.2⟫_ℝ) (l ×ˢ l) (𝓝 L))
    (hYY : Tendsto (fun p : ι × ι => ⟪Y p.1, Y p.2⟫_ℝ) (l ×ˢ l) (𝓝 L))
    (hXY : Tendsto (fun p : ι × ι => ⟪X p.1, Y p.2⟫_ℝ) (l ×ˢ l) (𝓝 L)) :
    ∃ x : H, Tendsto X l (𝓝 x) ∧ Tendsto Y l (𝓝 x) ∧ ‖x‖ ^ 2 = L := by
  obtain ⟨x, hx, hxn⟩ := exists_tendsto_of_inner_tendsto hXX
  obtain ⟨y, hy, -⟩ := exists_tendsto_of_inner_tendsto hYY
  have hxy : x = y := eq_of_tendsto_of_gram_tendsto hx hy hXX hYY hXY
  subst hxy
  exact ⟨x, hx, hy, hxn⟩

end YangMillsGlobal

end

/-! ## The tested centered pair of the actual curvature response -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

section ActualTestedCurvaturePair

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal (#106): the spatially tested pointwise Wick product of two cutoff
curvature rows converges in the second chaos of the same noise. The row
representations fix the `L²` classes and hence the limit. Identification of
this product via a limiting distribution is a separate step. -/
theorem IsInitialClassFlow.exists_tendsto_testedCutoffCurvatureCenteredPair
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    let C (i l : Fin (Module.finrank ℝ (OneFormVal 𝔤))) (p : Torus2 × Torus2) :=
      ∫ z : ℝ × Torus2, ⟪cylindricalKernelRow (fun r y => q r y b p.1) i z,
          cylindricalKernelRow (fun r y => q r y b p.2) l z⟫_ℝ
        ∂(((volume : Measure ℝ).restrict (Ioo 0 (b : ℝ))).prod (volume : Measure Torus2))
    ∃ (F : ℝ → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤)) (Z₀ : Lp ℝ 2 P),
      (∀ ε, 0 < ε → ∀ i, Continuous (fun x => F ε x i)) ∧
      (∀ ε, 0 < ε → ∀ x i, (F ε x i : Lp (OneFormVal 𝔤) 2
          (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) i 0 b) ∧
      Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp (F ε x j) (F ε x k))
        (𝓝[>] (0 : ℝ)) (𝓝 Z₀) ∧ Z₀ ∈ hW.secondChaos ∧
      ‖Z₀‖ ^ 2 = ∫ p : Torus2 × Torus2, (f p.1 * f p.2) *
          (C j j p * C k k p + C j k p * C k j p) ∂((volume : Measure Torus2).prod volume) := by
  classical
  intro C
  choose Fpos hContPos hRepPos using fun ε (hε : 0 < ε) =>
    hI.exists_continuous_cutoffCurvatureResponse_initialInputs hκ hb hbT hq hρ hε
  let F (ε : ℝ) (x : Torus2) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
    if hε : 0 < ε then Fpos ε hε x i else 0
  have hCont (ε : ℝ) (hε : 0 < ε) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      Continuous (fun x => F ε x i) := by
    simpa only [F, dite_eq_left hε] using hContPos ε hε i
  have hRep (ε : ℝ) (hε : 0 < ε) (x : Torus2) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      (F ε x i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) i 0 b := by
    simpa only [F, dite_eq_left hε] using hRepPos ε hε x i
  obtain ⟨M, _, hM⟩ := hI.ae_tendsto_inner_cutoffCurvatureRows hκ b.coe_nonneg hbT hq
  let ν : Measure (Torus2 × Torus2) := (volume : Measure Torus2).prod volume
  let E (p : Torus2 × Torus2) := M ^ 2 * flatHeatEnvelope b (p.1 - p.2)
  have hPair (i l : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      ∀ᵐ p ∂ν,
        Tendsto (fun z : ℝ × ℝ => ⟪F z.1 p.1 i, F z.2 p.2 l⟫_ℝ)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (C i l p)) ∧
        ∀ ε δ, 0 < ε → 0 < δ → |⟪F ε p.1 i, F δ p.2 l⟫_ℝ| ≤ E p := by
    filter_upwards [hM i l] with p hp
    exact hp ρ ρ hρ hρ (fun ε => F ε p.1) (fun δ => F δ p.2)
      (fun ε hε i => hRep ε hε p.1 i) (fun δ hδ i => hRep δ hδ p.2 i)
  have hE : Integrable (fun p => E p ^ 2) ν :=
    ((memLp_and_integral_sq_sub_prod_torus
      (memLp_flatHeatEnvelope b.coe_nonneg)).1.const_mul _).integrable_sq
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)
  have hBnd : ∀ᶠ z : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᵐ p ∂ν,
      |⟪F z.1 p.1 j, F z.2 p.2 j⟫_ℝ| ≤ E p ∧ |⟪F z.1 p.1 k, F z.2 p.2 k⟫_ℝ| ≤ E p ∧
      |⟪F z.1 p.1 j, F z.2 p.2 k⟫_ℝ| ≤ E p ∧ |⟪F z.1 p.1 k, F z.2 p.2 j⟫_ℝ| ≤ E p := by
    filter_upwards [hpos.prod_mk hpos] with z hz
    filter_upwards [hPair j j, hPair k k, hPair j k, hPair k j] with p hjj hkk hjk hkj
    exact ⟨hjj.2 _ _ hz.1 hz.2, hkk.2 _ _ hz.1 hz.2, hjk.2 _ _ hz.1 hz.2, hkj.2 _ _ hz.1 hz.2⟩
  obtain ⟨Z₀, hZ₀, hChaos, hNorm⟩ := hW.exists_tendsto_integral_smul_centeredPairLp_of_dominated
    (F := fun ε x => F ε x j) (G := fun ε x => F ε x k) hpos
    (fun ε hε => hCont ε hε j) (fun ε hε => hCont ε hε k) f
    (C j j) (C k k) (C j k) (C k j) E hE
    ((hPair j j).mono fun _ hp => hp.1) ((hPair k k).mono fun _ hp => hp.1)
    ((hPair j k).mono fun _ hp => hp.1) ((hPair k j).mono fun _ hp => hp.1) hBnd
  exact ⟨F, Z₀, hCont, hRep, hZ₀, hChaos, hNorm⟩

end ActualTestedCurvaturePair

end YangMillsGlobal

end

/-! ## Profile independence of the tested curvature Wick limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

section ProfileIndependence

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Same-noise profile independence: for two mollifier profiles `ρ`, `σ` and the actual
cutoff curvature rows of each, the spatially tested centered pairs converge to one common
second-chaos limit, whose squared norm is the uncut covariance formula. -/
theorem IsInitialClassFlow.tendsto_testedCutoffCurvatureCenteredPair_profile_indep
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ σ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)))
    {F G : ℝ → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤)}
    (hF : ∀ ε, 0 < ε → ∀ x i, (F ε x i : Lp (OneFormVal 𝔤) 2
        (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) i 0 b)
    (hG : ∀ ε, 0 < ε → ∀ x i, (G ε x i : Lp (OneFormVal 𝔤) 2
        (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps σ ε ((b : ℝ) - r) • q r y b x) i 0 b) :
    let C (i l : Fin (Module.finrank ℝ (OneFormVal 𝔤))) (p : Torus2 × Torus2) :=
      ∫ z : ℝ × Torus2, ⟪cylindricalKernelRow (fun r y => q r y b p.1) i z,
          cylindricalKernelRow (fun r y => q r y b p.2) l z⟫_ℝ
        ∂(((volume : Measure ℝ).restrict (Ioo 0 (b : ℝ))).prod (volume : Measure Torus2))
    ∃ Z₀ : Lp ℝ 2 P,
      Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp (F ε x j) (F ε x k))
        (𝓝[>] (0 : ℝ)) (𝓝 Z₀) ∧
      Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp (G ε x j) (G ε x k))
        (𝓝[>] (0 : ℝ)) (𝓝 Z₀) ∧
      Z₀ ∈ hW.secondChaos ∧
      ‖Z₀‖ ^ 2 = ∫ p : Torus2 × Torus2, (f p.1 * f p.2) *
          (C j j p * C k k p + C j k p * C k j p) ∂((volume : Measure Torus2).prod volume) := by
  intro C
  obtain ⟨M, _, hM⟩ := hI.ae_tendsto_inner_cutoffCurvatureRows hκ b.coe_nonneg hbT hq
  let ν : Measure (Torus2 × Torus2) := (volume : Measure Torus2).prod volume
  let E (p : Torus2 × Torus2) := M ^ 2 * flatHeatEnvelope b (p.1 - p.2)
  have hE : Integrable (fun p => E p ^ 2) ν :=
    ((memLp_and_integral_sq_sub_prod_torus
      (memLp_flatHeatEnvelope b.coe_nonneg)).1.const_mul _).integrable_sq
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)
  -- actual rows are unique in `L²`, hence equal to the continuous representatives
  have hCont : ∀ τ : ℝ → ℝ, τ ∈ mollifierClass →
      ∀ U : ℝ → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ ε, 0 < ε → ∀ x i, (U ε x i : Lp (OneFormVal 𝔤) 2
          (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps τ ε ((b : ℝ) - r) • q r y b x) i 0 b) →
      ∀ ε, 0 < ε → ∀ i, Continuous (fun x => U ε x i) := by
    intro τ hτ U hU ε hε i
    obtain ⟨U', hU'c, hU'r⟩ :=
      hI.exists_continuous_cutoffCurvatureResponse_initialInputs hκ hb hbT hq hτ hε
    have hEq : (fun x => U ε x i) = fun x => U' x i :=
      funext fun x => Subtype.ext (Lp.ext ((hU ε hε x i).trans (hU'r x i).symm))
    rw [hEq]
    exact hU'c i
  -- mixed Gram convergence for any two profiles
  have hGram : ∀ τ₁ τ₂ : ℝ → ℝ, τ₁ ∈ mollifierClass → τ₂ ∈ mollifierClass →
      ∀ U U' : ℝ → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ ε, 0 < ε → ∀ x i, (U ε x i : Lp (OneFormVal 𝔤) 2
          (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps τ₁ ε ((b : ℝ) - r) • q r y b x) i 0 b) →
      (∀ ε, 0 < ε → ∀ x i, (U' ε x i : Lp (OneFormVal 𝔤) 2
          (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps τ₂ ε ((b : ℝ) - r) • q r y b x) i 0 b) →
      Tendsto (fun e : ℝ × ℝ =>
          ⟪∫ x, f x • hW.centeredPairLp (U e.1 x j) (U e.1 x k),
            ∫ y, f y • hW.centeredPairLp (U' e.2 y j) (U' e.2 y k)⟫_ℝ)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 (∫ p : Torus2 × Torus2, (f p.1 * f p.2) *
          (C j j p * C k k p + C j k p * C k j p) ∂((volume : Measure Torus2).prod volume))) := by
    intro τ₁ τ₂ h₁ h₂ U U' hU hU'
    have hPair (i m : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
        ∀ᵐ p ∂ν,
          Tendsto (fun z : ℝ × ℝ => ⟪U z.1 p.1 i, U' z.2 p.2 m⟫_ℝ)
            (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (C i m p)) ∧
          ∀ ε δ, 0 < ε → 0 < δ → |⟪U ε p.1 i, U' δ p.2 m⟫_ℝ| ≤ E p := by
      filter_upwards [hM i m] with p hp
      exact hp τ₁ τ₂ h₁ h₂ (fun ε => U ε p.1) (fun δ => U' δ p.2)
        (fun ε hε i => hU ε hε p.1 i) (fun δ hδ i => hU' δ hδ p.2 i)
    have hBnd : ∀ᶠ z : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᵐ p ∂ν,
        |⟪U z.1 p.1 j, U' z.2 p.2 j⟫_ℝ| ≤ E p ∧ |⟪U z.1 p.1 k, U' z.2 p.2 k⟫_ℝ| ≤ E p ∧
        |⟪U z.1 p.1 j, U' z.2 p.2 k⟫_ℝ| ≤ E p ∧ |⟪U z.1 p.1 k, U' z.2 p.2 j⟫_ℝ| ≤ E p := by
      filter_upwards [hpos.prod_mk hpos] with z hz
      filter_upwards [hPair j j, hPair k k, hPair j k, hPair k j] with p hjj hkk hjk hkj
      exact ⟨hjj.2 _ _ hz.1 hz.2, hkk.2 _ _ hz.1 hz.2, hjk.2 _ _ hz.1 hz.2,
        hkj.2 _ _ hz.1 hz.2⟩
    exact hW.tendsto_inner_integral_smul_centeredPairLp_of_dominated
      (Fρ := fun ε x => U ε x j) (Gρ := fun ε x => U ε x k)
      (Fσ := fun ε x => U' ε x j) (Gσ := fun ε x => U' ε x k) hpos hpos
      (fun ε hε => hCont τ₁ h₁ U hU ε hε j) (fun ε hε => hCont τ₁ h₁ U hU ε hε k)
      (fun ε hε => hCont τ₂ h₂ U' hU' ε hε j) (fun ε hε => hCont τ₂ h₂ U' hU' ε hε k) f f
      (C j j) (C k k) (C j k) (C k j) E hE
      ((hPair j j).mono fun _ hp => hp.1) ((hPair k k).mono fun _ hp => hp.1)
      ((hPair j k).mono fun _ hp => hp.1) ((hPair k j).mono fun _ hp => hp.1) hBnd
  obtain ⟨Z₀, hZF, hZG, hNorm⟩ := exists_tendsto_eq_of_gram_tendsto
    (X := fun ε => ∫ x, f x • hW.centeredPairLp (F ε x j) (F ε x k))
    (Y := fun ε => ∫ x, f x • hW.centeredPairLp (G ε x j) (G ε x k))
    (hGram ρ ρ hρ hρ F F hF hF) (hGram σ σ hσ hσ G G hG hG) (hGram ρ σ hρ hσ F G hF hG)
  refine ⟨Z₀, hZF, hZG, ?_, hNorm⟩
  have hclosed : IsClosed (hW.secondChaos : Set (Lp ℝ 2 P)) :=
    Submodule.isClosed_topologicalClosure _
  refine hclosed.mem_of_tendsto hZF ?_
  filter_upwards [hpos] with ε hε
  exact hW.integral_smul_centeredPairLp_mem_secondChaos
    (hCont ρ hρ F hF ε hε j) (hCont ρ hρ F hF ε hε k) f

end ProfileIndependence

end YangMillsGlobal

end
