/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Stochastic.ShiftedLinearField

import Mathlib.MeasureTheory.Function.L2Space
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.RefinedUhWeighted
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.HigherCovariantCommutation
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughComparison

/-!
# Deterministic curl estimates for the smooth-background expectation bound

Internal helpers for issue #107 and `Yang-Mills_Global.tex` L12450–12461.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12499–12517): the heat-weighted energy of the covariant curvature gradient,
`∫_a^b ∫ p_{t-s}(x - y) Σ_i |∇_{B,i} F_B(s, y)|² dy ds`, as an extended real. -/
noncomputable abbrev curlGradientHeatWeight (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (a b t : ℝ) (x : Torus2) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) *
    ∑ i : Fin 2, ENNReal.ofReal (twoFormNorm
      (covDTwoForm S.bracket (B s) i (curvature S (B s)) y)) ^ 2

/-- Internal (L12509–12517): the exponential growth factor
`exp(4 ‖[·,·]‖ ∫_a^b sup_z |F_{B,01}(r, z)| dr)` of the correction terms. -/
noncomputable abbrev curlCorrectionGrowth (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (a b : ℝ) : ℝ :=
  Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in a..b, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)

/-- Internal (L12509–12517): the time weight `(σ - a)^{4/3} (t - σ)^{-1/3}` of the early
correction slab. -/
noncomputable abbrev curlEarlyWeight (a σ t : ℝ) : ℝ :=
  (σ - a) ^ (4 / 3 : ℝ) * (t - σ) ^ (-(1 / 3) : ℝ)

/-- Internal (L12509–12517): the time weight `(σ - a)^{1/2} (t - σ)^{1/2}` of the late
correction slab. -/
noncomputable abbrev curlLateWeight (a σ t : ℝ) : ℝ :=
  (σ - a) ^ (1 / 2 : ℝ) * (t - σ) ^ (1 / 2 : ℝ)

/-- Internal (L12492–12508). Propagate the scalar Duhamel solution from the
interior time `σ` once its forcing vanishes. Use
`isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift` and
`eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn` in
`YMFlow/RoughBackgroundScalarDuhamel.lean`, with its integrability wrapper. The
forcing integral on `[σ,t]` vanishes. -/
theorem integral_isCovHeatKernel_bracket_shift_eq_propagation
    (S : YMHSetting n 𝔤 V) {a σ t : ℝ} (haσ : a < σ) (hσt : σ < t) (ht : t ≤ a + 2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    (hfzero : ∀ r ∈ Icc σ (a + 2), f r = 0) (x : Torus2) :
    (∫ r in a..t, ∫ y, p (r - a) y (t - a) x (f r y)) =
      ∫ z, p (σ - a) z (t - a) x
        (∫ r in a..σ, ∫ y, p (r - a) y (σ - a) z (f r y)) := by
  have hv := (isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift S hB hp hf).comp_const_add a
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsub : Icc (σ - a) (t - a) ⊆ (fun τ => a + τ) ⁻¹' Icc a (a + 2) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hv' : IsClassicalSolOn (fun τ φ y => covLap S.bracket (B (a + τ)) φ y + f (a + τ) y)
      (Icc (σ - a) (t - a))
      (fun τ x => ∫ s in a..a + τ, ∫ y, p (s - a) y (a + τ - a) x (f s y)) :=
    ⟨hv.1.mono (fun z hz => ⟨hsub hz.1, hz.2⟩), fun r hr => hv.2 r (interior_mono hsub hr)⟩
  have hfc : ContinuousOn (fun z : ℝ × Torus2 => f (a + z.1) z.2)
      (Icc (σ - a) (t - a) ×ˢ univ) := by
    have htime : Continuous (fun z : ↥(Icc (σ - a) (t - a) ×ˢ (univ : Set Torus2)) =>
        a + z.val.1) := continuous_const.add (continuous_fst.comp continuous_subtype_val)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_torusLift_slab hf.continuousOn).comp
      ((htime.subtype_mk (fun z =>
        show a + z.val.1 ∈ Icc a (a + 2) from @hsub z.val.1 z.property.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have key := eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn S hB' hp
    (sub_pos.mpr haσ) (sub_lt_sub_right hσt a) (by linarith) hfc hv' x
  have hzero : (∫ s in σ - a..t - a, ∫ y, p s y (t - a) x (f (a + s) y)) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le (by linarith)] at hs
    rw [hfzero (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simp
  simp only [hzero, add_zero, add_sub_cancel] at key
  exact key

private theorem setIntegral_fst_preimage_Ioc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {F : ℝ × Torus2 → ℝ}
    (hF : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F (z.1, torusProj z.2))
      (Icc a b ×ˢ univ)) :
    (∫ z in Prod.fst ⁻¹' Ioc a b, F z) = ∫ r in a..b, ∫ y, F (r, y) := by
  have hFc : ContinuousOn F (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_torusLift_slab (f := fun r y => F (r, y)) hF).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  rw [← prod_univ, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    intervalIntegral.integral_of_le hab]
  apply integral_prod
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

/-- Internal (L12499–12508). The curl-forcing contribution has an absolute
constant. The spatial curl of the test is zero after its support. Apply
`integral_isCovHeatKernel_bracket_shift_eq_propagation` and
`exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le` in shifted time, then
use Fubini for the smooth compactly supported test. -/
theorem norm_sq_curlForcing_duhamel_shift_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ},
      a < σ → σ < t → t ≤ a + 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc a (a + 2)) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤},
      IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p →
      ∀ (x : Torus2) (h : ℝ × Torus2 → OneFormVal 𝔤),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c d : ℝ, a < c → d < σ → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      ‖∫ r in a..t, ∫ y, p (r - a) y (t - a) x
        (covariantCurl S (B r) (fun y' => h (r, y')) y)‖ ^ 2 ≤
        C * (t - σ)⁻¹ * ∫ z in Prod.fst ⁻¹' Ioc a σ, ‖h z‖ ^ 2 := by
  obtain ⟨C, hC, hestimate⟩ :=
    exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le (𝔤 := 𝔤) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S a σ t haσ hσt ht B hB p hp x h hh c d _ hdσ hsupp
  let f (r : ℝ) (y : Torus2) := covariantCurl S (B r) (fun y' => h (r, y')) y
  have hhj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2) j) (Icc a (a + 2) ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hh.contDiffOn
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ) :=
    (Proofs.contDiffOn_covD_torusLift S.bracket (by linarith) (m := (⊤ : ℕ∞)) hB.1
      (u := fun r y => h (r, y) 1) (by simpa using hhj 1) 0).sub
      (Proofs.contDiffOn_covD_torusLift S.bracket (by linarith) (m := (⊤ : ℕ∞)) hB.1
        (u := fun r y => h (r, y) 0) (by simpa using hhj 0) 1)
  have hfzero : ∀ r ∈ Icc σ (a + 2), f r = 0 := by
    intro r hr
    have hz (y : Torus2) : h (r, y) = 0 :=
      hsupp (r, y) (fun hmem => (hdσ.trans_le hr.1).not_ge hmem.2)
    funext y
    simp [f, covariantCurl, covD, torusPartial, hz]
  let u (τ : ℝ) (y : Torus2) := ∫ r in a..a + τ, ∫ z, p (r - a) z (a + τ - a) y (f r z)
  have hsub : Icc 0 (σ - a) ⊆ (fun τ => a + τ) ⁻¹' Icc a (a + 2) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hv := (isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift S hB hp hf).comp_const_add a
  have hu : IsClassicalSolOn
      (fun τ φ y => covLap S.bracket (B (a + τ)) φ y +
        covariantCurl S (B (a + τ)) (fun z => h (a + τ, z)) y) (Icc 0 (σ - a)) u :=
    ⟨hv.1.mono (fun z hz => ⟨hsub hz.1, hz.2⟩), fun r hr => hv.2 r (interior_mono hsub hr)⟩
  have hBshift := (hB.comp_const_add a).1
  have hBslice (r : ℝ) (hr : r ∈ Ioo (σ - a) (t - a)) :
      ContDiff ℝ 1 (B (a + r) ∘ torusProj) := by
    have hr' : a + r ∈ Icc a (a + 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact (contDiff_torusLift_slice hB.1 hr').of_le (by simp)
  have hbound := hestimate S (a := 0) (σ := σ - a) (t := t - a) (B := fun r => B (a + r))
    (h := fun r y => h (a + r, y)) (sub_nonneg.mpr haσ.le) (sub_pos.mpr haσ)
    (sub_lt_sub_right hσt a) (by linarith) (by linarith)
    (hBshift.mono (fun z hz => ⟨hsub hz.1, hz.2⟩))
    (hh.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).contDiffOn
    hu (fun y => by simp [u]) hp hBslice x
  have hFubini := setIntegral_fst_preimage_Ioc_eq_intervalIntegral haσ.le
    (F := fun z => ‖h z‖ ^ 2) ((hh.continuous.norm.pow 2).continuousOn)
  have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := σ - a)
    (f := fun r => ∫ y : Torus2, ‖h (r, y)‖ ^ 2) a
  simp only [add_zero, add_sub_cancel] at hshift
  rw [hshift, ← hFubini, sub_sub_sub_cancel_right, div_eq_mul_inv] at hbound
  change ‖∫ r in a..t, ∫ y, p (r - a) y (t - a) x (f r y)‖ ^ 2 ≤ _
  rw [integral_isCovHeatKernel_bracket_shift_eq_propagation S haσ hσt ht hB hp hf hfzero x]
  simpa only [u, add_sub_cancel] using hbound

private theorem d3_integral_sq_fst_preimage {E : Type*} [NormedAddCommGroup E]
    {a σ : ℝ} (haσ : a ≤ σ)
    {h : ℝ × Torus2 → E} (hh : ContinuousOn h (Icc a σ ×ˢ univ)) :
    (∫ r in a..σ, ∫ y, ‖h (r, y)‖ ^ 2) =
      ∫ z in Prod.fst ⁻¹' Ioc a σ, ‖h z‖ ^ 2 := by
  rw [show Prod.fst ⁻¹' Ioc a σ = Ioc a σ ×ˢ (univ : Set Torus2) by
    ext z
    simp]
  rw [intervalIntegral.integral_of_le haσ, Measure.volume_eq_prod,
    ← Measure.restrict_prod_eq_prod_univ]
  symm
  apply integral_prod
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  exact ((hh.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem d3_continuousOn_of_lift {E : Type*} [TopologicalSpace E]
    {J : Set ℝ} {f : ℝ × Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f (z.1, torusProj z.2)) (J ×ˢ univ)) :
    ContinuousOn f (J ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab (f := fun s y => f (s, y)) hf).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

private theorem d3_heat_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b e t : ℝ} (hbe : b < e) (het : e ≤ t) (x : Torus2)
    {D U : ℝ × Torus2 → ℝ} (hD : ContinuousOn D (Icc b e ×ˢ univ))
    (hU : ContinuousOn U (Icc b e ×ˢ univ)) (hD₀ : ∀ z, 0 ≤ D z) (hU₀ : ∀ z, 0 ≤ U z)
    {J : ℝ → E} (hJ : IntervalIntegrable J volume b e) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ s ∈ Ioo b e, ‖J s‖ ≤ A *
      ∫ y, torusHeatKernel (t - s) (x - y) * D (s, y) * U (s, y)) :
    let W := ∫⁻ s in Icc b e, ∫⁻ y,
      ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) * ENNReal.ofReal (D (s, y) ^ 2)
    W < ⊤ ∧ IntervalIntegrable (fun s => ∫ y, torusHeatKernel (t - s) (x - y) * U (s, y) ^ 2)
      volume b e ∧
    ‖∫ s in b..e, J s‖ ≤ Real.sqrt (A ^ 2 * W.toReal *
      ∫ s in b..e, ∫ y, torusHeatKernel (t - s) (x - y) * U (s, y) ^ 2) := by
  intro W
  let K (z : ℝ × Torus2) := torusHeatKernel (t - z.1) (x - z.2)
  let μ := (volume.restrict (Ioo b e)).prod (volume : Measure Torus2)
  have hμ : μ = volume.restrict (Ioo b e ×ˢ (univ : Set Torus2)) := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hmem : ∀ᵐ z ∂μ, z ∈ Ioo b e ×ˢ (univ : Set Torus2) :=
    hμ ▸ ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hK₀ (z : ℝ × Torus2) (hz : z.1 ∈ Ioo b e) : 0 ≤ K z :=
    (torusHeatKernel_pos (sub_pos.mpr (hz.2.trans_le het)) _).le
  have hK : ContinuousOn K (Ioo b e ×ˢ univ) :=
    (d3_continuousOn_of_lift (f := fun z => torusHeatKernel z.1 z.2)
      contDiffOn_torusHeatKernel_lift.continuousOn).comp
      (((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd) :
        Continuous (fun z : ℝ × Torus2 => (t - z.1, x - z.2))).continuousOn)
      (fun z hz => ⟨sub_pos.mpr (hz.1.2.trans_le het), mem_univ _⟩)
  have hKm : AEStronglyMeasurable K μ := by
    rw [hμ]
    exact hK.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hKi : Integrable K μ := by
    apply (integrable_prod_iff hKm).mpr
    have he' := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := b) (b := e))
    refine ⟨he'.mono fun s hs => ?_, (integrable_const (1 : ℝ)).congr ?_⟩
    · exact ((continuous_torusHeatKernel (sub_pos.mpr (hs.2.trans_le het))).comp
        (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    · filter_upwards [he'] with s hs
      simp_rw [Real.norm_of_nonneg (hK₀ (s, _) hs)]
      have hlag := sub_pos.mpr (hs.2.trans_le het)
      simp only [K, ← neg_sub _ x, torusHeatKernel_neg hlag]
      rw [integral_sub_right_eq_self, integral_torusHeatKernel hlag]
  have hmul {f : ℝ × Torus2 → ℝ} (hf : ContinuousOn f (Icc b e ×ˢ univ)) :
      Integrable (fun z => K z * f z) μ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
    refine (hKi.const_mul M).mono' ?_ ?_
    · rw [hμ]
      exact (hK.mul (hf.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · filter_upwards [hmem] with z hz
      rw [norm_mul, Real.norm_of_nonneg (hK₀ z hz.1), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩) (hK₀ z hz.1)
  have hDi := hmul (f := fun z => D z ^ 2) (hD.pow 2)
  have hUi := hmul (f := fun z => U z ^ 2) (hU.pow 2)
  have hDUi : Integrable (fun z => K z * D z * U z) μ := by
    simpa only [mul_assoc] using hmul (f := fun z => D z * U z) (hD.mul hU)
  have hconv {f : ℝ × Torus2 → ℝ} (hf : Integrable f μ) :
      (∫ s in b..e, ∫ y, f (s, y)) = ∫ z, f z ∂μ := by
    rw [integral_prod _ hf, intervalIntegral.integral_of_le hbe.le, restrict_Ioo_eq_restrict_Ioc]
  have hW : W = ENNReal.ofReal (∫ z, K z * D z ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hDi
      (hmem.mono fun z hz => mul_nonneg (hK₀ z hz.1) (sq_nonneg _)),
      lintegral_prod _ hDi.aemeasurable.ennreal_ofReal]
    dsimp only [W]
    rw [← restrict_Ioo_eq_restrict_Icc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    apply lintegral_congr
    intro y
    exact (ENNReal.ofReal_mul (hK₀ (s, y) hs)).symm
  have hJDU : IntervalIntegrable (fun s => ∫ y, K (s, y) * D (s, y) * U (s, y)) volume b e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbe.le).mpr hDUi.integral_prod_left
  refine ⟨by rw [hW]; exact ENNReal.ofReal_lt_top,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbe.le).mpr
    hUi.integral_prod_left, ?_⟩
  let f := fun z => Real.sqrt (K z) * D z
  let g := fun z => Real.sqrt (K z) * U z
  have hroot {v : ℝ × Torus2 → ℝ} (hv : ContinuousOn v (Icc b e ×ˢ univ))
      (hi : Integrable (fun z => K z * v z ^ 2) μ) :
      MemLp (fun z => Real.sqrt (K z) * v z) 2 μ ∧
      (∫ z, (Real.sqrt (K z) * v z) ^ (2 : ℝ) ∂μ) = ∫ z, K z * v z ^ 2 ∂μ := by
    have heq : (fun z => (Real.sqrt (K z) * v z) ^ 2) =ᵐ[μ]
        (fun z => K z * v z ^ 2) := hmem.mono fun z hz => by
      change (Real.sqrt (K z) * v z) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hK₀ z hz.1)]
    refine ⟨(memLp_two_iff_integrable_sq_norm ?_).mpr ?_, ?_⟩
    · rw [hμ]
      exact (hK.sqrt.mul (hv.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · simpa only [Real.norm_eq_abs, sq_abs] using hi.congr heq.symm
    · simp only [Real.rpow_two]
      exact integral_congr_ae heq
  obtain ⟨hf, hf₂⟩ := hroot hD hDi
  obtain ⟨hg, hg₂⟩ := hroot hU hUi
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) Real.HolderConjugate.two_two
    (ae_of_all μ fun z => mul_nonneg (Real.sqrt_nonneg _) (hD₀ z))
    (ae_of_all μ fun z => mul_nonneg (Real.sqrt_nonneg _) (hU₀ z))
    (by simpa using hf) (by simpa using hg)
  have hcross : (∫ z, f z * g z ∂μ) = ∫ z, K z * D z * U z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with z hz
    dsimp only [f, g]
    rw [show Real.sqrt (K z) * D z * (Real.sqrt (K z) * U z) =
      (Real.sqrt (K z)) ^ 2 * D z * U z by ring, Real.sq_sqrt (hK₀ z hz.1)]
  have hreal : W.toReal = ∫ z, K z * D z ^ 2 ∂μ := by
    rw [hW, ENNReal.toReal_ofReal (integral_nonneg_of_ae
      (hmem.mono fun z hz => mul_nonneg (hK₀ z hz.1) (sq_nonneg _)))]
  calc
    _ ≤ ∫ s in b..e, ‖J s‖ := intervalIntegral.norm_integral_le_integral_norm hbe.le
    _ ≤ ∫ s in b..e, A * ∫ y, K (s, y) * D (s, y) * U (s, y) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hbe.le hJ.norm (hJDU.const_mul _) hbound
    _ = A * ∫ z, K z * D z * U z ∂μ := by rw [intervalIntegral.integral_const_mul, hconv hDUi]
    _ ≤ A * (Real.sqrt W.toReal * Real.sqrt (∫ z, K z * U z ^ 2 ∂μ)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [← hcross, hreal]
      simpa only [f, g, hf₂, hg₂, ← Real.sqrt_eq_rpow] using hcs
    _ = _ := by
      rw [hconv hUi, Real.sqrt_mul (mul_nonneg (sq_nonneg A) ENNReal.toReal_nonneg),
        Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, mul_assoc]

private theorem d3_heat_holder {L τ l : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hl : 0 < l) (hl' : l < 1) (x : Torus2)
    {v : Torus2 → ℝ} (hv : Continuous v) (hv₀ : ∀ y, 0 ≤ v y)
    (hK : ∀ r : ℝ, 1 ≤ r →
      (∫ y, torusHeatKernel τ (x - y) ^ r) ^ (1 / r) ≤ (L / τ) ^ (1 - 1 / r)) :
    (∫ y, torusHeatKernel τ (x - y) * v y ^ 2) ≤
      L ^ l * τ ^ (-l) * (∫ y, v y ^ (2 / l)) ^ l := by
  have hden : 0 < 1 - l := by linarith
  have hp : 1 < 1 / (1 - l) := (lt_div_iff₀ hden).2 (by linarith)
  have hconj : (1 / (1 - l)).HolderConjugate (1 / l) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simp only [one_div, inv_inv]
    ring
  have hk : Continuous (fun y => torusHeatKernel τ (x - y)) :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (g := fun y => v y ^ 2) hconj
    (ae_of_all volume fun y => (torusHeatKernel_pos hτ (x - y)).le)
    (ae_of_all volume fun y => sq_nonneg (v y))
    (hk.memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hv.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _))
  have hvpow (y : Torus2) : (v y ^ (2 : ℕ)) ^ (1 / l) = v y ^ (2 / l) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hv₀ y)]
    congr 1
    ring
  have hrec : 1 / (1 / (1 - l)) = 1 - l := by simp
  rw [hrec, show 1 / (1 / l) = l by simp] at h
  simp only [hvpow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (integral_nonneg fun y => Real.rpow_nonneg (hv₀ y) _) _))
  have hh := hK (1 / (1 - l)) hp.le
  rw [hrec, show 1 - (1 - l) = l by ring, Real.div_rpow hL.le hτ.le] at hh
  rwa [Real.rpow_neg hτ.le, ← div_eq_mul_inv]

private theorem d3_smoothing_root {I C G d E p : ℝ}
    (hI : 0 ≤ I) (hC : 0 ≤ C) (hG : 0 ≤ G) (hd : 0 ≤ d) (hE : 0 ≤ E) (hp : 0 < p)
    (h : I ≤ (C * G * d ^ (1 / p)) ^ p * E ^ (p / 2)) :
    I ^ (2 / p) ≤ C ^ 2 * G ^ 2 * d ^ (2 / p) * E := by
  refine (Real.rpow_le_rpow hI h (by positivity : 0 ≤ 2 / p)).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (C * G * d ^ (1 / p)) ^ p)
    (Real.rpow_nonneg hE _), ← Real.rpow_mul (by positivity : 0 ≤ C * G * d ^ (1 / p)),
    ← Real.rpow_mul hE, show p * (2 / p) = 2 by field_simp,
    show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one, Real.rpow_two, mul_pow, mul_pow,
    ← Real.rpow_two (d ^ (1 / p)), ← Real.rpow_mul hd, show 1 / p * 2 = 2 / p by ring]

private theorem d3_early_slab {a σ t A : ℝ} (haσ : a < σ) (hσt : σ < t) (hA : 0 ≤ A)
    {J : ℝ → ℝ} (hJ : IntervalIntegrable J volume a σ)
    (h : ∀ s ∈ Ioo a σ, J s ≤ A * (t - s) ^ (-(1 / 3) : ℝ)) :
    (∫ s in a..σ, J s) ≤ A * ((σ - a) * (t - σ) ^ (-(1 / 3) : ℝ)) := by
  have hlag := sub_pos.mpr hσt
  calc
    _ ≤ ∫ _ in a..σ, A * (t - σ) ^ (-(1 / 3) : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo haσ.le hJ (intervalIntegrable_const) fun s hs =>
        (h s hs).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hlag (by linarith [hs.2]) (by norm_num)) hA)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem d3_late_slab {σ t A : ℝ} (hσt : σ < t)
    {J : ℝ → ℝ} (hJ : IntervalIntegrable J volume σ t)
    (h : ∀ s ∈ Ioo σ t, J s ≤ A * (t - s) ^ (-(1 / 2) : ℝ)) :
    (∫ s in σ..t, J s) ≤ A * (2 * (t - σ) ^ (1 / 2 : ℝ)) := by
  have hInt : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2) : ℝ)) volume σ t := by
    simpa only [sub_zero, sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - σ)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t |>.symm
  calc
    _ ≤ ∫ s in σ..t, A * (t - s) ^ (-(1 / 2) : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hσt.le hJ (hInt.const_mul _) h
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun s => s ^ (-(1 / 2) : ℝ)) t, sub_self,
        integral_rpow (Or.inl (by norm_num))]
      congr 1
      norm_num
      ring

/-- Internal (L12509–12517). Bound the two correction slabs after summing the
spatial components. Use scalar diamagnetism, the bracket op norm, Cauchy–Schwarz
against the heat weight and `twoFormNorm_covDTwoForm_curvature_eq_norm`. Apply
`weighted_L2_mul_le_of_holder`, `exists_torusHeatKernel_sub_integral_rpow_le` and
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le` with spatial
exponents 6 and 4. Both weighted gradient integrals are finite by compactness
and heat mass one. The scalar Duhamel integrability wrapper permits splitting
and summing the Bochner integrals. -/
theorem norm_correction_duhamel_shift_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤},
      a < σ → σ < t → t ≤ a + 2 → IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p →
      ∀ (x : Torus2) (h : ℝ × Torus2 → OneFormVal 𝔤),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c d : ℝ, a < c → d < σ → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      let u := fun s y => ∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))
      let g := fun (i : Fin 2) s y => (2 : ℝ) • S.bracket
        (covD S.bracket (B s) i (fun z => curvature S (B s) z 0 1) y) (u s y i)
      let correction := fun s => ∫ y, p (s - a) y (t - a) x (g 0 s y + g 1 s y)
      let E := ∫ z in Prod.fst ⁻¹' Ioc a σ, ‖h z‖ ^ 2
      let W₁ := curlGradientHeatWeight S B a σ t x
      let W₂ := curlGradientHeatWeight S B σ t t x
      (∀ s ∈ Ioo a t, ∀ i, Integrable (fun y => p (s - a) y (t - a) x (g i s y))) ∧
      (∀ i, IntervalIntegrable (fun s => ∫ y, p (s - a) y (t - a) x (g i s y)) volume a t) ∧
      IntervalIntegrable correction volume a t ∧ W₁ < ⊤ ∧ W₂ < ⊤ ∧
      ‖∫ s in a..σ, correction s‖ ≤
        Real.sqrt ((C * curlEarlyWeight a σ t * curlCorrectionGrowth S B a σ * W₁.toReal) * E) ∧
      ‖∫ s in σ..t, correction s‖ ≤
        Real.sqrt ((C * curlLateWeight a σ t * curlCorrectionGrowth S B a t * W₂.toReal) * E) := by
  obtain ⟨C₆, hC₆, hu₆⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) 6 (by norm_num)
  obtain ⟨C₄, hC₄, hu₄⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) 4 (by norm_num)
  obtain ⟨L, hL, hkernel⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let A₆ := L ^ (1 / 3 : ℝ) * C₆ ^ 2
  let A₄ := 2 * (L ^ (1 / 2 : ℝ) * C₄ ^ 2)
  let C := (2 * N) ^ 2 * (A₆ + A₄) + 1
  have hA₆ : 0 ≤ A₆ := by dsimp [A₆]; positivity
  have hA₄ : 0 ≤ A₄ := by dsimp [A₄]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a σ t B q p haσ hσt ht hB hq hp x h hh c d _ hdσ hsupport u g correction E W₁ W₂
  have hat := haσ.trans hσt
  have ha₂ : a < a + 2 := by linarith
  let Df (i : Fin 2) (z : ℝ × Torus2) :=
    covD S.bracket (B z.1) i (fun y => curvature S (B z.1) y 0 1) z.2
  let D (z : ℝ × Torus2) := Real.sqrt (∑ i : Fin 2, ‖Df i z‖ ^ 2)
  let U (z : ℝ × Torus2) := ‖u z.1 z.2‖
  let J := Icc a (a + 2) ×ˢ (univ : Set Torus2)
  have hu := isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift S hB hq
    (h := fun s y => h (s, y)) hh.contDiffOn
  have huc : ContinuousOn (fun z : ℝ × Torus2 => u z.1 z.2) J :=
    d3_continuousOn_of_lift hu.1.continuousOn
  have hU : ContinuousOn U J := huc.norm
  have hcurv := Proofs.contDiffOn_curvature_torusLift S ha₂ (m := (⊤ : ℕ∞)) hB.1 0 1
  have hDf (i : Fin 2) : ContinuousOn (Df i) J :=
    d3_continuousOn_of_lift (Proofs.contDiffOn_covD_torusLift S.bracket ha₂ (m := (⊤ : ℕ∞))
      hB.1 (u := fun r z => curvature S (B r) z 0 1) (by simpa using hcurv) i).continuousOn
  have hD : ContinuousOn D J :=
    (continuousOn_finsetSum _ fun i _ => ((hDf i).norm.pow 2)).sqrt
  have hg (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => g i z.1 z.2) J := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    exact (((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn (hDf i)).clm_apply
      (proj.continuous.comp_continuousOn huc)).const_smul (2 : ℝ))
  have hgi (i : Fin 2) :=
    integrable_intervalIntegrable_isCovHeatKernel_bracket_shift S hB hp (hg i) ⟨hat, ht⟩ x
  have hci : IntervalIntegrable correction volume a t :=
    (integrable_intervalIntegrable_isCovHeatKernel_bracket_shift S hB hp
      ((hg 0).add (hg 1)) ⟨hat, ht⟩ x).2
  have hpoint (s : ℝ) (hs : s ∈ Ioo a t) :
      ‖correction s‖ ≤ (2 * N) * ∫ y, torusHeatKernel (t - s) (x - y) * D (s, y) * U (s, y) := by
    let k (y : Torus2) := torusHeatKernel (t - s) (x - y)
    have hk : Continuous k :=
      (continuous_torusHeatKernel (sub_pos.mpr hs.2)).comp (continuous_const.sub continuous_id)
    have hslice : MapsTo (fun y : Torus2 => (s, y)) univ J :=
      fun y _ => ⟨⟨hs.1.le, hs.2.le.trans ht⟩, mem_univ y⟩
    have hS (i : Fin 2) (y : Torus2) : ‖g i s y‖ ≤ (2 * N) * (‖Df i (s, y)‖ * ‖u s y i‖) := by
      rw [show g i s y = (2 : ℝ) • S.bracket (Df i (s, y)) (u s y i) from rfl, norm_smul]
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        LinearMap.toContinuousBilinearMap_apply, N] using
        mul_le_mul_of_nonneg_left (S.bracket.toContinuousBilinearMap.le_opNorm₂
          (Df i (s, y)) (u s y i)) (by norm_num : (0 : ℝ) ≤ 2)
    have hsum (y : Torus2) : ‖g 0 s y + g 1 s y‖ ≤ (2 * N) * (D (s, y) * U (s, y)) := by
      refine (norm_add_le _ _).trans ((add_le_add (hS 0 y) (hS 1 y)).trans ?_)
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i : Fin 2 => ‖Df i (s, y)‖) (fun i : Fin 2 => ‖u s y i‖)
      rw [← PiLp.norm_sq_eq_of_L2 _ (u s y), Real.sqrt_sq (norm_nonneg _),
        Fin.sum_univ_two] at hcs
      exact hcs
    have hD' := (hD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => hslice (mem_univ y)))
    have hU' := (hU.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => hslice (mem_univ y)))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun y => ?_)
    · exact (continuous_const.mul ((hk.mul hD').mul hU')).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · have hK := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
        S.bracket S.inner_bracket_left hp
        (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) (by linarith : t - a ≤ 2)
        (fun r hr => (contDiff_torusLift_slice hB.1
          (show a + r ∈ Icc a (a + 2) from ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩)).of_le
          (by simp)) y x
      rw [sub_sub_sub_cancel_right] at hK
      refine ((p (s - a) y (t - a) x).le_opNorm _).trans
        ((mul_le_mul hK (hsum y) (norm_nonneg _) ((norm_nonneg _).trans hK)).trans_eq ?_)
      ring
  have hW (b e : ℝ) : curlGradientHeatWeight S B b e t x =
      ∫⁻ s in Icc b e, ∫⁻ y, ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) *
        ENNReal.ofReal (D (s, y) ^ 2) := by
    apply lintegral_congr
    intro s
    apply lintegral_congr
    intro y
    have hDsq : D (s, y) ^ 2 = ∑ i : Fin 2, ‖Df i (s, y)‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖Df i (s, y)‖)
    rw [hDsq]
    simp only [Fin.sum_univ_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), twoFormNorm_covDTwoForm_curvature_eq_norm, Df]
  let row (s : ℝ) := ∫ y, torusHeatKernel (t - s) (x - y) * U (s, y) ^ 2
  have hslab {b e : ℝ} (hbe : b < e) (hab : a ≤ b) (het : e ≤ t) :
      let W := curlGradientHeatWeight S B b e t x
      W < ⊤ ∧ IntervalIntegrable row volume b e ∧
        ‖∫ s in b..e, correction s‖ ≤ Real.sqrt ((2 * N) ^ 2 * W.toReal * ∫ s in b..e, row s) := by
    have hsub : Icc b e ×ˢ (univ : Set Torus2) ⊆ J :=
      prod_mono (Icc_subset_Icc hab (het.trans ht)) Subset.rfl
    simpa only [hW, row] using
      d3_heat_slab hbe het x (hD.mono hsub) (hU.mono hsub) (fun _ => Real.sqrt_nonneg _)
        (fun _ => norm_nonneg _) (hci.mono_set (by
          rw [uIcc_of_le hbe.le, uIcc_of_le hat.le]
          exact Icc_subset_Icc hab het)) (by dsimp [N]; positivity)
        (fun s hs => hpoint s ⟨hab.trans_lt hs.1, hs.2.trans_le het⟩)
  obtain ⟨hW₁, hi₁, hslab₁⟩ := hslab haσ le_rfl hσt.le
  obtain ⟨hW₂, hi₂, hslab₂⟩ := hslab hσt haσ.le le_rfl
  have hhc : ContinuousOn h (Icc a σ ×ˢ univ) := d3_continuousOn_of_lift hh.continuous.continuousOn
  have hE : 0 ≤ E := setIntegral_nonneg (measurable_fst measurableSet_Ioc) fun _ _ => sq_nonneg _
  have hclip (s : ℝ) (y : Torus2) : u s y =
      ∫ r in a..min s σ, ∫ z, q (r - a) z (s - a) y (h (r, z)) := by
    rcases le_total s σ with hs | hs
    · simp only [min_eq_left hs, u]
    · dsimp only [u]
      rw [min_eq_right hs, intervalIntegral.integral_of_le (haσ.le.trans hs),
        intervalIntegral.integral_of_le haσ.le]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right hs) fun r hr => ?_
      have hσr : σ < r := lt_of_not_ge fun h => hr.2 ⟨hr.1.1, h⟩
      have hz (z : Torus2) : h (r, z) = 0 :=
        hsupport (r, z) fun hr' => (hdσ.trans hσr).not_ge hr'.2
      simp only [hz, map_zero, integral_zero]
  let F (s : ℝ) := ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖
  let G (s : ℝ) := Real.exp (2 * N * ∫ r in a..s, F r)
  have hGsq (s : ℝ) : G s ^ 2 = curlCorrectionGrowth S B a s := by
    dsimp only [G, N, F, curlCorrectionGrowth]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  obtain ⟨hF, hFle⟩ := continuousOn_iSup_norm_torus_slab
    (F := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1) hcurv.continuousOn)
  have hGmono {s b : ℝ} (hs : a ≤ s) (hsb : s ≤ b) (hb : b ≤ a + 2) :
      G s ≤ G b := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
    exact intervalIntegral.integral_mono_interval le_rfl hs hsb
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (norm_nonneg _).trans (hFle r ⟨hr.1.le, hr.2.trans hb⟩ 0))
      ((hF.mono (Icc_subset_Icc_right hb)).intervalIntegrable_of_Icc (hs.trans hsb))
  have hrow {l Cₚ s b : ℝ} (hl : 0 < l) (hl' : l < 1) (hCₚ : 0 < Cₚ)
      (hs : s ∈ Ioo a t) (hsb : s ≤ b) (hb₂ : b ≤ a + 2)
      (hLp : (∫ y, U (s, y) ^ (2 / l)) ≤
        (Cₚ * G s * (min s σ - a) ^ (1 / (2 / l))) ^ (2 / l) * E ^ ((2 / l) / 2)) :
      row s ≤ (L ^ l * Cₚ ^ 2 * curlCorrectionGrowth S B a b *
        (min s σ - a) ^ l * E) * (t - s) ^ (-l) := by
    have hlag := sub_pos.mpr hs.2
    have hUc : Continuous (fun y => U (s, y)) :=
      hU.comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨⟨hs.1.le, hs.2.le.trans ht⟩, mem_univ y⟩)
    have hroot := d3_smoothing_root (integral_nonneg fun _ => by dsimp [U]; positivity)
      hCₚ.le (Real.exp_pos _).le (sub_nonneg.mpr (le_min hs.1.le haσ.le)) hE
      (div_pos (by norm_num : (0 : ℝ) < 2) hl) hLp
    rw [show 2 / (2 / l) = l by field_simp] at hroot
    have hroot' := hroot.trans (show _ ≤ Cₚ ^ 2 * G b ^ 2 * (min s σ - a) ^ l * E from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
          (hGmono hs.1.le hsb hb₂) 2) (sq_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr (le_min hs.1.le haσ.le)) _)) hE)
    rw [hGsq] at hroot'
    exact (d3_heat_holder hL hlag hl hl' x hUc (fun _ => norm_nonneg _)
      (hkernel _ hlag (by linarith [hs.1]) x).2).trans
      ((mul_le_mul_of_nonneg_left hroot' (by positivity)).trans_eq (by ring))
  have hEeq := d3_integral_sq_fst_preimage haσ.le hhc
  have hrow₁ : (∫ s in a..σ, row s) ≤ A₆ * curlEarlyWeight a σ t *
      curlCorrectionGrowth S B a σ * E := by
    refine (d3_early_slab haσ hσt (A := A₆ * curlCorrectionGrowth S B a σ *
      (σ - a) ^ (1 / 3 : ℝ) * E) (by dsimp only [curlCorrectionGrowth]; positivity) hi₁
      fun s hs => ?_).trans_eq ?_
    · have h := hu₆ S (h := fun r z => h (r, z)) hB hq haσ hs.1
        (hs.2.le.trans (hσt.le.trans ht)) hhc
      simp only [← hclip, hEeq] at h
      have h' := hrow (l := 1 / 3) (Cₚ := C₆) (b := σ) (by norm_num) (by norm_num) hC₆
        ⟨hs.1, hs.2.trans hσt⟩ hs.2.le (hσt.le.trans ht) (by
          norm_num [U, G, N, F, E] at h ⊢
          exact h)
      rw [min_eq_left hs.2.le] at h'
      refine h'.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (sub_le_sub_right hs.2.le a) (by norm_num))
          (mul_nonneg hA₆ (Real.exp_pos _).le)) hE)
        (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hσt).le) _)
    · dsimp only [curlEarlyWeight]
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
        Real.rpow_add (sub_pos.mpr haσ), Real.rpow_one]
      ring
  have hrow₂ : (∫ s in σ..t, row s) ≤ A₄ * curlLateWeight a σ t *
      curlCorrectionGrowth S B a t * E := by
    refine (d3_late_slab hσt (A := L ^ (1 / 2 : ℝ) * C₄ ^ 2 * curlCorrectionGrowth S B a t *
      (σ - a) ^ (1 / 2 : ℝ) * E) hi₂ fun s hs => ?_).trans_eq ?_
    · have hs' := haσ.trans hs.1
      have h := hu₄ S (h := fun r z => h (r, z)) hB hq haσ hs' (hs.2.le.trans ht) hhc
      simp only [← hclip, hEeq] at h
      have h' := hrow (l := 1 / 2) (Cₚ := C₄) (b := t) (by norm_num) (by norm_num) hC₄
        ⟨hs', hs.2⟩ hs.2.le ht (by
          norm_num [U, G, N, F, E] at h ⊢
          exact h)
      rwa [min_eq_right hs.1.le] at h'
    · dsimp only [A₄, curlLateWeight]
      ring
  have hclose {b e M w : ℝ} {W : ℝ≥0∞} (hM : M ≤ A₆ + A₄) (hw : 0 ≤ w)
      (hb : ∫ s in b..e, row s ≤ M * w * curlCorrectionGrowth S B a e * E)
      (hs : ‖∫ s in b..e, correction s‖ ≤
        Real.sqrt ((2 * N) ^ 2 * W.toReal * ∫ s in b..e, row s)) :
      ‖∫ s in b..e, correction s‖ ≤
        Real.sqrt ((C * w * curlCorrectionGrowth S B a e * W.toReal) * E) := by
    refine hs.trans (Real.sqrt_le_sqrt ?_)
    calc
      _ ≤ (2 * N) ^ 2 * W.toReal * (M * w * curlCorrectionGrowth S B a e * E) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (((2 * N) ^ 2 * M) * w * curlCorrectionGrowth S B a e * W.toReal) * E := by ring
      _ ≤ _ := by
        dsimp only [curlCorrectionGrowth]
        gcongr
        exact (mul_le_mul_of_nonneg_left hM (sq_nonneg _)).trans
          (le_add_of_nonneg_right zero_le_one)
  exact ⟨fun s hs i => (hgi i).1 s hs, fun i => (hgi i).2, hci, hW₁, hW₂,
    hclose (by linarith) (by dsimp [curlEarlyWeight]; positivity) hrow₁ hslab₁,
    hclose (by linarith) (by dsimp [curlLateWeight]; positivity) hrow₂ hslab₂⟩

/-- Internal (L12481–12517). The deterministic bound for the dense test class
in `integral_sq_norm_curl_shift_le_finrank_mul_of_duhamel_bound`. Combine
`covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq`, `norm_sq_curlForcing_duhamel_shift_le`
and `norm_correction_duhamel_shift_le` and use the
three-term squared triangle bound. The two heat weights are finite at every
terminal point. The flat-kernel identification is used only in the provider. -/
theorem exists_norm_sq_covariantCurl_duhamel_shift_le (S : YMHSetting n 𝔤 V) :
    ∃ C₁ C : ℝ, 0 < C₁ ∧ 0 < C ∧ ∀ {a σ t : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤},
      a < σ → σ < t → t ≤ a + 2 → IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p →
      ∀ x : Torus2,
      let W₁ := curlGradientHeatWeight S B a σ t x
      let W₂ := curlGradientHeatWeight S B σ t t x
      W₁ < ⊤ ∧ W₂ < ⊤ ∧
      ∀ h : ℝ × Torus2 → OneFormVal 𝔤,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c d : ℝ, a < c → d < σ → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      ‖covariantCurl S (B t)
          (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x‖ ^ 2 ≤
        (C₁ * (t - σ)⁻¹ +
          C * curlEarlyWeight a σ t * curlCorrectionGrowth S B a σ * W₁.toReal +
          C * curlLateWeight a σ t * curlCorrectionGrowth S B a t * W₂.toReal) *
        ∫ z in Prod.fst ⁻¹' Ioc a σ, ‖h z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hforcing⟩ :=
    norm_sq_curlForcing_duhamel_shift_le (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, hC, hcorrection⟩ := norm_correction_duhamel_shift_le S
  refine ⟨3 * C₁, 3 * C, by positivity, by positivity, ?_⟩
  intro a σ t B q p haσ hσt ht hB hq hp x W₁ W₂
  obtain ⟨_, _, _, hW₁, hW₂, _, _⟩ :=
    hcorrection haσ hσt ht hB hq hp x 0 contDiff_const
      ((a + σ) / 2) ((a + σ) / 2) (by linarith) (by linarith) (by simp)
  refine ⟨hW₁, hW₂, ?_⟩
  intro h hh c d hc hd hsupp
  obtain ⟨hspace, htime, hcorr, _, _, hearly, hlate⟩ :=
    hcorrection haσ hσt ht hB hq hp x h hh c d hc hd hsupp
  let u := fun s y => ∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))
  let g := fun (i : Fin 2) s y => (2 : ℝ) • S.bracket
    (covD S.bracket (B s) i (fun z => curvature S (B s) z 0 1) y) (u s y i)
  let correction := fun s => ∫ y, p (s - a) y (t - a) x (g 0 s y + g 1 s y)
  let I := fun i => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (g i s y)
  let J₁ := ∫ s in a..σ, correction s
  let J₂ := ∫ s in σ..t, correction s
  let F := ∫ s in a..t, ∫ y, p (s - a) y (t - a) x
    (covariantCurl S (B s) (fun y' => h (s, y')) y)
  let E := ∫ z in Prod.fst ⁻¹' Ioc a σ, ‖h z‖ ^ 2
  let A₁ := C * curlEarlyWeight a σ t * curlCorrectionGrowth S B a σ * W₁.toReal
  let A₂ := C * curlLateWeight a σ t * curlCorrectionGrowth S B a t * W₂.toReal
  have hat := haσ.trans hσt
  have hjoin : I 1 + I 0 = J₁ + J₂ := by
    change IntervalIntegrable correction volume a t at hcorr
    have hI₁ := hcorr.mono_set (by
      rw [uIcc_of_le haσ.le, uIcc_of_le hat.le]
      exact Icc_subset_Icc_right hσt.le)
    have hI₂ := hcorr.mono_set (by
      rw [uIcc_of_le hσt.le, uIcc_of_le hat.le]
      exact Icc_subset_Icc_left haσ.le)
    change I 1 + I 0 = (∫ s in a..σ, correction s) + ∫ s in σ..t, correction s
    rw [intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
    dsimp only [I]
    rw [← intervalIntegral.integral_add (htime 1) (htime 0)]
    apply intervalIntegral.integral_congr_Ioo_of_le hat.le
    intro s hs
    simp only [correction, map_add]
    rw [integral_add (hspace s hs 0) (hspace s hs 1), add_comm]
  rw [covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq S hB hq hp hh ⟨hat, ht⟩ x]
  change ‖F - I 1 - I 0‖ ^ 2 ≤ _
  rw [sub_sub, hjoin, ← sub_sub]
  have hnorm : ‖F - J₁ - J₂‖ ≤ ‖F‖ + ‖J₁‖ + ‖J₂‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hthree : (‖F‖ + ‖J₁‖ + ‖J₂‖) ^ 2 ≤ 3 * (‖F‖ ^ 2 + ‖J₁‖ ^ 2 + ‖J₂‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖F‖ - ‖J₁‖), sq_nonneg (‖F‖ - ‖J₂‖),
      sq_nonneg (‖J₁‖ - ‖J₂‖)]
  have hE : 0 ≤ E := setIntegral_nonneg (measurable_fst measurableSet_Ioc) fun _ _ => sq_nonneg _
  have haσ₀ := sub_nonneg.mpr haσ.le
  have hσt₀ := sub_nonneg.mpr hσt.le
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁, curlEarlyWeight, curlCorrectionGrowth]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂, curlLateWeight, curlCorrectionGrowth]; positivity
  change ‖J₁‖ ≤ Real.sqrt (A₁ * E) at hearly
  change ‖J₂‖ ≤ Real.sqrt (A₂ * E) at hlate
  have hearlySq := pow_le_pow_left₀ (norm_nonneg _) hearly 2
  have hlateSq := pow_le_pow_left₀ (norm_nonneg _) hlate 2
  rw [Real.sq_sqrt (mul_nonneg hA₁ hE)] at hearlySq
  rw [Real.sq_sqrt (mul_nonneg hA₂ hE)] at hlateSq
  have hforce : ‖F‖ ^ 2 ≤ C₁ * (t - σ)⁻¹ * E :=
    hforcing S haσ hσt ht hB hp x h hh c d hc hd hsupp
  calc
    _ ≤ 3 * (‖F‖ ^ 2 + ‖J₁‖ ^ 2 + ‖J₂‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hthree
    _ ≤ 3 * (C₁ * (t - σ)⁻¹ * E + A₁ * E + A₂ * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hforce hearlySq) hlateSq) (by norm_num)
    _ = _ := by dsimp only [A₁, A₂, E]; ring

end YangMillsGlobal

end
