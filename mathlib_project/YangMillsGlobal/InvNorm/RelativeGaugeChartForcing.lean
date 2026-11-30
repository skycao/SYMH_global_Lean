/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartPointwiseForcing
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Weighted forcing for the relative gauge chart

The actual logarithmic force has pointwise bounds on the chart ball. When the
connection and corrected divergence profiles have the relative gauge rate,
the time-weighted force extends continuously to time zero in the spatial
supremum norm.
-/

public section

open scoped Topology

open Set
open scoped NNReal Topology

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The bilinear coefficient `K(u)⁻¹ ∘ DK(u)` of the quadratic chart force:
`chartQuadraticCoefficient u v w = K(u)⁻¹ (DK(u) v w)`. -/
@[expose] noncomputable def chartQuadraticCoefficient (u : 𝔤) : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤 (S.gaugeExpRightLogDifferential u).inverse).comp
    (fderiv ℝ S.gaugeExpRightLogDifferential u)

theorem chartQuadraticCoefficient_apply (u v w : 𝔤) :
    S.chartQuadraticCoefficient u v w =
      (S.gaugeExpRightLogDifferential u).inverse
        (fderiv ℝ S.gaugeExpRightLogDifferential u v w) := rfl

/-- Smoothness of `u ↦ K(u)⁻¹ ∘ DF(u)` for any smooth `F : 𝔤 → 𝔤 →L 𝔤`, on the invertibility set.
This is the proof of `contDiffOn_chartQuadraticCoefficient`, shared by `F = K` and `F = Ad`. -/
theorem contDiffOn_inverse_comp_fderiv (F : 𝔤 → 𝔤 →L[ℝ] 𝔤) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : 𝔤 => (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤
        (S.gaugeExpRightLogDifferential u).inverse).comp (fderiv ℝ F u))
      {u : 𝔤 | (S.gaugeExpRightLogDifferential u).IsInvertible} := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hF.fderiv_right (by simp)
  let comp : (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] 𝔤) :=
    ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤
  have hComp : IsBoundedLinearMap ℝ (fun A : 𝔤 →L[ℝ] 𝔤 => comp A) := by
    refine ⟨⟨fun a b => map_add comp a b, fun r a => map_smul comp r a⟩,
      ⟨1, zero_lt_one, fun A => ?_⟩⟩
    rw [one_mul]
    exact (comp A).opNorm_le_bound (norm_nonneg A) (fun B => A.opNorm_comp_le B)
  have hC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : 𝔤 => ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤
        (S.gaugeExpRightLogDifferential u).inverse)
      {u : 𝔤 | (S.gaugeExpRightLogDifferential u).IsInvertible} :=
    hComp.contDiff.comp_contDiffOn S.contDiffOn_gaugeExpRightLogDifferential_inverse
  exact hC.clm_comp hD.contDiffOn

theorem contDiffOn_chartQuadraticCoefficient :
    ContDiffOn ℝ (⊤ : ℕ∞) S.chartQuadraticCoefficient
      {u : 𝔤 | (S.gaugeExpRightLogDifferential u).IsInvertible} :=
  S.contDiffOn_inverse_comp_fderiv _ S.contDiff_gaugeExpRightLogDifferential

/-- The mixed coefficient `E(u) v w = K(u)⁻¹ (DAd(u) v w)`. -/
@[expose] noncomputable def chartMixedCoefficient (u : 𝔤) : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤 (S.gaugeExpRightLogDifferential u).inverse).comp
    (fderiv ℝ S.gaugeExpAdjoint u)

/-- The divergence coefficient `C(u) = K(u)⁻¹ ∘ Ad(u)`. -/
@[expose] noncomputable def chartDivergenceCoefficient (u : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  (S.gaugeExpRightLogDifferential u).inverse.comp (S.gaugeExpAdjoint u)

theorem chartMixedCoefficient_apply (u v w : 𝔤) :
    S.chartMixedCoefficient u v w =
      (S.gaugeExpRightLogDifferential u).inverse
        (fderiv ℝ S.gaugeExpAdjoint u v w) := rfl

theorem chartDivergenceCoefficient_apply (u v : 𝔤) :
    S.chartDivergenceCoefficient u v =
      (S.gaugeExpRightLogDifferential u).inverse (S.gaugeExpAdjoint u v) := rfl

theorem contDiffOn_chartMixedCoefficient :
    ContDiffOn ℝ (⊤ : ℕ∞) S.chartMixedCoefficient
      {u : 𝔤 | (S.gaugeExpRightLogDifferential u).IsInvertible} :=
  S.contDiffOn_inverse_comp_fderiv _ S.contDiff_gaugeExpAdjoint

theorem contDiffOn_chartDivergenceCoefficient :
    ContDiffOn ℝ (⊤ : ℕ∞) S.chartDivergenceCoefficient
      {u : 𝔤 | (S.gaugeExpRightLogDifferential u).IsInvertible} :=
  S.contDiffOn_gaugeExpRightLogDifferential_inverse.clm_comp
    S.contDiff_gaugeExpAdjoint.contDiffOn

/-- The force is the three coefficients applied to the jet, for every `z` with invertible `K`. -/
theorem gaugeExpChartPointwiseForce_eq_coefficients (z : ChartJetPoint 𝔤) :
    S.gaugeExpChartPointwiseForce z =
      (∑ j, S.chartQuadraticCoefficient z.2.1 (z.2.2 (Pi.single j 1)) (z.2.2 (Pi.single j 1))) -
        ((∑ j, S.chartMixedCoefficient z.2.1 (z.2.2 (Pi.single j 1)) (z.1.1 j)) +
          S.chartDivergenceCoefficient z.2.1 z.1.2) := by
  simp only [gaugeExpChartPointwiseForce, chartQuadraticCoefficient_apply,
    chartMixedCoefficient_apply, chartDivergenceCoefficient_apply, map_sum, map_add]

/-- One invertibility ball carrying all three coefficient bounds and Lipschitz bounds.
Nothing depends on the jet `p`: the bounds concern only the base point `u`. -/
theorem exists_chartCoefficient_bounds :
    ∃ r > (0 : ℝ), ∃ MQ ME MC : ℝ, ∃ LQ LE LC : ℝ≥0,
      LipschitzOnWith LQ S.chartQuadraticCoefficient (Metric.closedBall 0 r) ∧
      LipschitzOnWith LE S.chartMixedCoefficient (Metric.closedBall 0 r) ∧
      LipschitzOnWith LC S.chartDivergenceCoefficient (Metric.closedBall 0 r) ∧
      ∀ u ∈ Metric.closedBall (0 : 𝔤) r,
        (S.gaugeExpRightLogDifferential u).IsInvertible ∧
        ‖S.chartQuadraticCoefficient u‖ ≤ MQ ∧
        ‖S.chartMixedCoefficient u‖ ≤ ME ∧
        ‖S.chartDivergenceCoefficient u‖ ≤ MC ∧
        (∀ v w : 𝔤, S.gaugeExpRightLogDifferential u (S.chartQuadraticCoefficient u v w) =
          fderiv ℝ S.gaugeExpRightLogDifferential u v w) ∧
        (∀ v w : 𝔤, S.gaugeExpRightLogDifferential u (S.chartMixedCoefficient u v w) =
          fderiv ℝ S.gaugeExpAdjoint u v w) ∧
        (∀ v : 𝔤, S.gaugeExpRightLogDifferential u (S.chartDivergenceCoefficient u v) =
          S.gaugeExpAdjoint u v) := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp
    S.eventually_isInvertible_gaugeExpRightLogDifferential
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hDomain : Metric.closedBall (0 : 𝔤) r ⊆
      {u | (S.gaugeExpRightLogDifferential u).IsInvertible} := by
    intro u hu
    apply hBall
    have hNorm : ‖u‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    simpa only [Metric.mem_ball, dist_zero_right] using hNorm.trans_lt (half_lt_self hε)
  have hConvex := convex_closedBall (0 : 𝔤) r
  have hCompact := isCompact_closedBall (0 : 𝔤) r
  have hQ := S.contDiffOn_chartQuadraticCoefficient.mono hDomain
  have hE := S.contDiffOn_chartMixedCoefficient.mono hDomain
  have hC := S.contDiffOn_chartDivergenceCoefficient.mono hDomain
  obtain ⟨LQ, hLQ⟩ := hQ.exists_lipschitzOnWith (by simp) hConvex hCompact
  obtain ⟨LE, hLE⟩ := hE.exists_lipschitzOnWith (by simp) hConvex hCompact
  obtain ⟨LC, hLC⟩ := hC.exists_lipschitzOnWith (by simp) hConvex hCompact
  obtain ⟨MQ, hMQ⟩ := hCompact.exists_bound_of_continuousOn
    (f := fun u => S.chartQuadraticCoefficient u) hQ.continuousOn
  obtain ⟨ME, hME⟩ := hCompact.exists_bound_of_continuousOn
    (f := fun u => S.chartMixedCoefficient u) hE.continuousOn
  obtain ⟨MC, hMC⟩ := hCompact.exists_bound_of_continuousOn
    (f := fun u => S.chartDivergenceCoefficient u) hC.continuousOn
  refine ⟨r, hr, MQ, ME, MC, LQ, LE, LC, hLQ, hLE, hLC, fun u hu => ?_⟩
  have hi := hDomain hu
  refine ⟨hi, hMQ u hu, hME u hu, hMC u hu, fun v w => ?_, fun v w => ?_, fun v => ?_⟩
  · rw [chartQuadraticCoefficient_apply]
    exact DFunLike.congr_fun hi.self_comp_inverse _
  · rw [chartMixedCoefficient_apply]
    exact DFunLike.congr_fun hi.self_comp_inverse _
  · rw [chartDivergenceCoefficient_apply]
    exact DFunLike.congr_fun hi.self_comp_inverse _


end YangMillsGlobal.YMHSetting


namespace YangMillsGlobal

/-! ### Part A: reusable norm steps (generic) -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_apply₂_le_of_le (a : E →L[ℝ] E →L[ℝ] E) {x y : E} {P Q : ℝ}
    (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ Q) : ‖a x y‖ ≤ ‖a‖ * P * Q := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hx
  calc ‖a x y‖ ≤ ‖a‖ * ‖x‖ * ‖y‖ := a.le_opNorm₂ x y
    _ ≤ ‖a‖ * P * Q :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg a))
        hy (norm_nonneg _)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg a) hP)

private theorem norm_quad_sub_le (a a' : E →L[ℝ] E →L[ℝ] E) {x y : E} {P P' D : ℝ}
    (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P') (hxy : ‖x - y‖ ≤ D) :
    ‖a x x - a' y y‖ ≤ ‖a - a'‖ * P * P + ‖a'‖ * D * P + ‖a'‖ * P' * D := by
  have h : a x x - a' y y = (a - a') x x + a' (x - y) x + a' y (x - y) := by
    simp only [sub_apply, map_sub]
    abel
  rw [h]
  have h1 := norm_apply₂_le_of_le (a - a') hx hx
  have h2 := norm_apply₂_le_of_le a' hxy hx
  have h3 := norm_apply₂_le_of_le a' hy hxy
  have h4 := norm_add_le ((a - a') x x + a' (x - y) x) (a' y (x - y))
  have h5 := norm_add_le ((a - a') x x) (a' (x - y) x)
  linarith

private theorem norm_bilin_sub_le (e e' : E →L[ℝ] E →L[ℝ] E) {x y b : E} {P D B : ℝ}
    (hx : ‖x‖ ≤ P) (hxy : ‖x - y‖ ≤ D) (hb : ‖b‖ ≤ B) :
    ‖e x b - e' y b‖ ≤ ‖e - e'‖ * P * B + ‖e'‖ * D * B := by
  have h : e x b - e' y b = (e - e') x b + e' (x - y) b := by
    simp only [sub_apply, map_sub]
    abel
  rw [h]
  have h1 := norm_apply₂_le_of_le (e - e') hx hb
  have h2 := norm_apply₂_le_of_le e' hxy hb
  have h3 := norm_add_le ((e - e') x b) (e' (x - y) b)
  linarith

private theorem norm_lin_sub_le (c c' : E →L[ℝ] E) (d : E) :
    ‖c d - c' d‖ ≤ ‖c - c'‖ * ‖d‖ := by
  simpa only [sub_apply] using (c - c').le_opNorm d

omit [NormedSpace ℝ E] in
private theorem norm_two_sub_two_add_le (X₀ X₁ Y₀ Y₁ Z : E) :
    ‖X₀ + X₁ - ((Y₀ + Y₁) + Z)‖ ≤ ‖X₀‖ + ‖X₁‖ + (‖Y₀‖ + ‖Y₁‖ + ‖Z‖) := by
  have h1 := norm_sub_le (X₀ + X₁) ((Y₀ + Y₁) + Z)
  have h2 := norm_add_le X₀ X₁
  have h3 := norm_add_le (Y₀ + Y₁) Z
  have h4 := norm_add_le Y₀ Y₁
  linarith

omit [NormedSpace ℝ E] in
private theorem norm_forceForm_sub_le (X₀ X₁ Y₀ Y₁ Z X₀' X₁' Y₀' Y₁' Z' : E) :
    ‖(X₀ + X₁ - ((Y₀ + Y₁) + Z)) - (X₀' + X₁' - ((Y₀' + Y₁') + Z'))‖ ≤
      ‖X₀ - X₀'‖ + ‖X₁ - X₁'‖ + (‖Y₀ - Y₀'‖ + ‖Y₁ - Y₁'‖ + ‖Z - Z'‖) := by
  have h : (X₀ + X₁ - ((Y₀ + Y₁) + Z)) - (X₀' + X₁' - ((Y₀' + Y₁') + Z')) =
      (X₀ - X₀') + (X₁ - X₁') - (((Y₀ - Y₀') + (Y₁ - Y₁')) + (Z - Z')) := by abel
  rw [h]
  exact norm_two_sub_two_add_le _ _ _ _ _

end Generic

/-! ### Spatial-derivative operator space: local instances with distinct names -/

noncomputable local instance chartForceBoundsDirectionGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartForceBoundsDirectionSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem norm_pi_single_one_le (j : Fin 2) : ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem norm_apply_single_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (Fin 2 → ℝ) →L[ℝ] E) (j : Fin 2) : ‖p (Pi.single j 1)‖ ≤ ‖p‖ :=
  (p.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_one_le j))

private theorem norm_apply_single_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p p' : (Fin 2 → ℝ) →L[ℝ] E) (j : Fin 2) :
    ‖p (Pi.single j 1) - p' (Pi.single j 1)‖ ≤ ‖p - p'‖ := by
  simpa only [sub_apply] using norm_apply_single_le (p - p') j

/-! ### Part B: the actual chart force -/

open Filter Set in
/-- A positive power bound at the initial time extends continuity to the closed slab. -/
private theorem continuousOn_Icc_of_initialNorm_le_rpow
    {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {T K ε : ℝ}
    (hε : 0 < ε) (h0 : g 0 = 0) (hcont : ContinuousOn g (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖g t‖ ≤ K * t ^ ε) :
    ContinuousOn g (Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    rw [ContinuousWithinAt, h0]
    have hlim : Tendsto (fun s : ℝ => K * s ^ ε) (𝓝 0)
        (𝓝 (K * (0 : ℝ) ^ ε)) :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le))).tendsto
    rw [Real.zero_rpow hε.ne', mul_zero] at hlim
    refine squeeze_zero_norm' ?_ (hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases eq_or_lt_of_le hs.1 with he | hpos
    · subst s
      rw [h0, norm_zero, Real.zero_rpow hε.ne', mul_zero]
    · exact hbound s ⟨hpos, hs.2⟩
  · refine (hcont t ⟨h, ht.2⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h, ?_⟩
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, hx2.2⟩

open Set in
private theorem continuous_eval_Ioc_prod {E : Type*} [TopologicalSpace E]
    {T : ℝ} {a : ℝ → C(Torus2, E)} (ha : ContinuousOn a (Ioc 0 T)) :
    Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => a z.1 z.2) :=
  continuous_eval.comp (((continuousOn_iff_continuous_domRestrict.1 ha).comp continuous_fst).prodMk
    continuous_snd)

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

theorem exists_gaugeExpChartPointwiseForce_weighted_bounds :
    ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (β : OneFormVal 𝔤) (δ : 𝔤) (u u' : 𝔤) (p p' : (Fin 2 → ℝ) →L[ℝ] 𝔤),
        ‖u‖ ≤ r → ‖u'‖ ≤ r →
        (S.gaugeExpRightLogDifferential u).IsInvertible ∧
        (S.gaugeExpRightLogDifferential u').IsInvertible ∧
        ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p))‖ ≤
          C * (‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖) ∧
        ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p)) -
            S.gaugeExpChartPointwiseForce ((β, δ), (u', p'))‖ ≤
          C * ((‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖) * ‖u - u'‖ +
            (‖p‖ + ‖p'‖ + ‖β‖) * ‖p - p'‖) := by
  obtain ⟨r, hr, MQ, ME, MC, LQ, LE, LC, hLQ, hLE, hLC, hB⟩ :=
    S.exists_chartCoefficient_bounds
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = 2 * (|MQ| + |ME| + |MC| + (LQ : ℝ) + (LE : ℝ) + (LC : ℝ)) := ⟨_, rfl⟩
  have a1 := abs_nonneg MQ
  have a2 := abs_nonneg ME
  have a3 := abs_nonneg MC
  have l1 := LQ.coe_nonneg
  have l2 := LE.coe_nonneg
  have l3 := LC.coe_nonneg
  refine ⟨r, hr, C, by rw [hCdef]; positivity, ?_⟩
  intro β δ u u' p p' hu hu'
  have hmem : ∀ v : 𝔤, ‖v‖ ≤ r → v ∈ Metric.closedBall (0 : 𝔤) r := fun v hv => by simpa using hv
  have hu0 := hmem u hu
  have hu0' := hmem u' hu'
  obtain ⟨hinv, hQ, hE, hC, -⟩ := hB u hu0
  obtain ⟨hinv', hQ', hE', hC', -⟩ := hB u' hu0'
  have hQa : ‖S.chartQuadraticCoefficient u‖ ≤ |MQ| := hQ.trans (le_abs_self _)
  have hEa : ‖S.chartMixedCoefficient u‖ ≤ |ME| := hE.trans (le_abs_self _)
  have hCa : ‖S.chartDivergenceCoefficient u‖ ≤ |MC| := hC.trans (le_abs_self _)
  have hQa' : ‖S.chartQuadraticCoefficient u'‖ ≤ |MQ| := hQ'.trans (le_abs_self _)
  have hEa' : ‖S.chartMixedCoefficient u'‖ ≤ |ME| := hE'.trans (le_abs_self _)
  have hQL : ‖S.chartQuadraticCoefficient u - S.chartQuadraticCoefficient u'‖ ≤
      (LQ : ℝ) * ‖u - u'‖ := hLQ.norm_sub_le hu0 hu0'
  have hEL : ‖S.chartMixedCoefficient u - S.chartMixedCoefficient u'‖ ≤
      (LE : ℝ) * ‖u - u'‖ := hLE.norm_sub_le hu0 hu0'
  have hCL : ‖S.chartDivergenceCoefficient u - S.chartDivergenceCoefficient u'‖ ≤
      (LC : ℝ) * ‖u - u'‖ := hLC.norm_sub_le hu0 hu0'
  have hF (v : 𝔤) (q : (Fin 2 → ℝ) →L[ℝ] 𝔤) :
      S.gaugeExpChartPointwiseForce ((β, δ), (v, q)) =
        (∑ j, S.chartQuadraticCoefficient v (q (Pi.single j 1)) (q (Pi.single j 1))) -
          ((∑ j, S.chartMixedCoefficient v (q (Pi.single j 1)) (β j)) +
            S.chartDivergenceCoefficient v δ) :=
    S.gaugeExpChartPointwiseForce_eq_coefficients ((β, δ), (v, q))
  have hβ (j : Fin 2) : ‖β j‖ ≤ ‖β‖ := PiLp.norm_apply_le β j
  have hN := norm_nonneg p
  have hN' := norm_nonneg p'
  have hBn := norm_nonneg β
  have hd := norm_nonneg δ
  have hDp := norm_nonneg (p - p')
  have hDu := norm_nonneg (u - u')
  refine ⟨hinv, hinv', ?_, ?_⟩
  · -- norm bound
    rw [hF]
    simp only [Fin.sum_univ_two]
    refine (norm_two_sub_two_add_le _ _ _ _ _).trans ?_
    have hq (j : Fin 2) : ‖S.chartQuadraticCoefficient u (p (Pi.single j 1)) (p (Pi.single j 1))‖ ≤
        |MQ| * ‖p‖ * ‖p‖ :=
      (norm_apply₂_le_of_le _ (norm_apply_single_le p j) (norm_apply_single_le p j)).trans
        (by gcongr)
    have he (j : Fin 2) : ‖S.chartMixedCoefficient u (p (Pi.single j 1)) (β j)‖ ≤
        |ME| * ‖p‖ * ‖β‖ :=
      (norm_apply₂_le_of_le _ (norm_apply_single_le p j) (hβ j)).trans (by gcongr)
    have hc : ‖S.chartDivergenceCoefficient u δ‖ ≤ |MC| * ‖δ‖ :=
      ((S.chartDivergenceCoefficient u).le_opNorm δ).trans (by gcongr)
    have k1 : 0 ≤ (C - 2 * |MQ|) * (‖p‖ * ‖p‖) :=
      mul_nonneg (by rw [hCdef]; linarith) (by positivity)
    have k2 : 0 ≤ (C - 2 * |ME|) * (‖p‖ * ‖β‖) :=
      mul_nonneg (by rw [hCdef]; linarith) (by positivity)
    have k3 : 0 ≤ (C - |MC|) * ‖δ‖ := mul_nonneg (by rw [hCdef]; linarith) hd
    have := hq 0; have := hq 1; have := he 0; have := he 1
    nlinarith
  · -- difference bound
    rw [hF, hF]
    simp only [Fin.sum_univ_two]
    refine (norm_forceForm_sub_le _ _ _ _ _ _ _ _ _ _).trans ?_
    have hq (j : Fin 2) :
        ‖S.chartQuadraticCoefficient u (p (Pi.single j 1)) (p (Pi.single j 1)) -
          S.chartQuadraticCoefficient u' (p' (Pi.single j 1)) (p' (Pi.single j 1))‖ ≤
        (LQ : ℝ) * ‖u - u'‖ * ‖p‖ * ‖p‖ + |MQ| * ‖p - p'‖ * ‖p‖ + |MQ| * ‖p'‖ * ‖p - p'‖ :=
      (norm_quad_sub_le _ _ (norm_apply_single_le p j) (norm_apply_single_le p' j)
        (norm_apply_single_sub_le p p' j)).trans (by gcongr)
    have he (j : Fin 2) :
        ‖S.chartMixedCoefficient u (p (Pi.single j 1)) (β j) -
          S.chartMixedCoefficient u' (p' (Pi.single j 1)) (β j)‖ ≤
        (LE : ℝ) * ‖u - u'‖ * ‖p‖ * ‖β‖ + |ME| * ‖p - p'‖ * ‖β‖ :=
      (norm_bilin_sub_le _ _ (norm_apply_single_le p j) (norm_apply_single_sub_le p p' j)
        (hβ j)).trans (by gcongr)
    have hc : ‖S.chartDivergenceCoefficient u δ - S.chartDivergenceCoefficient u' δ‖ ≤
        (LC : ℝ) * ‖u - u'‖ * ‖δ‖ :=
      (norm_lin_sub_le _ _ δ).trans (by gcongr)
    have hc1 : 2 * (LQ : ℝ) ≤ C := by rw [hCdef]; linarith
    have hc2 : 2 * (LE : ℝ) ≤ C := by rw [hCdef]; linarith
    have hc3 : (LC : ℝ) ≤ C := by rw [hCdef]; linarith
    have hc4 : 2 * |MQ| ≤ C := by rw [hCdef]; linarith
    have hc5 : 2 * |ME| ≤ C := by rw [hCdef]; linarith
    let P := ‖p‖
    let P' := ‖p'‖
    let B := ‖β‖
    let D := ‖δ‖
    let Du := ‖u - u'‖
    let Dp := ‖p - p'‖
    refine (add_le_add (add_le_add (hq 0) (hq 1))
      (add_le_add (add_le_add (he 0) (he 1)) hc)).trans ?_
    calc
      _ = 2 * (LQ : ℝ) * (P ^ 2 * Du) + 2 * (LE : ℝ) * (P * B * Du) +
          LC * (D * Du) + 2 * |MQ| * (P * Dp) + 2 * |MQ| * (P' * Dp) + 2 * |ME| * (B * Dp) := by
        dsimp only [P, P', B, D, Du, Dp]
        ring
      _ ≤ C * (P ^ 2 * Du) + C * (P * B * Du) + C * (D * Du) +
          C * (P * Dp) + C * (P' * Dp) + C * (B * Dp) := by
        gcongr
      _ = C * ((P ^ 2 + P * B + D) * Du + (P + P' + B) * Dp) := by ring


private theorem chartRelative_weight_le {t x Y Z : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hx : 0 ≤ x)
    (hY : 0 ≤ Y) (hYZ : Y ≤ Z) : t ^ x * Y ≤ Z :=
  (mul_le_of_le_one_left hY (Real.rpow_le_one ht.le ht₁ hx)).trans hYZ

/-- Time bounds for the actual chart force in the relative-gauge chart, where the
reference divergence has cancelled and `δ` has the rate of `β`. -/
theorem exists_gaugeExpChartPointwiseForce_relativeTimeWeighted_bounds :
    ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (κ b e : ℝ), 0 ≤ κ → e ≤ b - κ → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ (β : OneFormVal 𝔤) (δ : 𝔤) (u u' : 𝔤) (p p' : (Fin 2 → ℝ) →L[ℝ] 𝔤)
        (P P' B D : ℝ), ‖u‖ ≤ r → ‖u'‖ ≤ r →
        t ^ (κ / 2) * ‖p‖ ≤ P → t ^ (κ / 2) * ‖p'‖ ≤ P' →
        t ^ (κ / 2) * ‖β‖ ≤ B → t ^ (κ / 2) * ‖δ‖ ≤ D →
        t ^ b * ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p))‖ ≤
          t ^ e * (C * (P ^ 2 + P * B + D)) ∧
        t ^ b * ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p)) -
            S.gaugeExpChartPointwiseForce ((β, δ), (u', p'))‖ ≤
          t ^ e * (C * ((P ^ 2 + P * B + D) * ‖u - u'‖ +
            (P + P' + B) * (t ^ (κ / 2) * ‖p - p'‖))) := by
  obtain ⟨r, hr, C, hC, h⟩ := S.exists_gaugeExpChartPointwiseForce_weighted_bounds
  refine ⟨r, hr, C, hC, ?_⟩
  intro κ b e hκ he t ht ht₁ β δ u u' p p' P P' B D hu hu' hp hp' hβ hδ
  obtain ⟨-, -, hForce, hDiff⟩ := h β δ u u' p p' hu hu'
  have hk : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.le _
  have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht.le _
  have htb : 0 ≤ t ^ b := Real.rpow_nonneg ht.le _
  have hδw : 0 ≤ t ^ (κ / 2) * ‖δ‖ := mul_nonneg hk (norm_nonneg δ)
  have hQuad : t ^ b = t ^ e * (t ^ (b - κ - e) * (t ^ (κ / 2) * t ^ (κ / 2))) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hLin : t ^ b = t ^ e * (t ^ (b - κ / 2 - e) * t ^ (κ / 2)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hx₁ : 0 ≤ b - κ - e := by linarith
  have hx₂ : 0 ≤ b - κ / 2 - e := by linarith
  have hProd {a c X Y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (haX : t ^ (κ / 2) * a ≤ X)
      (hcY : t ^ (κ / 2) * c ≤ Y) : t ^ b * (a * c) ≤ t ^ e * (X * Y) := by
    have hEq : t ^ b * (a * c) =
        t ^ e * (t ^ (b - κ - e) * ((t ^ (κ / 2) * a) * (t ^ (κ / 2) * c))) := by
      rw [hQuad]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (chartRelative_weight_le ht ht₁ hx₁
      (mul_nonneg (mul_nonneg hk ha) (mul_nonneg hk hc))
      (mul_le_mul haX hcY (mul_nonneg hk hc) ((mul_nonneg hk ha).trans haX))) hte
  have hq := hProd (norm_nonneg p) (norm_nonneg p) hp hp
  have hm := hProd (norm_nonneg p) (norm_nonneg β) hp hβ
  have hd : t ^ b * ‖δ‖ ≤ t ^ e * D := by
    have hEq : t ^ b * ‖δ‖ = t ^ e * (t ^ (b - κ / 2 - e) * (t ^ (κ / 2) * ‖δ‖)) := by
      rw [hLin]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (chartRelative_weight_le ht ht₁ hx₂ hδw hδ) hte
  have hg₁ := hProd (norm_nonneg p) (norm_nonneg (p - p')) hp le_rfl
  have hg₂ := hProd (norm_nonneg p') (norm_nonneg (p - p')) hp' le_rfl
  have hg₃ := hProd (norm_nonneg β) (norm_nonneg (p - p')) hβ le_rfl
  have hX : t ^ b * (‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖) ≤ t ^ e * (P ^ 2 + P * B + D) := by
    calc _ = t ^ b * (‖p‖ * ‖p‖) + t ^ b * (‖p‖ * ‖β‖) + t ^ b * ‖δ‖ := by ring
      _ ≤ t ^ e * (P * P) + t ^ e * (P * B) + t ^ e * D := add_le_add (add_le_add hq hm) hd
      _ = _ := by ring
  have hG : t ^ b * ((‖p‖ + ‖p'‖ + ‖β‖) * ‖p - p'‖) ≤
      t ^ e * ((P + P' + B) * (t ^ (κ / 2) * ‖p - p'‖)) := by
    calc _ = t ^ b * (‖p‖ * ‖p - p'‖) + t ^ b * (‖p'‖ * ‖p - p'‖) +
          t ^ b * (‖β‖ * ‖p - p'‖) := by ring
      _ ≤ _ := add_le_add (add_le_add hg₁ hg₂) hg₃
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · calc t ^ b * ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p))‖
        ≤ t ^ b * (C * (‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖)) := mul_le_mul_of_nonneg_left hForce htb
      _ = C * (t ^ b * (‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖)) := by ring
      _ ≤ C * (t ^ e * (P ^ 2 + P * B + D)) := mul_le_mul_of_nonneg_left hX hC
      _ = _ := by ring
  · calc t ^ b * ‖S.gaugeExpChartPointwiseForce ((β, δ), (u, p)) -
          S.gaugeExpChartPointwiseForce ((β, δ), (u', p'))‖
        ≤ t ^ b * (C * ((‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖) * ‖u - u'‖ +
            (‖p‖ + ‖p'‖ + ‖β‖) * ‖p - p'‖)) := mul_le_mul_of_nonneg_left hDiff htb
      _ = C * ((t ^ b * (‖p‖ ^ 2 + ‖p‖ * ‖β‖ + ‖δ‖)) * ‖u - u'‖ +
            t ^ b * ((‖p‖ + ‖p'‖ + ‖β‖) * ‖p - p'‖)) := by ring
      _ ≤ C * ((t ^ e * (P ^ 2 + P * B + D)) * ‖u - u'‖ +
            t ^ e * ((P + P' + B) * (t ^ (κ / 2) * ‖p - p'‖))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) hG) hC
      _ = _ := by ring

open Filter Set in
/-- The weighted actual chart force with uniformly controlled profiles has a
continuous zero extension to the closed time slab in the spatial supremum norm. -/
theorem exists_continuous_relativeTimeWeighted_gaugeExpChartPointwiseForce :
    ∃ r > (0 : ℝ), ∀ {κ b T : ℝ}, 0 ≤ κ → κ < b → T ≤ 1 → ∀ hT : 0 ≤ T,
      ∀ (β : ℝ → C(Torus2, OneFormVal 𝔤)) (δ u : ℝ → C(Torus2, 𝔤))
        (p : ℝ → C(Torus2, (Fin 2 → ℝ) →L[ℝ] 𝔤)) (P B D : ℝ),
        ContinuousOn β (Ioc 0 T) → ContinuousOn δ (Ioc 0 T) →
        ContinuousOn u (Ioc 0 T) → ContinuousOn p (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, ‖u t‖ ≤ r) →
        (∀ t ∈ Ioc 0 T, t ^ (κ / 2) * ‖p t‖ ≤ P) →
        (∀ t ∈ Ioc 0 T, t ^ (κ / 2) * ‖β t‖ ≤ B) →
        (∀ t ∈ Ioc 0 T, t ^ (κ / 2) * ‖δ t‖ ≤ D) →
        ∃ F : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)),
          F ⟨0, le_rfl, hT⟩ = 0 ∧
          ∀ (t : Ioc (0 : ℝ) T) x, F ⟨t, t.2.1.le, t.2.2⟩ x =
            (t : ℝ) ^ b • S.gaugeExpChartPointwiseForce ((β t x, δ t x), (u t x, p t x)) := by
  obtain ⟨r₁, hr₁, C₁, hC₁, hInv⟩ := S.exists_gaugeExpChartPointwiseForce_weighted_bounds
  obtain ⟨r₂, hr₂, C, hC, hEst⟩ := S.exists_gaugeExpChartPointwiseForce_relativeTimeWeighted_bounds
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro κ b T hκ hκb hT₁ hT β δ u p P B D hβ hδ hu hp hur hP hB hD
  let jet (z : Ioc (0 : ℝ) T × Torus2) : ChartJetPoint 𝔤 :=
    ((β z.1 z.2, δ z.1 z.2), (u z.1 z.2, p z.1 z.2))
  have hz : Continuous jet := by
    unfold jet
    exact ((continuous_eval_Ioc_prod hβ).prodMk (continuous_eval_Ioc_prod hδ)).prodMk
      ((continuous_eval_Ioc_prod hu).prodMk (continuous_eval_Ioc_prod hp))
  have hu₁ (t : Ioc (0 : ℝ) T) (x : Torus2) : ‖u t x‖ ≤ r₁ :=
    ((u t).norm_coe_le_norm x).trans ((hur t t.2).trans (min_le_left _ _))
  have hu₂ (t : Ioc (0 : ℝ) T) (x : Torus2) : ‖u t x‖ ≤ r₂ :=
    ((u t).norm_coe_le_norm x).trans ((hur t t.2).trans (min_le_right _ _))
  have hF : Continuous (S.gaugeExpChartPointwiseForce ∘ jet) :=
    S.contDiffOn_gaugeExpChartPointwiseForce.continuousOn.comp_continuous hz
      (fun ⟨t, x⟩ => (hInv (β t x) (δ t x) (u t x) (u t x) (p t x) (p t x)
        (hu₁ t x) (hu₁ t x)).1)
  have htPow : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (z.1 : ℝ) ^ b) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const (fun z => Or.inl z.1.2.1.ne')
  let Q := ContinuousMap.curry (⟨fun z => (z.1 : ℝ) ^ b •
    S.gaugeExpChartPointwiseForce (jet z), htPow.smul hF⟩ :
    C(Ioc (0 : ℝ) T × Torus2, 𝔤))
  let g (t : ℝ) : C(Torus2, 𝔤) := if ht : t ∈ Ioc 0 T then Q ⟨t, ht⟩ else 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg : ContinuousOn g (Ioc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.2
    refine Q.continuous.congr fun t => ?_
    change Q t = g t
    simp only [g, dite_eq_left t.2]
  have hNorm (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖g t‖ ≤ C * (P ^ 2 + P * B + D) * t ^ (b - κ) := by
    simp only [g, dite_eq_left ht]
    apply (ContinuousMap.norm_le _ ?_).2
    · intro x
      have hpt : t ^ (κ / 2) * ‖p t x‖ ≤ P :=
        (mul_le_mul_of_nonneg_left ((p t).norm_coe_le_norm x)
          (Real.rpow_nonneg ht.1.le _)).trans (hP t ht)
      have hbt : t ^ (κ / 2) * ‖β t x‖ ≤ B :=
        (mul_le_mul_of_nonneg_left ((β t).norm_coe_le_norm x)
          (Real.rpow_nonneg ht.1.le _)).trans (hB t ht)
      have hdt : t ^ (κ / 2) * ‖δ t x‖ ≤ D :=
        (mul_le_mul_of_nonneg_left ((δ t).norm_coe_le_norm x)
          (Real.rpow_nonneg ht.1.le _)).trans (hD t ht)
      have h := (hEst κ b (b - κ) hκ le_rfl t ht.1 (ht.2.trans hT₁) (β t x) (δ t x)
        (u t x) (u t x) (p t x) (p t x)
        P P B D (hu₂ ⟨t, ht⟩ x) (hu₂ ⟨t, ht⟩ x) hpt hpt hbt hdt).1
      change ‖t ^ b • S.gaugeExpChartPointwiseForce ((β t x, δ t x), (u t x, p t x))‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm _ (t ^ (b - κ))]
      exact h
    · have hP₀ : 0 ≤ P := (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)).trans (hP t ht)
      have hB₀ : 0 ≤ B := (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)).trans (hB t ht)
      have hD₀ : 0 ≤ D := (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)).trans (hD t ht)
      exact mul_nonneg (mul_nonneg hC
        (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hP₀ hB₀)) hD₀))
        (Real.rpow_nonneg ht.1.le _)
  have hGc := continuousOn_Icc_of_initialNorm_le_rpow (sub_pos.2 hκb) hg0 hg hNorm
  refine ⟨⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hGc⟩, hg0, fun t x => ?_⟩
  change g t x = _
  simp only [g, dite_eq_left t.2]
  rfl

end YMHSetting

end YangMillsGlobal



end
