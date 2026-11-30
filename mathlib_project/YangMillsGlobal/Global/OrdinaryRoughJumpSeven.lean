/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJumpSix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.NormedSpace
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.RefinedUhSingularStart
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.RoughComparison

/-! # The rough jump correction and the forecast square -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). A smooth adjoint gauge is continuous jointly in time and space. -/
private theorem roughJump_adjoint_cont_internal (S : YMHSetting n 𝔤 V) {D : Set ℝ}
    {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S (g z.1) (torusProj z.2)) (D ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => S.matrixAdjointOperator (g z.1 z.2)) (D ×ˢ univ) := by
  have hM := roughJump_continuousOn_slab_internal
    (f := fun z => gaugeMatrix S (g z.1) z.2) hg.continuousOn
  obtain ⟨C, _, hC⟩ := S.exists_lipschitz_matrixAdjointOperator
  rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
  apply continuous_iff_continuousAt.2
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => hC (g y.1.1 y.1.2) (g x.1.1 x.1.2)) ?_)
  let A (y : {z : ℝ × Torus2 // z ∈ D ×ˢ univ}) := gaugeMatrix S (g y.1.1) y.1.2
  have h : Continuous (fun y => C * ‖A y - A x‖) :=
    continuous_const.mul ((show Continuous A from hM).sub continuous_const).norm
  simpa [A, gaugeMatrix, YMHSetting.matrixOf] using h.tendsto x

/-- Internal (#100; C7). The adjoint of a smooth gauge has a smooth spatial lift. -/
private theorem roughJump_adjoint_smooth_internal (S : YMHSetting n 𝔤 V)
    (g : Torus2 → S.G) (hg : IsSmoothGauge S g) :
    ContDiff ℝ ∞ ((fun y => S.matrixAdjointOperator (g y)) ∘ torusProj) := by
  let : NormedAddCommGroup (𝔤 →L[ℝ] GaugeMatrixSpace n) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : NormedSpace ℝ (𝔤 →L[ℝ] GaugeMatrixSpace n) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
  have hM : ContDiff ℝ ∞ (gaugeMatrix S g ∘ torusProj) := hg
  have hN : ContDiff ℝ ∞ (gaugeMatrix S g⁻¹ ∘ torusProj) := S.isSmoothGauge_inv hg
  let L : 𝔤 →L[ℝ] GaugeMatrixSpace n := S.ι.toContinuousLinearMap
  have hι : ContDiff ℝ ∞ (fun _ : Fin 2 → ℝ => L) := contDiff_const
  have h := (S.matrixRightLieOperatorCLM.contDiff.comp hN).clm_comp
    (((gaugeMatrixMulCLM (n := n)).contDiff.comp hM).clm_comp hι)
  convert h using 1
  funext y
  exact S.matrixAdjointOperator_eq_clm (g (torusProj y))

/-- Internal (#100; C7). Smooth supported tests can be integrated before
applying the glued scalar row. -/
private theorem roughJump_scalarThroughJump_eq_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hsT : s < T) {Bm : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    {pm : Kernel 𝔤} (hpm : IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm)
    {P : Torus2 → 𝔤 →L[ℝ] 𝔤} (hP : Continuous P)
    {f : ℝ × Torus2 → 𝔤} (hf : ContinuousOn f (Icc s T ×ˢ univ)) :
    roughJump_scalarThroughJump_internal s T pm P f =
      ∫ r in s..T, ∫ y, (∫ w, (P w).comp (pm (r - s) y (T - s) w)) (f (r, y)) := by
  have hpmC := roughJump_terminal_kernel_cont_internal (show IsFundamentalSolOn _ _ pm from hpm)
    (b := T) le_rfl
  have hfc := hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z (hz : z ∈ (Ioo s T ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) =>
      show (z.1.1, z.2) ∈ Icc s T ×ˢ univ from ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  have hM₀ : 0 ≤ M := (norm_nonneg (f (s, 0))).trans (hM _ ⟨⟨le_rfl, hsT.le⟩, mem_univ _⟩)
  have hSlice (r : ℝ) (hr : r ∈ Ioo s T) (z : Torus2) :
      ‖∫ y, pm (r - s) y (T - s) z (f (r, y))‖ ≤ M := by
    have hLag := sub_pos.mpr hr.2
    have hc : Continuous (fun y => torusHeatKernel (T - r) (z - y)) :=
      (continuous_torusHeatKernel hLag).comp (continuous_const.sub continuous_id)
    have hnorm (y : Torus2) : ‖pm (r - s) y (T - s) z‖ ≤ torusHeatKernel (T - r) (z - y) := by
      have h := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
        S.inner_bracket_left hpm (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 s) le_rfl
        (fun r' hr' => (contDiff_torusLift_slice hBm.1 (show s + r' ∈ Ioc s T from
          ⟨by linarith [hr.1, hr'.1], by linarith [hr'.2]⟩)).of_le (by simp)) y z
      simpa only [sub_sub_sub_cancel_right] using h
    calc
      _ ≤ ∫ y, M * torusHeatKernel (T - r) (z - y) := by
        refine norm_integral_le_of_norm_le
          ((hc.const_mul M).integrable_of_hasCompactSupport (.of_compactSpace _))
          (ae_of_all _ fun y => ?_)
        rw [mul_comm M]
        exact ((pm (r - s) y (T - s) z).le_opNorm _).trans
          (mul_le_mul (hnorm y) (hM _ ⟨Ioo_subset_Icc_self hr, mem_univ _⟩)
            (norm_nonneg _) (torusHeatKernel_pos hLag _).le)
      _ = M := by
        rw [integral_const_mul]
        simp only [← neg_sub _ z, torusHeatKernel_neg hLag]
        rw [integral_sub_right_eq_self, integral_torusHeatKernel hLag, mul_one]
  rw [roughJump_scalarThroughJump_internal,
    (roughJump_integral_duhamel_swap_internal
      (g := fun r y z => pm (r - s) y (T - s) z (f (r, y)))
      hsT.le (hpmC.clm_apply hfc) hSlice).2 hP]
  refine intervalIntegral.integral_congr_Ioo_of_le hsT.le (fun r hr => ?_)
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  have hc : Continuous (fun w => (P w).comp (pm (r - s) y (T - s) w)) :=
    hP.clm_comp (hpmC.comp_continuous
      (((continuous_const (y := r)).prodMk continuous_id).prodMk
        (continuous_const (y := y))) (fun _ => ⟨⟨hr, trivial⟩, trivial⟩))
  exact (ContinuousLinearMap.apply ℝ 𝔤 (f (r, y))).integral_comp_comm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Internal (#100; C7). The bounded-lag scalar glue integrates continuous
sources on the closed incoming slab. -/
private theorem roughJump_glued_scalar_integrable_internal {s T b : ℝ}
    (hsT : s < T) (hb : 0 < b) (x : Torus2) {R : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hR : ContinuousOn (fun z : ℝ × Torus2 => R z.1 z.2) (Ioo s T ×ˢ univ))
    (hK : ∀ r ∈ Ioo s T, ∀ y, ‖R r y‖ ≤ torusHeatKernel (T + b - r) (x - y))
    {f : ℝ × Torus2 → 𝔤} (hf : ContinuousOn f (Icc s T ×ˢ univ)) :
    IntervalIntegrable (fun r => ∫ y, R r y (f (r, y))) volume s T := by
  have hc := hR.clm_apply (hf.mono (prod_mono_left Ioo_subset_Icc_self))
  have ht := continuousOn_integral_of_compact_support (μ := (volume : Measure Torus2))
    (f := fun r y => R r y (f (r, y))) isCompact_univ hc (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  have hM₀ : 0 ≤ M := (norm_nonneg (f (s, 0))).trans (hM _ ⟨⟨le_rfl, hsT.le⟩, mem_univ _⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine (integrable_const M).mono' (ht.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  have hτ : 0 < T + b - r := by linarith [hr.2]
  have hh : Continuous (fun y => torusHeatKernel (T + b - r) (x - y)) :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ y, torusHeatKernel (T + b - r) (x - y) * M := by
      refine norm_integral_le_of_norm_le
        ((hh.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun y => ?_)
      exact ((R r y).le_opNorm _).trans (mul_le_mul (hK r hr y)
        (hM _ ⟨Ioo_subset_Icc_self hr, trivial⟩) (norm_nonneg _) (torusHeatKernel_pos hτ _).le)
    _ = M := by
      rw [integral_mul_const]
      simp only [← neg_sub _ x, torusHeatKernel_neg hτ,
        integral_sub_right_eq_self, integral_torusHeatKernel hτ, one_mul]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). Compact time and space support keeps a smooth
test's energy equal to its extended integral over the incoming window. -/
private theorem roughJump_test_extended_energy_internal {s T : ℝ} (hsT : s ≤ T)
    {h : ℝ × Torus2 → Conn} (hh : Continuous h) :
    (∫⁻ r in Ioc s T, ∫⁻ y, ‖h (r, y)‖ₑ ^ 2) =
      ENNReal.ofReal (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) := by
  have hs (r : ℝ) : (∫⁻ y, ‖h (r, y)‖ₑ ^ 2) =
      ENNReal.ofReal (∫ y, ‖h (r, y)‖ ^ 2) := by
    have hc : Continuous (fun y => ‖h (r, y)‖ ^ 2) :=
      ((hh.comp ((continuous_const (y := r)).prodMk continuous_id)).norm.pow 2)
    rw [ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hs]
  have hc : Continuous (fun r => ∫ y, ‖h (r, y)‖ ^ 2) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) (hh.norm.pow 2) isCompact_univ
  rw [intervalIntegral.integral_of_le hsT, ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)]

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The spatially integrated heat-weighted gradient
is measurable over the incoming time window. -/
private theorem roughJump_weighted_gradient_meas_internal {s T b : ℝ}
    (hb : 0 < b) (x : Torus2) {d : Fin 2 → Fin 2 → ℝ × Torus2 → 𝔤}
    (hd : ∀ i j, ContinuousOn (d i j) (Ioo s T ×ˢ univ)) :
    AEMeasurable (fun r => ∫⁻ y, ENNReal.ofReal (torusHeatKernel (T + b - r) (x - y)) *
      ∑ i : Fin 2, ∑ j : Fin 2, ‖d i j (r, y)‖ₑ ^ 2) (volume.restrict (Ioc s T)) := by
  let k (q : ℝ × Torus2) := torusHeatKernel (T + b - q.1) (x - q.2)
  let f (q : ℝ × Torus2) := k q * ∑ i : Fin 2, ∑ j : Fin 2, ‖d i j q‖ ^ 2
  have hk : ContinuousOn k (Ioo s T ×ˢ univ) := by
    have h := roughJump_continuousOn_slab_internal (f := fun q => torusHeatKernel q.1 q.2)
      contDiffOn_torusHeatKernel_lift.continuousOn
    refine h.comp (((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd) : Continuous (fun q : ℝ × Torus2 =>
        (T + b - q.1, x - q.2)))).continuousOn ?_
    intro q hq
    exact ⟨show 0 < T + b - q.1 by linarith [hq.1.2], trivial⟩
  have hfc : ContinuousOn f (Ioo s T ×ˢ univ) := by
    simp only [f, Fin.sum_univ_two]
    exact hk.mul ((((hd 0 0).norm.pow 2).add ((hd 0 1).norm.pow 2)).add
      (((hd 1 0).norm.pow 2).add ((hd 1 1).norm.pow 2)))
  have hfin : ContinuousOn (fun r => ∫ y, f (r, y)) (Ioo s T) :=
    continuousOn_integral_of_compact_support
      (f := fun r y => f (r, y)) isCompact_univ hfc (by simp)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine (ENNReal.measurable_ofReal.comp_aemeasurable
    (hfin.aemeasurable measurableSet_Ioo)).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  have hτ : 0 < T + b - r := by linarith [hr.2]
  have hf (y : Torus2) : 0 ≤ f (r, y) := mul_nonneg (torusHeatKernel_pos hτ _).le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hc : Continuous (fun y => f (r, y)) :=
    hfc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
  change ENNReal.ofReal (∫ y, f (r, y)) = _
  rw [ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hf)]
  apply lintegral_congr
  intro y
  dsimp only [f, k]
  rw [ENNReal.ofReal_mul (torusHeatKernel_pos hτ _).le,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Internal (#100; C7). The contribution with the derivative on the curved
response uses the pre-existing weighted Duhamel square estimate. -/
theorem roughJump_roughJets_response_square_internal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b A C₀ ϰ : ℝ}
      {B : ℝ → Torus2 → Conn} {qm : Kernel Conn}
      {h : ℝ × Torus2 → Conn} {u : ℝ → Torus2 → Conn},
      0 ≤ s → s < T → T ≤ 1 → 0 < b → b ≤ 1 → T + b ≤ s + 2 → 0 ≤ A →
      IsYMFlowOn S (Ioc 0 T) B →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => B (s + r)) qm →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      (∀ r ∈ Ioc s T, ∀ x, u r x = ∫ v in s..r, ∫ y, qm (v - s) y (r - s) x (h (v, y))) →
      ∀ (x : Torus2) (i j : Fin 2) {R : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} {Q : ℝ → Torus2 → 𝔤},
      (∀ r ∈ Ioo s T, ∀ y, ‖R r y‖ ≤ torusHeatKernel (T + b - r) (x - y)) →
      (∀ r ∈ Ioo s T, ∀ y, ‖Q r y‖ ≤ A * r ^ (-(1 + κ) / 2)) →
      (∀ l k : Fin 2, ContinuousOn (fun z : ℝ × Torus2 =>
        covD S.bracket (B z.1) k (fun y => u z.1 y l) z.2) (Ioo s T ×ˢ univ)) →
      ‖∫ r in s..T, ∫ y, R r y ((2 : ℝ) • S.bracket (Q r y)
        (covD S.bracket (B r) j (fun z => u r z i) y))‖ ^ 2 ≤
        C * (‖S.bracket.toContinuousBilinearMap‖ * A) ^ 2 * T ^ (-2 * deltaLossOf ϰ) *
          roughJump_lagWeight_internal κ T b * (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) := by
  obtain ⟨C, hC, hGrad⟩ := roughJump_duhamel_responseDerivative_internal
    (n := n) (𝔤 := 𝔤) (V := V) hκ hκ₁
  refine ⟨4 * C, by positivity, ?_⟩
  intro S s T b A C₀ ϰ B qm h u hs hsT hT₁ hb hb₁ ht hA hB hqm hC₀ hLoss
    hh hu x i j R Q hR hQ hd
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let E := ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2
  let d (i j : Fin 2) (z : ℝ × Torus2) := covD S.bracket (B z.1) j (fun y => u z.1 y i) z.2
  let G (r : ℝ) := ∫⁻ y, ENNReal.ofReal (torusHeatKernel (T + b - r) (x - y)) *
    ∑ i : Fin 2, ∑ j : Fin 2, ‖d i j (r, y)‖ₑ ^ 2
  let w (r : ℝ) := ENNReal.ofReal (r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ)
  let D := 2 * N * A
  have hT := hs.trans_lt hsT
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg
    fun _ => sq_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hα : 0 ≤ deltaLossOf ϰ := by unfold deltaLossOf; positivity
  have hB' := hB.mono (show Ioc s T ⊆ Ioc 0 T from fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩)
  obtain ⟨hInt, hGrowth⟩ := roughJump_response_growth_internal S hs hsT hB hC₀ hLoss
  have hm : AEMeasurable G (volume.restrict (Ioc s T)) :=
    roughJump_weighted_gradient_meas_internal hb x (d := d) hd
  have hK := hGrad (h := fun r y => h (r, y)) S hs hsT hb hb₁ ht hB' hqm
    hh.contDiffOn hInt hu x hm
  rw [show C * T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) =
    C * roughJump_lagWeight_internal κ T b by unfold roughJump_lagWeight_internal; ring] at hK
  have hcont : Continuous h := ((IsOpenQuotientMap.id (X := ℝ)).prodMap
    torusProj_isOpenQuotientMap).continuous_comp_iff.1 hh.continuous
  have hW : (∫⁻ r in Ioc s T, w r) ^ 2 ≤
      ENNReal.ofReal (C * roughJump_lagWeight_internal κ T b) *
        ENNReal.ofReal (T ^ (-2 * deltaLossOf ϰ)) * ENNReal.ofReal E := by
    rw [← roughJump_test_extended_energy_internal hsT.le hcont]
    have hTime : T ^ (-deltaLossOf ϰ) ≤ T ^ (-2 * deltaLossOf ϰ) :=
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
    refine hK.trans ?_
    rw [mul_assoc (ENNReal.ofReal _)]
    exact mul_le_mul' (mul_le_mul_right
      (hGrowth.trans (ENNReal.ofReal_le_ofReal hTime)) _) le_rfl
  refine roughJump_sq_intervalIntegral_le_internal hsT.le
    (by unfold roughJump_lagWeight_internal; positivity) (g := fun r => ENNReal.ofReal D * w r)
    ?_ ?_
  · intro r hr
    have hr₀ := hs.trans_lt hr.1
    have hτ : 0 < T + b - r := by linarith [hr.2]
    have hc : Continuous (fun y => d i j (r, y)) :=
      (hd i j).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
    have h := roughJump_spatial_bracket_gradient_internal S hτ x (hR r hr) hc
      (show 0 ≤ A * r ^ (-(1 + κ) / 2) by positivity) (hQ r hr)
    have hG : (∫⁻ y, ENNReal.ofReal (torusHeatKernel (T + b - r) (x - y)) * ‖d i j (r, y)‖ₑ ^ 2) ≤
        G r := by
      apply lintegral_mono
      intro y
      refine mul_le_mul_right ((Finset.single_le_sum (f := fun k : Fin 2 => ‖d i k (r, y)‖ₑ ^ 2)
        (fun _ _ => bot_le) (Finset.mem_univ j)).trans ?_) _
      exact Finset.single_le_sum (f := fun l : Fin 2 => ∑ k : Fin 2, ‖d l k (r, y)‖ₑ ^ 2)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    refine h.trans (le_trans (mul_le_mul_right (ENNReal.rpow_le_rpow hG (by norm_num)) _) ?_)
    rw [show 2 * ‖S.bracket.toContinuousBilinearMap‖ * (A * r ^ (-(1 + κ) / 2)) =
      D * r ^ (-(1 + κ) / 2) by dsimp [D, N]; ring]
    change ENNReal.ofReal (D * r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal D * (ENNReal.ofReal (r ^ (-(1 + κ) / 2)) * G r ^ (1 / 2 : ℝ))
    rw [ENNReal.ofReal_mul hD, mul_assoc]
  · have hw : AEMeasurable w (volume.restrict (Ioc s T)) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable).mul
        (hm.pow_const _)
    rw [restrict_Ioo_eq_restrict_Ioc, lintegral_const_mul'' _ hw, mul_pow]
    refine (mul_le_mul' le_rfl hW).trans ?_
    have hw₀ : 0 ≤ C * roughJump_lagWeight_internal κ T b := by
      unfold roughJump_lagWeight_internal
      positivity
    rw [← ENNReal.ofReal_mul hw₀, ← ENNReal.ofReal_mul (mul_nonneg hw₀ (by positivity)),
      ← ENNReal.ofReal_pow hD, ← ENNReal.ofReal_mul (sq_nonneg D)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [D, N]
    ring_nf
    exact le_rfl

/-- Internal (#100; C7). The L-dependent incoming rough bracket bound at the forecast lag. -/
theorem roughJump_roughBracketSquare_internal_thm (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) :
    roughJump_roughBracketSquare_internal S ϰ a γ₀ Krough := by
  intro hϰ hκ ha hGap hKR
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hκ₀ : 0 < κ := pow_pos hϰ _
  obtain ⟨hα, hακ⟩ := roughJump_delta_le_one_sub_kappa_internal hϰ hκ
  obtain ⟨εJ, hεJ, Cj, hCj, hSrc⟩ := roughJump_glued_scalar_sourceDerivative_long_lag_internal S
  obtain ⟨Cu, hCu, hL4⟩ := roughJump_incoming_Lfour_amplitude_internal
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cs, hCs, hSmooth⟩ := roughJump_smoothBracket_square_internal
    (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ
  obtain ⟨Cp, hCp, hSource⟩ := roughJump_roughJets_source_square_internal
    (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ
  obtain ⟨Cg, hCg, hGrad⟩ := roughJump_roughJets_response_square_internal
    (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ
  filter_upwards [eventually_ge_atTop (108 * N)] with C₀ hC₀
  have hC₀' : 5 * N ≤ C₀ := (by linarith : 5 * N ≤ 108 * N).trans hC₀
  obtain ⟨εU, hεU, Cw, hCw, hJets⟩ := roughJump_witness_jets_internal S hϰ hκ ha hGap hKR hC₀
  let K := 8 * Cw ^ 2 + 2 * N ^ 2 * Cw ^ 4
  let Ce := 3 / (2 * Real.pi) ^ 2 * 106 * (4 / α) ^ 2
  let As := Cs * (N ^ 2 * Cw * Cu) ^ 2 * Ce
  let Ap := Cp * (N * (Cu * Cj)) ^ 2 * K
  let Ag := Cg * N ^ 2 * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hCe : 0 < Ce := by dsimp [Ce]; positivity
  have hAs : 0 ≤ As := by dsimp [As]; positivity
  have hAp : 0 ≤ Ap := by dsimp [Ap]; positivity
  have hAg : 0 ≤ Ag := by dsimp [Ag]; positivity
  refine ⟨min εU (min εJ (1 / 2)), lt_min hεU (lt_min hεJ (by norm_num)),
    3 * (1 + As + Ap + Ag), by positivity, ?_⟩
  intro ε hε δcap _hδ T b s z L d Bext Bp hT hb hs hCap hAd hPrep hW hBp
    pm pp hpm hpp x P hP h hh c e hsc _heT hSupp i u W F
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have hb₁ : b ≤ 1 := hb.2.trans (by norm_num)
  have hsT : s < T := hs.2.trans_lt (half_lt_self hT.1)
  have ht : T + b ≤ s + 2 := by linarith [hT.2, hb.2, hs.1]
  have ht' : T + b ∈ Ioc T (s + 2) := ⟨by linarith [hb.1], ht⟩
  have hε₁ : ε ≤ 1 / 2 := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₀ : ε ≤ εJ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCap' : T ≤ (min (min (timeScale1 S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hCap
  have hscal := AdmissibleRestart.timeScale1_le_ofReal_eps S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hscal
  have hMinFin : min (timeScale1 S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus) ≠ ⊤ := ne_top_of_le_ne_top hfin (min_le_left _ _)
  have hCapSm := hCap'.trans (ENNReal.toReal_mono hMinFin (min_le_left _ _))
  have hTε : T ≤ ε := by
    have h' := hCapSm.trans ((ENNReal.toReal_mono hfin (min_le_left _ _)).trans
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hscal))
    rwa [ENNReal.toReal_ofReal hε.1.le] at h'
  have hPr := hPrep.1
  unfold IsPrepared at hPr
  rw [Real.coe_toNNReal _ hT.1.le] at hPr
  obtain ⟨_, _, _, _, hBs, _, _, _, hInit, _, _, _, _, _, _, hq, _⟩ := hPr
  have hB : IsYMFlowOn S (Ioc 0 T) d.B := hInit.1.2.1
  have hB' : IsYMFlowOn S (Ioc s T) d.B := hB.mono fun _ hr => ⟨hs.1.trans_lt hr.1, hr.2⟩
  have hBs' : IsYMFlowOn S (Icc 0 T) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hLoss : lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-α)) := by
    simpa only [Real.coe_toNNReal _ hT.1.le] using hPrep.2.2.2
  obtain ⟨hInt₀, _⟩ := roughJump_response_growth_internal S le_rfl hT.1 hB hC₀' hLoss
  obtain ⟨hInt, _⟩ := roughJump_response_growth_internal S hs.1 hsT hB hC₀' hLoss
  obtain ⟨hCurvFin, hLossComb⟩ := roughJump_source_response_loss_internal S hT.1 d.B hC₀' hLoss
  obtain ⟨U, v, hw, _⟩ := hW
  have hjet := hJets ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ ⟨hT.1, hT₁⟩ hCap hAd hBs hw
  obtain ⟨_, _, _, hg, _, _, hUs, hGauge, _, _, _⟩ := hw
  let qm : Kernel Conn := fun r y t x => d.q (s + r) y (s + t) x
  have hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) qm :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs.1 hq
  have huEq (r : ℝ) (_hr : r ∈ Ioc s T) (y : Torus2) :
      u r y = ∫ v in s..r, ∫ z, qm (v - s) z (r - s) y (h (v, z)) := by
    simp only [u, qm, add_sub_cancel]
  have hcut (q : ℝ × Torus2) (hq : q.1 < c) : h q = 0 :=
    hSupp q fun hm => hq.not_ge hm.1
  have hhc : Continuous h := ((IsOpenQuotientMap.id (X := ℝ)).prodMap
    torusProj_isOpenQuotientMap).continuous_comp_iff.1 hh.continuous
  obtain ⟨m, hsm, hm⟩ := exists_between (lt_min hsc hsT)
  have hmc := hm.trans_le (min_le_left c T)
  have hmT := hm.trans_le (min_le_right c T)
  have hm₀ := hs.1.trans_lt hsm
  have hmB := hB.mono (show Icc m T ⊆ Ioc 0 T from fun _ hr => ⟨hm₀.trans_le hr.1, hr.2⟩)
  have hmBs := hBs'.mono (Icc_subset_Icc_left hm₀.le)
  have huZero (r : ℝ) (hsr : s ≤ r) (hr : r < c) (y : Torus2) : u r y = 0 := by
    calc
      _ = ∫ _ in s..r, (0 : Conn) := intervalIntegral.integral_congr_Ioo_of_le hsr (fun w hw => by
        simp [hcut (w, _) (hw.2.trans hr)])
      _ = 0 := intervalIntegral.integral_zero
  have huSm : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc m T ×ˢ univ) := by
    simpa only [u, qm, add_sub_cancel] using
      (isClassicalSolOn_duhamel_isCovHeatKernelCurv_of_Ioc
        S hsm hmT hB' hqm (h := fun r y => h (r, y)) hh.contDiffOn hInt).1
  have huc : ContinuousOn (fun q : ℝ × Torus2 => u q.1 q.2) (Icc s T ×ˢ univ) := by
    apply roughJump_zero_prefix_glue_internal
      (roughJump_continuousOn_slab_internal huSm.continuousOn)
    exact fun q (hq : q ∈ Icc s m ×ˢ univ) => huZero q.1 hq.1.1 (hq.1.2.trans_lt hmc) q.2
  let dU (i j : Fin 2) (q : ℝ × Torus2) := covD S.bracket (d.B q.1) j (fun w => u q.1 w i) q.2
  have hdU (i j : Fin 2) : ContinuousOn (dU i j) (Icc s T ×ˢ univ) := by
    refine roughJump_zero_prefix_glue_internal ?_ (fun q (hq : q ∈ Icc s m ×ˢ univ) => ?_)
    · have hPart : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2) i)
          (Icc m T ×ˢ univ) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn huSm
      exact roughJump_continuousOn_slab_internal
        ((Proofs.contDiffOn_covD_torusLift S.bracket hmT (m := (⊤ : ℕ∞)) hmB.1
          (u := fun r y => u r y i) (hPart.of_le (by simp)) j).continuousOn)
    · have hzero : (fun y : Torus2 => u q.1 y i) = 0 := funext fun y => by
        rw [huZero q.1 hq.1.1 (hq.1.2.trans_lt hmc)]
        rfl
      change covD S.bracket (d.B q.1) j (fun y => u q.1 y i) q.2 = 0
      rw [hzero]
      simp [covD, torusPartial]
  have hBp' : IsYMFlowOn S (Icc 0 (s + 2 - T)) (fun r => Bp (T + r)) :=
    (hBp.comp_const_add T).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨hPc, hPn⟩ := continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice S.bracket
    S.inner_bracket_left hpp hb.1 (by linarith) (hBp'.1.mono
      (prod_mono_left (Icc_subset_Icc_right (by linarith)))) hP
  let R (r : ℝ) (y : Torus2) := ∫ w, (P w).comp (pm (r - s) y (T - s) w)
  have hRc : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s T ×ˢ univ) :=
    roughJump_scalar_glue_cont_internal S hpm hPc
  have hRn (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖R r y‖ ≤ torusHeatKernel (T + b - r) (x - y) := by
    have hlim (w : Torus2) : Tendsto (fun r => pp r w (T + b - T) x) (𝓝[>] 0) (𝓝 (P w)) := by
      simpa only [add_sub_cancel_left] using hP w
    exact norm_integral_scalarJumpSlice_comp_isCovHeatKernel_le S hB' hBp hpm hpp ht' hlim hr y
  obtain ⟨p, hp⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S hB).1
  let p' : Kernel 𝔤 := fun r y t x => p (s + r) y (s + t) x
  have hp' : IsCovHeatKernel S.bracket (T - s) (fun r => d.B (s + r)) p' :=
    IsFundamentalSolOn.comp_const_add hs.1 hp
  have hBS : IsYMFlowOn S (Ioc 0 (T - s)) (fun r => d.B (s + r)) :=
    (hB'.comp_const_add s).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hUni := (exists_isCovHeatKernel_bracket_and_unique_on S hBS).2 pm p' hpm hp'
  have hR_eq (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      R r y = ∫ w, (P w).comp (p r y T w) := by
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [hUni (r - s) y (T - s) w (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 s) le_rfl]
    simp only [p', add_sub_cancel]
  let J (r : ℝ) (y : Torus2) :=
    ∫ w, (P w).comp (Proofs.mixedKernelRow S.bracket d.B p T [] [i] 0 r y T w)
  have hJc (r : ℝ) (hr : r ∈ Ioo s T) : Continuous (J r) := by
    have hrow := roughJump_continuous_source_row_internal S (hs.1.trans_lt hr.1) hr.2 hB hp i
    have hc := (hPc.comp continuous_snd).clm_comp hrow
    simpa only [J, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hc isCompact_univ
  let Curv (r : ℝ) (y : Torus2) := curvature S (d.Bplus r) y 0 1
  let CurvSup r := ⨆ y : Torus2, ‖Curv r y‖
  let Cross (r : ℝ) (y : Torus2) := S.matrixAdjointOperator (d.g r y)
    (S.bracket (U r y i) (Curv r y))
  let Q₀ (r : ℝ) (y : Torus2) :=
    covariantCurl S (d.Bplus r) (U r) y + S.bracket (U r y 0) (U r y 1)
  let Q (r : ℝ) (y : Torus2) := S.matrixAdjointOperator (d.g r y) (Q₀ r y)
  let Z (r : ℝ) (y : Torus2) :=
    roughJump_curvatureDerivative_internal S d.B i (r, y) - F (r, y) - Cross r y
  let Bkt (f v : ℝ → Torus2 → 𝔤) (q : ℝ × Torus2) :=
    (2 : ℝ) • S.bracket (f q.1 q.2) (v q.1 q.2)
  let resp r y := u r y i
  let grad r y := dU i i (r, y)
  have hGeom (r : ℝ) (hr : r ∈ Icc m T) (y : Torus2) :
      Z r y = covD S.bracket (d.B r) i (Q r) y := by
    have hpos : r ∈ Ioc 0 T := ⟨hm₀.trans_le hr.1, hr.2⟩
    have h := roughJump_curvatureDerivative_split_internal S
      ((contDiff_torusLift_slice hmBs.1 hr).of_le (by simp))
      ((contDiff_torusLift_slice hUs hpos).of_le (by simp)) (hGauge r hpos) i y
    change roughJump_curvatureDerivative_internal S d.B i (r, y) - F (r, y) =
      Cross r y + _ at h
    dsimp only [Z]
    rw [h, add_sub_cancel_left]
  have hQgSm (r : ℝ) (hr : r ∈ Icc m T) : ContDiff ℝ 1 (Q r ∘ torusProj) := by
    have hpos : r ∈ Ioc 0 T := ⟨hm₀.trans_le hr.1, hr.2⟩
    have hUs' := contDiff_torusLift_slice hUs hpos
    have hAs' := contDiff_torusLift_slice hmBs.1 hr
    have hA (i : Fin 2) : Differentiable ℝ (fun y => d.Bplus r (torusProj y) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
        (hAs'.differentiable (by simp))
    have hU (i : Fin 2) : Differentiable ℝ (fun y => U r (torusProj y) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
        (hUs'.differentiable (by simp))
    have hQeq (y : Torus2) : Q₀ r y = curvature S (d.Bplus r + U r) y 0 1 - Curv r y := by
      dsimp only [Q₀, Curv]
      rw [curvature_zero_one_add_covariantCurl S hA hU]
      abel
    have hdiff (A : Torus2 → Conn) (hA : ContDiff ℝ ∞ (A ∘ torusProj)) :
        ContDiff ℝ 1 ((fun y => curvature S A y 0 1) ∘ torusProj) :=
      contDiff_curvature S (m := 1) (hA.of_le (by simp)) 0 1
    have hQ' : ContDiff ℝ 1 (Q₀ r ∘ torusProj) := by
      simp only [Function.comp_def, hQeq]
      exact (hdiff (d.Bplus r + U r) (hAs'.add hUs')).sub (hdiff (d.Bplus r) hAs')
    have hg' : IsSmoothGauge S (d.g r) :=
      contDiff_torusLift_slice (f := fun r y => gaugeMatrix S (d.g r) y) hg hpos
    exact ((roughJump_adjoint_smooth_internal S (d.g r) hg').of_le (by simp)).clm_apply hQ'
  have hGC := roughJump_adjoint_cont_internal S (hg.mono (prod_mono_left
    (show Icc m T ⊆ Ioc 0 T from fun _ hr => ⟨hm₀.trans_le hr.1, hr.2⟩)))
  have hUm := hUs.mono (prod_mono_left (show Icc m T ⊆ Ioc 0 T from
    fun _ hr => ⟨hm₀.trans_le hr.1, hr.2⟩))
  have hUc := roughJump_continuousOn_slab_internal
    (f := fun q => U q.1 q.2) hUm.continuousOn
  have hCurvc := roughJump_continuousOn_slab_internal (f := fun q => Curv q.1 q.2)
    (Proofs.contDiffOn_curvature_torusLift S hmT (m := (⊤ : ℕ∞))
      (hmBs.1.of_le (by simp)) 0 1).continuousOn
  let pr (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let br := S.bracket.toContinuousBilinearMap
  have hCross : ContinuousOn (fun q : ℝ × Torus2 => Cross q.1 q.2) (Icc m T ×ˢ univ) :=
    hGC.clm_apply ((br.continuous.comp_continuousOn
      ((pr i).continuous.comp_continuousOn hUc)).clm_apply hCurvc)
  have hF : ContinuousOn F (Icc m T ×ˢ univ) :=
    hGC.clm_apply (roughJump_curvatureDerivative_cont_internal S hmT hmBs i)
  have hFull := roughJump_curvatureDerivative_cont_internal S hmT hmB i
  have hZ : ContinuousOn (fun q : ℝ × Torus2 => Z q.1 q.2) (Icc m T ×ˢ univ) :=
    (hFull.sub hF).sub hCross
  have hQ0c : ContinuousOn (fun q : ℝ × Torus2 => Q₀ q.1 q.2) (Icc m T ×ˢ univ) := by
    have hSm := Proofs.contDiffOn_curvature_torusLift S hmT (m := (⊤ : ℕ∞))
      (B := fun r => d.Bplus r + U r) ((hmBs.1.add hUm).of_le (by simp)) 0 1
    have hSmc := roughJump_continuousOn_slab_internal
      (f := fun q => curvature S (d.Bplus q.1 + U q.1) q.2 0 1) hSm.continuousOn
    refine (hSmc.sub hCurvc).congr ?_
    intro q hq
    have h1 (j : Fin 2) := (pr j).differentiable.comp
      ((contDiff_torusLift_slice hmBs.1 hq.1).differentiable (by simp))
    have h2 (j : Fin 2) := (pr j).differentiable.comp
      ((contDiff_torusLift_slice hUm hq.1).differentiable (by simp))
    change Q₀ q.1 q.2 = curvature S (d.Bplus q.1 + U q.1) q.2 0 1 - Curv q.1 q.2
    dsimp only [Q₀, Curv]
    rw [curvature_zero_one_add_covariantCurl S h1 h2]
    abel
  have hQc := hGC.clm_apply hQ0c
  have hresp : ContinuousOn (fun q : ℝ × Torus2 => resp q.1 q.2) (Icc s T ×ˢ univ) :=
    (pr i).continuous.comp_continuousOn huc
  have hgrad : ContinuousOn (fun q : ℝ × Torus2 => grad q.1 q.2) (Icc s T ×ˢ univ) := hdU i i
  have hbracket {f v : ℝ → Torus2 → 𝔤}
      (hf : ContinuousOn (fun q : ℝ × Torus2 => f q.1 q.2) (Icc m T ×ˢ univ))
      (hv : ContinuousOn (fun q : ℝ × Torus2 => v q.1 q.2) (Icc s T ×ˢ univ))
      (hz : ∀ r ∈ Icc s m, ∀ y, v r y = 0) :
      ContinuousOn (Bkt f v) (Icc s T ×ˢ univ) := by
    refine roughJump_zero_prefix_glue_internal ?_ (fun q (hq : q ∈ Icc s m ×ˢ univ) => ?_)
    · exact ((br.continuous.comp_continuousOn hf).clm_apply
        (hv.mono (prod_mono_left (Icc_subset_Icc_left hsm.le)))).const_smul (2 : ℝ)
    · simp [Bkt, hz q.1 hq.1 q.2]
  have hzResp (r : ℝ) (hr : r ∈ Icc s m) (y : Torus2) : resp r y = 0 := by
    simp [resp, huZero r hr.1 (hr.2.trans_lt hmc) y]
  have hzGrad (r : ℝ) (hr : r ∈ Icc s m) (y : Torus2) : grad r y = 0 := by
    have hzero : (fun w : Torus2 => u r w i) = 0 := funext fun w => hzResp r hr w
    change covD S.bracket (d.B r) i (fun y => u r y i) y = 0
    rw [hzero]
    simp [covD, torusPartial]
  have hWB : ContinuousOn W (Icc s T ×ˢ univ) :=
    hbracket (f := fun r y => roughJump_curvatureDerivative_internal S d.B i (r, y))
      (v := resp) hFull hresp hzResp
  have hFB := hbracket (f := fun r y => F (r, y)) (v := resp) hF hresp hzResp
  have hSB := hbracket (f := Cross) (v := resp) hCross hresp hzResp
  have hDB := hbracket (f := Z) (v := resp) hZ hresp hzResp
  have hGB := hbracket (f := Q) (v := grad) hQc hgrad hzGrad
  let H (f : ℝ × Torus2 → 𝔤) (r : ℝ) := ∫ y, R r y (f (r, y))
  let Srow := H (Bkt Cross resp)
  let Drow := H (Bkt Z resp)
  let Grow := H (Bkt Q grad)
  let Jrow (r : ℝ) := ∫ y, J r y (Bkt Q resp (r, y))
  have hIntR {f : ℝ × Torus2 → 𝔤} (hf : ContinuousOn f (Icc s T ×ˢ univ)) :
      IntervalIntegrable (H f) volume s T :=
    roughJump_glued_scalar_integrable_internal hsT hb.1 x hRc hRn hf
  have hdec (r : ℝ) (hr : r ∈ Ioo s T) : H W r = H (Bkt (fun r y => F (r, y)) resp) r +
      Srow r + Drow r := by
    have hc : Continuous (R r) := hRc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
    have hi {f : ℝ × Torus2 → 𝔤} (hf : ContinuousOn f (Icc s T ×ˢ univ)) :
        Integrable (fun y => R r y (f (r, y))) :=
      (hc.clm_apply (hf.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨Ioo_subset_Icc_self hr, trivial⟩))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have h₁ := integral_add (hi hFB) (hi hSB)
    have h₂ := integral_add ((hi hFB).add (hi hSB)) (hi hDB)
    dsimp only [H, Srow, Drow]
    simp only [Pi.add_apply] at h₁ h₂
    rw [← h₁, ← h₂]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    change R r y ((2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S d.B i (r, y)) (resp r y)) = _
    simp only [Bkt, Z, map_sub, LinearMap.sub_apply, smul_sub]
    simp only [map_smul]
    abel
  have hibp (r : ℝ) (hr : r ∈ Ioo s T) : Drow r = -Jrow r - Grow r := by
    rcases le_total m r with hmr | hrm
    · have hrr : r ∈ Icc m T := ⟨hmr, hr.2.le⟩
      have huS : ContDiff ℝ 1 (resp r ∘ torusProj) :=
        (pr i).contDiff.comp ((contDiff_torusLift_slice huSm hrr).of_le (by simp))
      have hh := roughJump_glued_source_ibp_internal S (hs.1.trans_lt hr.1) hr.2
        hB hp i hPc (hQgSm r hrr) huS
      have hh' := congrArg ((2 : ℝ) • ·) hh
      dsimp only [Drow, Jrow, Grow, H, Bkt, grad, dU]
      simp_rw [hGeom r hrr, hR_eq r hr, map_smul, integral_smul]
      simpa only [smul_sub, smul_neg, J] using hh'
    · have hz (y : Torus2) := hzResp r ⟨hr.1.le, hrm⟩ y
      have hz' (y : Torus2) := hzGrad r ⟨hr.1.le, hrm⟩ y
      simp [Drow, Jrow, Grow, H, Bkt, hz, hz']
  have hIntJ : IntervalIntegrable Jrow volume s T := by
    refine (((hIntR hDB).neg).sub (hIntR hGB)).congr_uIoo ?_
    intro r hr
    rw [uIoo_of_le hsT.le] at hr
    change -Drow r - Grow r = Jrow r
    rw [hibp r hr]
    abel
  have hSplit : roughJump_scalarThroughJump_internal s T pm P W -
      roughJump_incomingBracket_internal S s T pm P u i F =
      (∫ r in s..T, Srow r) - (∫ r in s..T, Jrow r) - (∫ r in s..T, Grow r) := by
    rw [roughJump_scalarThroughJump_eq_internal S hsT hB' hpm hPc hWB]
    change (∫ r in s..T, H W r) - (∫ r in s..T, H (Bkt (fun r y => F (r, y)) resp) r) = _
    have hsub : (∫ r in s..T, -Jrow r - Grow r) =
        (∫ r in s..T, -Jrow r) - (∫ r in s..T, Grow r) :=
      intervalIntegral.integral_sub
        (show IntervalIntegrable (fun r => -Jrow r) volume s T from hIntJ.neg)
        (show IntervalIntegrable Grow volume s T from hIntR hGB)
    rw [intervalIntegral.integral_congr_Ioo_of_le hsT.le hdec,
      intervalIntegral.integral_add ((hIntR hFB).add (hIntR hSB)) (hIntR hDB),
      intervalIntegral.integral_add (hIntR hFB) (hIntR hSB),
      intervalIntegral.integral_congr_Ioo_of_le hsT.le hibp, hsub, intervalIntegral.integral_neg]
    abel
  let Lr := (L : ℝ)
  let Budget := Lr ^ (2 * a) * T ^ (-α) + Lr ^ (4 * a)
  let Tloss := T ^ (-α)
  let jet := Cw * Lr ^ a * T ^ (-(α / 4))
  let qAmp := Real.sqrt (K * Budget)
  let E := ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2
  let X := ∫ r in (0 : ℝ)..T, ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖
  let G := Real.exp (2 * N * X)
  let M := (curvNorm S d.B (fun r => curvature S (d.B r)) 0 T 1).toReal
  let Amp := Cu * G * E ^ (1 / 2 : ℝ)
  let Lag := roughJump_lagWeight_internal κ T b
  let Common := Tloss ^ 2 * Lag * Budget * E
  have hLr : 0 ≤ Lr := Nat.cast_nonneg _
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg
    fun _ => sq_nonneg _
  have hJet₀ : 0 ≤ jet :=
    mul_nonneg (mul_nonneg hCw.le (Real.rpow_nonneg hLr a)) (Real.rpow_nonneg hT.1.le _)
  have hBudget : 0 ≤ Budget := by dsimp only [Budget]; positivity [hT.1, hLr]
  have hAmp : 0 ≤ Amp := by dsimp [Amp, G]; positivity
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hTloss : 0 ≤ Tloss := Real.rpow_nonneg hT.1.le _
  have hLag : 0 ≤ Lag := by dsimp [Lag, roughJump_lagWeight_internal]; positivity [hT.1, hb.1]
  have hCommon : 0 ≤ Common := by dsimp only [Common]; positivity
  have hG_le : G ≤ Tloss :=
    (le_mul_of_one_le_right hG (le_add_of_nonneg_right hM)).trans hLossComb
  have hAmp_le : Amp ≤ Cu * Tloss * E ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le hCu.le) (by positivity)
  have hAmpComb : Amp * (Cj * (1 + M)) ≤ (Cu * Cj) * Tloss * E ^ (1 / 2 : ℝ) := by
    calc
      _ = (Cu * Cj) * (G * (1 + M)) * E ^ (1 / 2 : ℝ) := by dsimp only [Amp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLossComb (by positivity)) (by positivity)
  have hU_bound (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖U r y‖ ≤ jet * r ^ (-(κ / 2)) := by
    have hr₀ := hs.1.trans_lt hr.1
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _), mul_comm]
    exact (hjet r ⟨hr₀, hr.2.le⟩ y).1
  have hQ_bound (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖Q r y‖ ≤ qAmp * r ^ (-(1 + κ) / 2) := by
    have hr₀ := hs.1.trans_lt hr.1
    have hJ := hjet r ⟨hr₀, hr.2.le⟩ y
    have hQsq := roughJump_curvature_remainder_sq_internal S hr₀ hr.2.le hT₁ hCw.le
      (Real.rpow_nonneg hLr a) hα.le hακ (d.Bplus r) (U r) y hJ.1 hJ.2
    change (r ^ ((1 + κ) / 2) * ‖Q₀ r y‖) ^ 2 ≤
      K * ((Lr ^ a) ^ 2 * T ^ (-α) + (Lr ^ a) ^ 4) at hQsq
    rw [← Real.rpow_mul_natCast hLr, ← Real.rpow_mul_natCast hLr,
      show a * (2 : ℕ) = 2 * a by push_cast; ring,
      show a * (4 : ℕ) = 4 * a by push_cast; ring] at hQsq
    have hq : r ^ ((1 + κ) / 2) * ‖Q₀ r y‖ ≤ qAmp := Real.le_sqrt_of_sq_le hQsq
    change ‖S.matrixAdjointOperator (d.g r y) (Q₀ r y)‖ ≤ _
    rw [S.norm_matrixAdjointOperator_apply, show -(1 + κ) / 2 = -((1 + κ) / 2) by ring,
      Real.rpow_neg hr₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _), mul_comm]
    exact hq
  have hRc' (r : ℝ) (hr : r ∈ Ioo s T) : Continuous (R r) :=
    hRc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
  have huc' (r : ℝ) (hr : r ∈ Ioo s T) : Continuous (u r) :=
    huc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨Ioo_subset_Icc_self hr, trivial⟩)
  have hresp' (r : ℝ) (hr : r ∈ Ioo s T) : Continuous (resp r) :=
    (pr i).continuous.comp (huc' r hr)
  have hv4 (r : ℝ) (hr : r ∈ Ioo s T) :
      (∫ y, ‖resp r y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ Amp * r ^ (1 / 4 : ℝ) :=
    (roughJump_Lfour_component_le_internal (huc' r hr) i).trans
      ((hL4 S hs.1 hsT (hT₁.trans (by norm_num)) hB hq hInt₀ hhc.continuousOn
        (fun q hq => hcut q (hq.trans hsc)) r hr).trans_eq (by dsimp [Amp]; ring))
  have hCurvSup : ContinuousOn CurvSup (Icc 0 T) :=
    hBs'.continuousOn_iSup_norm_curvature S hT.1
  have hCurvSup₀ (r : ℝ) : 0 ≤ CurvSup r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hCross_n (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖Cross r y‖ ≤ (N * jet) * r ^ (-(κ / 2)) * CurvSup r := by
    change ‖S.matrixAdjointOperator (d.g r y) (S.bracket (U r y i) (Curv r y))‖ ≤ _
    rw [S.norm_matrixAdjointOperator_apply]
    have hU := (PiLp.norm_apply_le (U r y) i).trans (hU_bound r hr y)
    have hF := (curvatureJet_norm_le_iSup_of_isYMFlowOn S hT.1 hBs').1
      r ⟨hs.1.trans hr.1.le, hr.2.le⟩ y
    exact (br.le_opNorm₂ _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hU hN)
      hF (norm_nonneg _) (by positivity [hs.1.trans hr.1.le])).trans_eq (by ring))
  have hCE : T * (∫ r in 0..T, CurvSup r ^ 2) ≤ Ce * T ^ (-(α / 2)) := by
    have hlog := roughJump_smooth_curvature_log_internal hα hT.1 hT₁
    have hC :=
      hBs.mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale S δcap (rOf ϰ) γ₀
        hε.1 hε₁ hT.1 hCapSm
    have hε_le : ε ≤ 1 := hε₁.trans (by norm_num)
    refine hC.trans ?_
    calc
      _ ≤ (3 / (2 * Real.pi) ^ 2) * (106 * 1 * ((4 / α) ^ 2 * T ^ (-(α / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hε_le (by norm_num))
          hlog (sq_nonneg _) (by positivity)) (by positivity)
      _ = _ := by dsimp only [Ce]; ring
  have hSrow : ‖∫ r in s..T, Srow r‖ ^ 2 ≤ As * Common := by
    have h := hSmooth S hs.1 hsT hb.1 hb₁ ht (A := N * jet) (H := Amp) (by positivity) hAmp
      x hCurvSup hCurvSup₀ (fun r hr => ⟨hRc' r hr, hresp' r hr⟩) hRn hCross_n hv4
    refine h.trans ?_
    change Cs * (N * (N * jet) * Amp) ^ 2 * Lag *
      (T * ∫ r in 0..T, CurvSup r ^ 2) ≤ _
    have hC₀ : 0 ≤ T * ∫ r in 0..T, CurvSup r ^ 2 :=
      mul_nonneg hT.1.le (intervalIntegral.integral_nonneg hT.1.le fun _ _ => sq_nonneg _)
    have hA := pow_le_pow_left₀ (show 0 ≤ N * (N * jet) * Amp by positivity)
      (mul_le_mul_of_nonneg_left hAmp_le (show 0 ≤ N * (N * jet) by positivity)) 2
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hCs.le) hLag)
      hCE hC₀ (by positivity)).trans ?_
    have hpow : (Lr ^ a) ^ 2 = Lr ^ (2 * a) := by
      rw [← Real.rpow_mul_natCast hLr]
      congr 1
      push_cast
      ring
    have hTL : (T ^ (-(α / 4))) ^ 2 * T ^ (-(α / 2)) = Tloss := by
      rw [← Real.rpow_mul_natCast hT.1.le, ← Real.rpow_add hT.1]
      dsimp only [Tloss]
      congr 1
      push_cast
      ring
    have hEpow : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.rpow_mul_natCast hE]
      norm_num
    calc
      _ = As * (Tloss ^ 2 * Lag * (Lr ^ (2 * a) *
          ((T ^ (-(α / 4))) ^ 2 * T ^ (-(α / 2)))) * E) := by
        dsimp only [jet, As]
        simp only [mul_pow, hpow, hEpow]
        ring
      _ ≤ _ := by
        rw [hTL]
        apply mul_le_mul_of_nonneg_left _ hAs
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg hLr _)) (by positivity)) hE
  have hJrow : ‖∫ r in s..T, Jrow r‖ ^ 2 ≤ Ap * Common := by
    have hJL (r : ℝ) (hr : r ∈ Ioo s T) :
        (∫ y, ‖J r y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
        Cj * (1 + M) * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ) :=
      hSrc hB hp (hs.1.trans_lt hr.1) hr.2 (hTε.trans hε₀) hb.1 hb₁ hCurvFin i x hPn
    have h := hSource S hs.1 hsT hb.1 hb₁ (A := qAmp) (H := Amp) (D := Cj * (1 + M))
      (Real.sqrt_nonneg _) hAmp (by positivity) (fun r hr => ⟨hJc r hr, hresp' r hr⟩)
      hJL hQ_bound hv4
    refine h.trans ?_
    change Cp * (N * qAmp * (Amp * (Cj * (1 + M)))) ^ 2 * Lag ≤ _
    have hqPow : qAmp ^ 2 = K * Budget := Real.sq_sqrt (by positivity)
    have hEpow : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.rpow_mul_natCast hE]
      norm_num
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ N * qAmp * (Amp * (Cj * (1 + M))) by positivity)
      (mul_le_mul_of_nonneg_left hAmpComb (by positivity)) 2) hCp.le) hLag).trans_eq ?_
    dsimp only [Ap, Common]
    simp only [mul_pow, hqPow, hEpow]
    ring
  have hGrow : ‖∫ r in s..T, Grow r‖ ^ 2 ≤ Ag * Common := by
    have h := hGrad S hs.1 hsT hT₁ hb.1 hb₁ ht (A := qAmp) (Real.sqrt_nonneg _)
      hB hqm hC₀' hLoss hh huEq x i i hRn hQ_bound
      (fun l k => (hdU l k).mono (prod_mono_left Ioo_subset_Icc_self))
    refine h.trans_eq ?_
    have hTl : T ^ (-2 * α) = Tloss ^ 2 := by
      rw [show Tloss = T ^ (-α) from rfl, ← Real.rpow_mul_natCast hT.1.le]
      congr 1
      push_cast
      ring
    change Cg * (N * qAmp) ^ 2 * T ^ (-2 * α) * Lag * E = _
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ K * Budget by positivity), hTl]
    dsimp only [Ag, Common]
    ring
  rw [hSplit]
  let a₀ := ∫ r in s..T, Srow r
  let a₁ := ∫ r in s..T, Jrow r
  let a₂ := ∫ r in s..T, Grow r
  change ‖a₀ - a₁ - a₂‖ ^ 2 ≤ _
  have hnorm₁ := norm_sub_le a₀ a₁
  have hnorm : ‖a₀ - a₁ - a₂‖ ≤ ‖a₀‖ + ‖a₁‖ + ‖a₂‖ :=
    (norm_sub_le (a₀ - a₁) a₂).trans (add_le_add_left hnorm₁ _)
  have hSq : (‖a₀‖ + ‖a₁‖ + ‖a₂‖) ^ 2 ≤ 3 * (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖a₀‖ - ‖a₁‖), sq_nonneg (‖a₀‖ - ‖a₂‖),
      sq_nonneg (‖a₁‖ - ‖a₂‖)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hSq.trans ?_)
  have hsum := add_le_add (add_le_add hSrow hJrow) hGrow
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
  have hC : 3 * (As * Common + Ap * Common + Ag * Common) ≤ 3 * (1 + As + Ap + Ag) * Common :=
    (show 3 * (As * Common + Ap * Common + Ag * Common) =
      3 * (As + Ap + Ag) * Common by ring).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hCommon)
  refine hC.trans_eq ?_
  have hEq : Tloss ^ 2 * T ^ (1 / 4 : ℝ) = T ^ (-2 * α + 1 / 4) := by
    rw [show Tloss = T ^ (-α) from rfl, ← Real.rpow_mul_natCast hT.1.le, ← Real.rpow_add hT.1]
    congr 1
    push_cast
    ring
  dsimp only [Common, Lag, roughJump_lagWeight_internal, Budget, Lr]
  rw [show Tloss ^ 2 * (T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ)) =
    (Tloss ^ 2 * T ^ (1 / 4 : ℝ)) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) by ring, hEq]
  dsimp only [α, κ, E]
  ring

/-- Internal (#100; C7). The five-term deterministic glued curl-square bound. -/
theorem roughJump_gluedCurlSquare_internal_thm (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) :
    roughJump_gluedCurlSquare_internal S ϰ a γ₀ Krough :=
  roughJump_gluedCurlSquare_of_roughBracketSquare_internal S
    (roughJump_roughBracketSquare_internal_thm S ϰ a γ₀ Krough)

/-- Internal (#100; C7). The integrated rough-jump forecast square bound. -/
theorem roughJumpForecastSquare_internal_thm (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) :
    roughJumpForecastSquare_internal S ϰ a γ₀ Krough :=
  roughJumpForecastSquare_of_gluedCurlSquare_internal S
    (roughJump_gluedCurlSquare_internal_thm S ϰ a γ₀ Krough)

end YangMillsGlobal

end
