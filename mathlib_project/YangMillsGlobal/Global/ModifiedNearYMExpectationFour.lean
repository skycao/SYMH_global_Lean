/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedNearYMExpectationThree

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.NormedSpace
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.ModifiedForecastMomentsTwo
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeReferenceDefect
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.RefinedUhSingularStart
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.RoughComparison
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryRoughJumpSeven
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedUhL2Forcing
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.SmoothUniqueness

/-! # Near-Yang–Mills expectation on the modified run -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; curl-square). A smooth adjoint gauge is continuous jointly in time and space. -/
private theorem nearYM_adjoint_cont_internal (S : YMHSetting n 𝔤 V) {D : Set ℝ}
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

/-- Internal (#98; curl-square). The adjoint of a smooth gauge has a smooth spatial lift. -/
private theorem nearYM_adjoint_smooth_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#98; curl-square). Smooth supported tests can be integrated before
applying the glued scalar row. -/
private theorem nearYM_scalarThroughJump_eq_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#98; curl-square). The bounded-lag scalar glue integrates continuous
sources on the closed incoming slab. -/
private theorem nearYM_glued_scalar_integrable_internal {s T b : ℝ}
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

/-- Internal (#98; TeX L12570–12593). The incoming rough bracket estimate holds
at each loss coefficient above the C7 threshold. -/
theorem nearYM_roughBracket_of_threshold_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ Krough : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) (hKR : 0 < Krough) :
    nearYM_roughBracketAt_internal S C₀ ϰ a γ₀ Krough := by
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
    exact ((nearYM_adjoint_smooth_internal S (d.g r) hg').of_le (by simp)).clm_apply hQ'
  have hGC := nearYM_adjoint_cont_internal S (hg.mono (prod_mono_left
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
    nearYM_glued_scalar_integrable_internal hsT hb.1 x hRc hRn hf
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
    rw [nearYM_scalarThroughJump_eq_internal S hsT hB' hpm hPc hWB]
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

/-- Internal (#98; TeX L12570–12593). The five-term curl-square estimate at
every loss coefficient above the explicit C7 threshold. -/
theorem nearYM_gluedCurlSquare_of_outgoingBounds_at_threshold_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ Krough : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) (hKrough : 0 < Krough) :
    nearYM_gluedCurlSquareAt_internal S C₀ ϰ a γ₀ Krough := by
  have hFive : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ := by
    linarith only [hC₀, norm_nonneg S.bracket.toContinuousBilinearMap]
  exact nearYM_gluedCurlSquare_of_outgoingBounds S hϰ hκ hFive
    (nearYM_roughBracket_of_threshold_internal S hC₀ hϰ hκ ha hGap hKrough)

/-- Internal (#98; TeX L14857–14868). The four no-jump terms of C7 bound the
modified midpoint curl trace at the inverse-step scale. -/
theorem nearYM_midpointCurlTrace_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ Krough : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * (2 * a) + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) (hKrough : 0 < Krough)
    (hScale : 4 * deltaLossOf ϰ + 6 * a + kappaOf ϰ ≤ 1)
    (hRoughScale : 3 * deltaLossOf ϰ + 2 * kappaOf ϰ + 8 * a ≤ 1) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
        ∀ (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients),
        0 ≤ k.Cchange → 0 ≤ k.c₄ → 0 ≤ k.cᵣ →
        ∀ {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)},
          OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
          ∀ b : RestartState S ϰ a ε δ γ₀, plannedHalf D k b ≠ 0 →
          let T : ℝ := stateCap S ϰ a ε δ γ₀ b
          let m := T / 2
          let d := D.base.plan b
          T ∈ Ioc (0 : ℝ) (1 / 128) →
          (∫ x : Torus2, ∫ ζ in Prod.fst ⁻¹' Ioo (0 : ℝ) m, ∑ i,
            ‖covariantCurl S (d.B T)
              (fun y => d.q ζ.1 ζ.2 T y (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
            2 * C * (5 + 5 * (16 * k.Cchange + 1) + 2 * (Krough * (1 + 2 / a)) ^ 2) * T⁻¹ := by
  let K := 5 * ‖S.bracket.toContinuousBilinearMap‖
  have hFive : K ≤ C₀ := (show K ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ by
    dsimp [K]
    linarith only [norm_nonneg S.bracket.toContinuousBilinearMap]).trans hC₀
  obtain ⟨ε₀, hε₀, C, hC, hSquare⟩ :=
    nearYM_gluedCurlSquare_of_outgoingBounds_at_threshold_internal S hC₀ hϰ hκ
      (by positivity) hGap hKrough
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), C, hC, ?_⟩
  intro ε hε δ hδ D k hChange hc₄ hcᵣ χ ρ E hMap b hActive T m d hT
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  have hκ₀ : 0 ≤ κ := pow_nonneg hϰ.le _
  have hα₀ : 0 ≤ α := pow_nonneg hϰ.le _
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith only [hκ]
  have hm : 0 < m := half_pos hT.1
  have hmT : m < T := half_lt_self hT.1
  have hmt : m ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hm, hmT.le.trans hT.2⟩
  have hmm : m + m = T := by dsimp only [m]; ring
  have hLag : T - m = m := by linarith only [hmm]
  obtain ⟨hPrep, hSlab, hW, _, hInit⟩ := hMap.2.2.2.1 b
  have hC₀₀ : 0 ≤ C₀ := (show 0 ≤ K by dsimp [K]; positivity).trans hFive
  have hW' := nearYM_iterationWitness_restrict_internal S hC₀₀ ha.le hKrough.le
    (hT.2.trans (by norm_num)) hm hmT.le hSlab.2.2.2.2.1 hW
  obtain ⟨hL, hA, hH, hAN, hHN⟩ := b.property
  have hLevel : (1 : ℝ≥0∞) ≤ (b.val.2 : ℝ≥0∞) := by exact_mod_cast hL
  have hLevel' := ENNReal.rpow_le_rpow_of_exponent_le hLevel (show a ≤ 2 * a by linarith)
  have hAd : IsLAdmissible S ϰ (2 * a) ε δ γ₀ b.val.2 b.val.1 :=
    ⟨hL, hA, hH, hAN.trans hLevel', hHN.trans hLevel'⟩
  have hmNN : (m.toNNReal : ℝ) = m := Real.coe_toNNReal _ hm.le
  have hPrep' := nearYM_incomingCapPreparation_mono_internal S hC₀₀ hWeight hα₀
    (m := m.toNNReal) (NNReal.coe_pos.mp (hmNN.symm ▸ hm))
    (NNReal.coe_le_coe.mp (hmNN.symm ▸ hmT.le)) hPrep
  obtain ⟨Bp, hBp, hAgree, hGrowth, hDrop⟩ := nearYM_activeMidpoint_of_ordinaryMap_internal S ha
    ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ hκ₀ hα₀ hFive hKrough.le D k hChange hc₄ hcᵣ
    hMap b hActive hT.1
  have hBend : Bp m = d.B T :=
    (show Bp m = d.B (m + m) from hAgree ⟨hm.le, le_rfl⟩).trans (congrArg d.B hmm)
  let Bext (r : ℝ) := Bp (-m + r)
  have hBext : IsYMFlowOn S (Icc m 2) Bext := by
    exact (hBp.1.comp_const_add (-m)).mono fun r (hr : r ∈ Icc m 2) => by
      change 0 ≤ -m + r
      linarith only [hr.1]
  obtain ⟨qp, hqp₀, Kp, hKp₀⟩ := exists_jumpKernel_data S (a := 0)
    (show m < 0 + 2 by linarith only [hmt.2]) (by simpa only [zero_add] using hBext)
  have hext : (fun r => Bext (m + r)) = Bp := by
    funext r
    simp only [Bext, ← add_assoc, neg_add_cancel, zero_add]
  rw [hext] at hqp₀
  simp only [zero_add] at hqp₀ hKp₀
  have hm₂ : m ≤ 2 - m := by linarith only [hmt.2]
  have hqp := IsCovHeatKernelCurv.mono_horizon S S.bracket hm₂ hqp₀
  have hKp (x y : Torus2) : Tendsto (fun r => qp r y (T - m) x) (𝓝[>] (0 : ℝ))
      (𝓝 (Kp T x y)) := hKp₀ T ⟨hmT, hT.2.trans (by norm_num)⟩ x y
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ := hPrep.1
  have hQEq := nearYM_noJump_kernel_internal S hm hmT hInit.1.2.1
    (by simpa only [hLag] using hAgree) hq (by simpa only [hLag] using hqp) hKp
  have hBound := hSquare ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ m m 0 b.val.1 b.val.2 d
    (d.B m) (D.base.continuation b) Bp hmt hmt ⟨le_rfl, (half_pos hm).le⟩ hmT.le
    hAd hPrep' hW' hBp hGrowth qp (by simpa only [zero_add] using hqp₀)
    Kp (by simpa only [zero_add] using hKp₀)
  dsimp only at hBound
  simp only [hmm, hBend, sub_self, norm_zero, ciSup_const, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] at hBound
  let Q (s : ℝ) (y x : Torus2) := ∫ w, (Kp T x w).comp (d.q s y m w)
  have hTraceEq : (∫ x : Torus2, ∫ ζ in Prod.fst ⁻¹' Ioo (0 : ℝ) m, ∑ i,
      ‖covariantCurl S (d.B T)
        (fun y => d.q ζ.1 ζ.2 T y (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) =
      ∫ x : Torus2, ∫ ζ in Prod.fst ⁻¹' Ioo (0 : ℝ) m, ∑ i,
        ‖covariantCurl S (d.B T) (fun y => Q ζ.1 ζ.2 y (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2 := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    apply setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst)
    intro ζ hζ
    have heq : d.q ζ.1 ζ.2 T = Q ζ.1 ζ.2 := funext (hQEq ζ.1 hζ ζ.2)
    simp only [heq]
  rw [hTraceEq]
  apply hBound.trans
  let A := 16 * k.Cchange + 1
  let D₁ := 2 * (Krough * (1 + 2 / a)) ^ 2
  have hm₁ : m ≤ 1 := hmt.2.trans (by norm_num)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hD₀ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hPow {p q : ℝ} (h : p ≤ q) : m ^ q ≤ m ^ p :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ h
  obtain ⟨_, _, _, _, hSmooth, _⟩ := hPrep.1
  have hSc := hSmooth.1.mono (show Icc (0 : ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)
  let f (r : ℝ) := ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2
  have hInt : IntervalIntegrable f volume 0 T := by
    have h := nearYM_dissipation_cont_internal S hT.1 hSc
    exact (continuousOn_integral_of_compact_support isCompact_univ (h.pow 2) (by simp))
      |>.intervalIntegrable_of_Icc hT.1.le
  have hAct := activeHalfDelay_dissipation_internal D k b hChange hc₄ hcᵣ hActive
  dsimp only [nearYMWholeSlab_dissipation] at hAct
  rw [← intervalIntegral.integral_of_le hT.1.le] at hAct
  have hSqrt := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAct 2
  have hAll : (∫ r in (0 : ℝ)..T, f r) ≤ A / T := by
    rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg hT.1.le
      fun _ _ => integral_nonneg fun _ => sq_nonneg _), div_pow, Real.sq_sqrt hA₀,
      Real.sq_sqrt hT.1.le] at hSqrt
  have hAT : A / T ≤ A * m⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hT.1 hm).2 hmT.le) hA₀
  have hIn : (∫ r in (0 : ℝ)..m, f r) ≤ A * m⁻¹ :=
    (intervalIntegral.integral_mono_interval le_rfl hm.le hmT.le
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) hInt).trans (hAll.trans hAT)
  have hE : Krough * T ^ (-2 * a) * m ^ (-(κ / 2)) * (m⁻¹ + (2 / a) * T ^ (-1 - a)) ≤
      Krough * (1 + 2 / a) * m ^ (-1 - 3 * a - κ / 2) := by
    have hE₁ : T ^ (-2 * a) ≤ m ^ (-2 * a) := by
      simpa only [neg_mul] using
        AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hm hmT.le (show 0 ≤ 2 * a by positivity)
    have hE₂ : T ^ (-1 - a) ≤ m ^ (-1 - a) := by
      rw [show -1 - a = -(1 + a) by ring]
      exact AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hm hmT.le (by positivity)
    calc
      _ ≤ Krough * m ^ (-2 * a) * m ^ (-(κ / 2)) * (m ^ (-1 - a) + (2 / a) * m ^ (-1 - a)) := by
        rw [← Real.rpow_neg_one m]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁ hKrough.le) (by positivity))
          (add_le_add (hPow (show -1 - a ≤ -1 by linarith))
            (mul_le_mul_of_nonneg_left hE₂ (by positivity))) (by positivity) (by positivity)
      _ = _ := by
        rw [show -1 - 3 * a - κ / 2 = -2 * a + -(κ / 2) + (-1 - a) by ring]
        simp only [Real.rpow_add hm]
        ring
  have hOut : (∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤
      4 * (A * m⁻¹) + D₁ * m ^ (-1 - 6 * a - κ) := by
    refine hDrop.trans ?_
    change 4 * (A / T) + 2 * (Krough * T ^ (-2 * a) * m ^ (-(κ / 2)) * _) ^ 2 * m ≤ _
    apply add_le_add (mul_le_mul_of_nonneg_left hAT (by norm_num))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hE 2) (by norm_num : (0 : ℝ) ≤ 2)) hm.le).trans_eq ?_
    have he : (m ^ (-1 - 3 * a - κ / 2)) ^ (2 : ℕ) * m = m ^ (-1 - 6 * a - κ) := by
      rw [← Real.rpow_mul_natCast hm.le, show -1 - 6 * a - κ =
        (-1 - 3 * a - κ / 2) * (2 : ℝ) + 1 by ring, Real.rpow_add hm, Real.rpow_one]
      norm_num
    calc
      _ = D₁ * ((m ^ (-1 - 3 * a - κ / 2)) ^ (2 : ℕ) * m) := by dsimp only [D₁]; ring
      _ = _ := by rw [he]
  have hTidx : T ≤ (b.val.2 : ℝ)⁻¹ := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hIdx (p : ℝ) (hp : 0 ≤ p) : (b.val.2 : ℝ) ^ p ≤ m ^ (-p) :=
    AdmissibleRestart.rpow_le_rpow_neg_of_le_inv hm (hmT.le.trans hTidx) hp
  have hT8 : T ^ (1 / 8 : ℝ) ≤ 2 * m ^ (1 / 8 : ℝ) := by
    rw [← hmm, ← two_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_nonneg hm.le _)
  have hR : m ^ (-2 * α + 1 / 4) * m ^ (-3 / 8 - 2 * κ) * T ^ (1 / 8 : ℝ) *
      ((b.val.2 : ℝ) ^ (2 * (2 * a)) * m ^ (-α) + (b.val.2 : ℝ) ^ (4 * (2 * a))) ≤ 4 * m⁻¹ := by
    calc
      _ ≤ m ^ (-2 * α + 1 / 4) * m ^ (-3 / 8 - 2 * κ) * (2 * m ^ (1 / 8 : ℝ)) *
          (m ^ (-4 * a) * m ^ (-α) + m ^ (-8 * a)) := by
        have h₄ : (b.val.2 : ℝ) ^ (2 * (2 * a)) ≤ m ^ (-4 * a) := by
          simpa only [show -(2 * (2 * a)) = -4 * a by ring] using hIdx (2 * (2 * a)) (by positivity)
        have h₈ : (b.val.2 : ℝ) ^ (4 * (2 * a)) ≤ m ^ (-8 * a) := by
          simpa only [show -(4 * (2 * a)) = -8 * a by ring] using hIdx (4 * (2 * a)) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT8 (by positivity))
          (add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity)) h₈) (by positivity)
          (by positivity)
      _ = 2 * (m ^ (-3 * α - 2 * κ - 4 * a) + m ^ (-2 * α - 2 * κ - 8 * a)) := by
        rw [show -3 * α - 2 * κ - 4 * a =
          (-2 * α + 1 / 4) + (-3 / 8 - 2 * κ) + 1 / 8 + (-4 * a) + -α by ring,
          show -2 * α - 2 * κ - 8 * a =
            (-2 * α + 1 / 4) + (-3 / 8 - 2 * κ) + 1 / 8 + (-8 * a) by ring]
        simp only [Real.rpow_add hm]
        ring
      _ ≤ _ := by
        rw [← Real.rpow_neg_one m]
        have hE₀ : 3 * α + 2 * κ + 8 * a ≤ 1 := hRoughScale
        linarith only [hPow (show -1 ≤ -3 * α - 2 * κ - 4 * a by linarith),
          hPow (show -1 ≤ -2 * α - 2 * κ - 8 * a by linarith)]
  have hS₀ : 4 * α + 6 * a + κ ≤ 1 := hScale
  have hIn' : m ^ (-2 * α + 4 / 3) * m ^ (-1 / 3 : ℝ) * (∫ r in (0 : ℝ)..m, f r) ≤ A * m⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hIn (by positivity)).trans ?_
    rw [← Real.rpow_neg_one m]
    have he : m ^ (-2 * α + 4 / 3) * m ^ (-1 / 3 : ℝ) * (A * m ^ (-1 : ℝ)) = A * m ^ (-2 * α) := by
      calc
        _ = A * (m ^ (-2 * α + 4 / 3) * m ^ (-1 / 3 : ℝ) * m ^ (-1 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hm, ← Real.rpow_add hm,
          show (-2 * α + 4 / 3) + (-1 / 3) + (-1) = -2 * α by ring]
    rw [he]
    exact mul_le_mul_of_nonneg_left (hPow (by linarith)) hA₀
  have hOut' : m ^ (-2 * α + 1 / 2) * m ^ (-2 * α + 1 / 2) *
      (∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤ (4 * A + D₁) * m⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hOut (by positivity)).trans ?_
    rw [← Real.rpow_neg_one m]
    let w := -2 * α + 1 / 2
    have hp (u : ℝ) : m ^ w * m ^ w * m ^ u = m ^ (w + w + u) := by
      rw [← Real.rpow_add hm, ← Real.rpow_add hm]
    rw [show m ^ w * m ^ w * (4 * (A * m ^ (-1 : ℝ)) + D₁ * m ^ (-1 - 6 * a - κ)) =
        4 * A * (m ^ w * m ^ w * m ^ (-1 : ℝ)) + D₁ * (m ^ w * m ^ w * m ^ (-1 - 6 * a - κ))
        by ring, hp (-1), hp (-1 - 6 * a - κ), show w + w + (-1) = -4 * α by dsimp [w]; ring,
        show w + w + (-1 - 6 * a - κ) = -4 * α - 6 * a - κ by dsimp [w]; ring, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hPow (by linarith)) (by positivity))
      (mul_le_mul_of_nonneg_left (hPow (by linarith)) hD₀)
  change C * (m⁻¹ + m ^ (-2 * α + 4 / 3) * m ^ (-1 / 3 : ℝ) * (∫ r in (0 : ℝ)..m, f r) +
    _ + _) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl hIn') hOut') hR)
    hC.le).trans_eq ?_
  dsimp only [m, A, D₁]
  rw [inv_div, div_eq_mul_inv]
  ring

/-- Internal (#98; TeX L14857–14868). At an active incoming state the
uncentered curl-square mean of the fixed first-half transfer is at the inverse-step scale. -/
theorem nearYM_midpointCurlMean_bound_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ Krough : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * (2 * a) + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) (hKrough : 0 < Krough)
    (hScale : 4 * deltaLossOf ϰ + 6 * a + kappaOf ϰ ≤ 1)
    (hRoughScale : 3 * deltaLossOf ϰ + 2 * kappaOf ϰ + 8 * a ≤ 1) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
        ∀ (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients),
        0 ≤ k.Cchange → 0 ≤ k.c₄ → 0 ≤ k.cᵣ →
        ∀ {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)},
          χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
          OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
          ∀ b : RestartState S ϰ a ε δ γ₀, plannedHalf D k b ≠ 0 →
          let T : ℝ := stateCap S ϰ a ε δ γ₀ b
          let d := D.base.plan b
          T ∈ Ioc (0 : ℝ) (1 / 128) →
          ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W → ∀ {v : Ω → C(Torus2, Conn)},
          (∀ᵐ x ∂P, ∃ U Z Uhalf, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z Uhalf (v x)) →
          let f := fun sample => ∫ x, ‖covariantCurl S (d.B T) (v sample) x‖ ^ 2
          Integrable f P ∧ (∫ sample, f sample ∂P) ≤
            2 * C * (5 + 5 * (16 * k.Cchange + 1) + 2 * (Krough * (1 + 2 / a)) ^ 2) * T⁻¹ := by
  let M := 5 * ‖S.bracket.toContinuousBilinearMap‖
  have hFive : M ≤ C₀ := (show M ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ by
    dsimp [M]
    linarith only [norm_nonneg S.bracket.toContinuousBilinearMap]).trans hC₀
  obtain ⟨e, he, C, hC, hTrace⟩ := nearYM_midpointCurlTrace_internal.{uLaw, _, _} S (γ₀ := γ₀)
    hC₀ hϰ hκ ha hGap hKrough hScale hRoughScale
  refine ⟨min e (1 / 2), lt_min he (by norm_num), C, hC, ?_⟩
  intro ε hε δ hδ D k hChange hc₄ hcᵣ χ ρ E hχ hρ hOrd b hActive T d hT Ω mΩ P hP 𝓕 W hW v hWin f
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hα₀ : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.le _
  have hC₀₀ : 0 ≤ C₀ := (show 0 ≤ M by dsimp [M]; positivity).trans hFive
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith
  have hm := half_pos hT.1
  obtain ⟨hCap, _, _, _, _⟩ := hOrd.2.2.2.1 b
  have hConvert : T.toNNReal = stateCap S ϰ a ε δ γ₀ b := by simp only [T, Real.toNNReal_coe]
  have hCap' : IsCapPreparation S C₀ ϰ T.toNNReal b.val.1 d (D.base.continuation b) := by
    rw [hConvert]
    exact hCap
  have hHalf := nearYM_incomingCapPreparation_mono_internal S hC₀₀ hWeight hα₀
    (Real.toNNReal_pos.mpr hm) (Real.toNNReal_le_toNNReal (half_le_self hT.1.le))
    hCap'
  obtain ⟨Bp, hBp, hEq, _, _⟩ := nearYM_activeMidpoint_of_ordinaryMap_internal S ha
    ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ hκ₀.le hα₀ hFive hKrough.le D k
    hChange hc₄ hcᵣ hOrd b hActive hT.1
  have hPrep : IsPrepared S ϰ T.toNNReal b.val.1 d := hCap'.1
  obtain ⟨hf, hfEq⟩ := nearYM_midpointCurlMean_eq_trace_internal S hW hκ₀ (hκ.trans (by norm_num))
    hT hPrep hHalf.1 hBp hEq hχ hρ hWin
  exact ⟨hf, hfEq.le.trans (hTrace ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ
    D k hChange hc₄ hcᵣ hOrd b hActive hT)⟩

private theorem nearYM_pointwise_of_eLpNorm_top {f : Torus2 → 𝔤} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal C) (x : Torus2) :
    ‖f x‖ ≤ C := by
  have hs : eLpNorm f ⊤ volume = ⨆ y, ‖f y‖ₑ := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup]
    symm
    exact iSup_eq_essSup fun y a ha => ((isOpen_lt continuous_const hf.enorm).measure_pos
      (μ := (volume : Measure Torus2)) ⟨y, ha⟩).ne'
  have hx := (le_iSup (fun y => ‖f y‖ₑ) x).trans (hs ▸ h)
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hx

private theorem nearYM_terminalPair_bound (S : YMHSetting n 𝔤 V) {T M CC i j e : ℝ}
    (hT : T ∈ Ioc (0 : ℝ) 1) (hM : 0 ≤ M) (hCC : 0 ≤ CC) (hi : e ≤ i) (hj : e ≤ j)
    {d : Prepared S} (hInit : IsYMFlowOn S (Ioc 0 T) d.B)
    (hFlow : IsYMFlowOn S (Icc 0 T) d.Bplus) (hGauge : IsSmoothGauge S (d.g T))
    (hRough : eLpNorm (fun y => curvature01 S d.B T y -
      S.matrixAdjointOperator (d.g T y) (curvature01 S d.Bplus T y)) ⊤ volume ≤
        ENNReal.ofReal (CC * T ^ j))
    (hIncrement : ∀ x, ‖curvature S (d.B T + d.C T) x 0 1 -
      curvature S (d.B T) x 0 1‖ ≤ M * T ^ i) (x : Torus2) :
    ‖curvature S (d.B T + d.C T) x 0 1 -
      S.matrixAdjointOperator (d.g T x) (curvature S (d.Bplus T) x 0 1)‖ ≤ (M + CC) * T ^ e := by
  have hContinuous : Continuous (fun y => curvature01 S d.B T y -
      S.matrixAdjointOperator (d.g T y) (curvature01 S d.Bplus T y)) := by
    have h1 := contDiff_torusLift_slice hInit.1 (show T ∈ Ioc 0 T from ⟨hT.1, le_rfl⟩)
    have h2 := contDiff_torusLift_slice hFlow.1 (show T ∈ Icc 0 T from ⟨hT.1.le, le_rfl⟩)
    apply Continuous.sub
    · exact continuous_of_continuous_comp_torusProj
        (contDiff_curvature S (m := 0) (h1.of_le (by simp)) 0 1).continuous
    · exact (S.continuous_matrixAdjointOperator_of_isSmoothGauge _ hGauge).clm_apply
        (continuous_of_continuous_comp_torusProj
          (contDiff_curvature S (m := 0) (h2.of_le (by simp)) 0 1).continuous)
  have hpoint := nearYM_pointwise_of_eLpNorm_top hContinuous
    (mul_nonneg hCC (Real.rpow_nonneg hT.1.le _)) hRough x
  rw [← sub_add_sub_cancel (curvature S (d.B T + d.C T) x 0 1)
    (curvature S (d.B T) x 0 1)]
  refine (norm_add_le _ _).trans ((add_le_add (hIncrement x) hpoint).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hi) hM)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hj) hCC)

private theorem nearYM_windowMean_of_preparation (S : YMHSetting n 𝔤 V)
    {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ a γ₀ T C₀ Krough M CC CR CJ b η C : ℝ} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → Conn} (hT : T ∈ Ioc (0 : ℝ) (1 / 128))
    (hκ₀ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hBracket : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hM : 0 ≤ M) (hCC : 0 ≤ CC) (hCR : 0 ≤ CR)
    (hα₀ : 0 ≤ deltaLossOf ϰ) (hα : 2 * deltaLossOf ϰ ≤ 1 / 8)
    (hαg : 2 * deltaLossOf ϰ ≤ (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ)
    (hExp : -1 + 2 * deltaLossOf ϰ ≤ -1 / 2 - kappaOf ϰ / 2 - 2 * a)
    (hCap : IsCapPreparation S C₀ ϰ T.toNNReal z d Bext)
    (hIter : HasIterationWitness S C₀ ϰ a Krough T z d)
    (hLoss : lossFactor S C₀ ϰ T d.Bplus ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hCorr : let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
      (∀ x, ‖d.C T x‖ ≤ M * T ^ (-1 / 2 + g)) ∧
      (∀ x, ‖curvature S (d.B T + d.C T) x 0 1 - curvature S (d.B T) x 0 1‖ ≤ M * T ^ (-1 + g)))
    (hRough : eLpNorm (fun y => curvature01 S d.B T y -
      S.matrixAdjointOperator (d.g T y) (curvature01 S d.Bplus T y)) ⊤ volume ≤
        ENNReal.ofReal (CC * T ^ (-1 / 2 - kappaOf ϰ / 2 - 2 * a)))
    (hSmooth : ∀ Q : Kernel Conn, IsCovHeatKernelCurv S S.bracket T d.Bplus Q →
      ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧ MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
        (∀ y, ∀ᵐ x ∂P, Tendsto (fun r => noisePathIntegral (noiseConn ∘ W x) (fun s z => Q s z T y)
          r (T / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Z (y, x)))) ∧
        let f x := ∫ y : Torus2, inner ℝ (curvature S (d.Bplus T) y 0 1)
          (S.bracket (Z (y, x) 0) (Z (y, x) 1))
        Integrable f P ∧ (∫ x, f x ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T)
    (hDifference : ∀ {qs : Kernel Conn}, IsCovHeatKernelCurv S S.bracket T d.Bplus qs →
      ∃ Y : Torus2 × Ω → Conn, StronglyMeasurable Y ∧
        (∀ y, ∀ᵐ x ∂P, Tendsto (fun r => noisePathIntegral (noiseConn ∘ W x)
          (rotatedKernelDifference S d.g d.q qs T y) r (T / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Y (y, x)))) ∧
        (∫⁻ p, ‖Y p‖ₑ ^ (2 : ℕ) ∂((volume : Measure Torus2).prod P)) ≤
          ENNReal.ofReal (CR * T ^ (1 / 4 : ℝ)))
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {v : Ω → C(Torus2, Conn)} (hv : Measurable[mΩ, borel C(Torus2, Conn)] v)
    (hWin : ∀ᵐ x ∂P, ∃ U Z U₁, ModWindowData S ϰ T (T / 2) χ ρ d (W x) U Z U₁ (v x))
    (hSq : let f x := ∫ y, ‖covariantCurl S (d.B T) (v x) y‖ ^ 2
      Integrable f P ∧ (∫ x, f x ∂P) ≤ CJ * T⁻¹)
    (hAbs : let N := nearYM_secondMomentConstant Conn
      let A := 2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((M + CC) * N + 2 * (Real.sqrt CR * Real.sqrt N)) +
        2 * CJ + 8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M ^ 2 * N
      (-(2 * b) * |Real.log T| ^ (1 + η) / T + A * T⁻¹ ≤
        -(2 * b / 2) * |Real.log T| ^ (1 + η) / T + C)) :
    let f x := transferAddedTerms S (d.B T + d.C T) (v x)
    Integrable f P ∧ (∫ x, f x ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T + C := by
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
  have hT' : T ∈ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (by norm_num) hT
  have hd := hCap.1
  have hRoughLoss := hCap.2.2.2
  rw [Real.coe_toNNReal _ hT.1.le] at hRoughLoss
  have ⟨_, _, _, _, hFlow, _, _, _, hInit, _, hGauge, _⟩ := hd
  rw [Real.coe_toNNReal _ hT.1.le] at hInit hGauge
  have hFlow' : IsYMFlowOn S (Icc 0 T) d.Bplus := hFlow.1.mono Icc_subset_Ici_self
  obtain ⟨_, _, hWitness, _⟩ := hIter
  obtain ⟨hCarrier, hIncrement⟩ := hCorr
  have hPair := nearYM_terminalPair_bound S hT' hM hCC
    (e := -(1 - 2 * α)) (i := -1 + g) (j := -1 / 2 - κ / 2 - 2 * a)
    (by change 2 * α ≤ g at hαg; linarith only [hαg])
    (by change -1 + 2 * α ≤ -1 / 2 - κ / 2 - 2 * a at hExp; linarith only [hExp])
    hInit.1.2.1 hFlow' (hGauge T ⟨hT.1, le_rfl⟩) hRough hIncrement
  have hg : α ≤ g := by change 2 * α ≤ g at hαg; linarith only [hαg, hα₀]
  obtain ⟨hf, hMean⟩ := nearYM_fixedWindowMean_internal S hW hT hκ₀ hκ₁ hBracket hM
    (add_nonneg hM hCC) hCR hα hg (e := 1 - 2 * α)
    (by change 1 - 2 * α + 2 * α ≤ 1; linarith only) hd hWitness.2.2.2.1
    hRoughLoss hLoss hCarrier hPair
    (fun {_} hq => by
      obtain ⟨Z, hZ, hZ₂, hLim, _, hMean⟩ := hSmooth _ hq
      exact ⟨Z, hZ, hZ₂, hLim, hMean⟩) hDifference hχ hρ hv hWin hSq
  have hHalf : 2 * b / 2 = b := by ring
  exact ⟨hf, hMean.trans (by simpa only [hHalf] using hAbs)⟩

private theorem nearYM_signedWindowRun (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S (ℝ × ℝ × ℝ)
      (fun _ _ _ B _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
        0 < B.1 ∧ 0 < B.2.1 ∧ 0 ≤ B.2.2 ∧ ∀ m : ℕ,
          let A := R.active D k (m + 1) ∩ {x | R.T (m + 1) x < (R.L m x)⁻¹}
          SignedConditionalBound P (R.G m) (A.indicator (R.second D k W (m + 1)))
            (A.indicator (fun x => -B.1 * |Real.log (R.T (m + 1) x)| ^ (1 + B.2.1) /
              R.T (m + 1) x + B.2.2))) := by
  classical
  intro χ hχ
  filter_upwards [eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖),
    nearYM_activeSmoothDecay_internal S, nearYM_terminalCurvature_comparison_internal S,
    nearYM_lollipopComparison_internal S, nearYM_correctedCarrier_internal S]
    with C₀ hC₀ hDecay hCurv hDiff hCorr
  filter_upwards [Proofs.eventually_iterationParameterBounds_internal,
    Ioo_mem_nhdsGT (show (2 : ℝ) < 5 / 2 by norm_num)] with γ₀ hParam hγ₀
  filter_upwards [hParam] with γ₁ hParam
  filter_upwards [hParam, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 1000 by norm_num)]
    with a hParam ha
  filter_upwards [hParam, hDecay, hCorr, exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ϰ hParam hDecay hCorr hWindow hϰ
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  let g := (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
  have hκ₀ : 0 < κ := hParam.kappa_pos
  have hκa : κ ≤ a := hParam.kappa_le_a
  have hα₀ : 0 ≤ α := pow_nonneg hϰ.1.le _
  have hακ : α ≤ κ := by
    exact pow_le_pow_of_le_one hϰ.1.le hϰ.2.le (by decide)
  have hκ₈ : κ < 1 / 8 := by linarith only [hκa, ha.2]
  have hκ₁ : κ < 1 := hκ₈.trans (by norm_num)
  have hα : 2 * α ≤ 1 / 8 := by linarith only [hακ, hκa, ha.2]
  have hαg : 2 * α ≤ g := by
    dsimp only [g]
    rw [show 2 / rOf ϰ = 2 * (1 / rOf ϰ) by ring]
    linarith only [hParam.regular_smallness_gain, hParam.gammaOne_gt, hακ, hκa, ha.1]
  have hGap : 4 * (2 * a) + α / 4 < (1 - κ) / 2 := by
    linarith only [hακ, hκa, ha.2]
  have hScale : 4 * α + 6 * a + κ ≤ 1 := by linarith only [hακ, hκa, ha.2]
  have hRoughScale : 3 * α + 2 * κ + 8 * a ≤ 1 := by linarith only [hακ, hκa, ha.2]
  have hPower : 1 / 4 ≤ (1 - κ) / 2 - 2 * a - 3 * α := by
    linarith only [hακ, hκa, ha.2]
  have hExp : -1 + 2 * α ≤ -1 / 2 - κ / 2 - 2 * a := by
    linarith only [hακ, hκa, ha.2]
  have hBracket : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ :=
    (show 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤
      108 * ‖S.bracket.toContinuousBilinearMap‖ by
      linarith only [norm_nonneg S.bracket.toContinuousBilinearMap]).trans hC₀
  obtain ⟨εW, hεW, hWindow⟩ := hWindow
  obtain ⟨εD, hεD, hDecay⟩ := hDecay
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ hc₄ cᵣ hcᵣ Krough hKrough => ?_⟩
  obtain ⟨εJ, hεJ, CJ, hCJ, hCurl⟩ := nearYM_midpointCurlMean_bound_internal.{uLaw, _, _}
    S (γ₀ := γ₀) hC₀ hϰ.1 hκ₈ ha.1 hGap hKrough hScale hRoughScale
  obtain ⟨εC, hεC, CC, hCC, hCurv⟩ := hCurv hκ₀ hParam.kappa_lt_half ha.1.le
    hParam.rough_cutoff_gain hKrough.le
  obtain ⟨εR, hεR, CR, hCR, hDiff⟩ := hDiff hκ₀ hParam.kappa_lt_half ha.1.le hPower
    hParam.rough_cutoff_gain hKrough.le
  obtain ⟨εA, hεA, M, hM, hCorr⟩ := hCorr hParam hKrough
  let e := min (10 ^ (-10 : ℤ) : ℝ) (min εW (min εD (min εJ (min εC (min εR εA)))))
  have he : 0 < e := lt_min (by norm_num) (lt_min hεW.1 (lt_min hεD (lt_min hεJ
    (lt_min hεC (lt_min hεR hεA.1)))))
  refine ⟨1, zero_lt_one, fun Kmid _ => ⟨e, ⟨he, min_le_left _ _⟩, fun ε hε => ?_⟩⟩
  have hAll : ε ≤ εW ∧ ε ≤ εD ∧ ε ≤ εJ ∧ ε ≤ εC ∧ ε ≤ εR ∧ ε ≤ εA := by
    have h := hε.2.trans (min_le_right _ _)
    simpa only [le_min_iff] using h
  obtain ⟨heW, heD, heJ, heC, heR, heA⟩ := hAll
  refine ⟨1, zero_lt_one, fun Cchange hChange => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  have hChange₀ : 0 ≤ Cchange := zero_le_one.trans hChange
  obtain ⟨b, η, δD, hb, hη, hδD, hDecay⟩ :=
    hDecay (a := a) ⟨hε.1, heD⟩ hγ₀.1 hγ₀.2 k
      (show 0 ≤ γ₁ by linarith only [hParam.gammaOne_gt]) hc₄.1.le hcᵣ.1 hChange₀
  let CJ' := 2 * CJ * (5 + 5 * (16 * Cchange + 1) + 2 * (Krough * (1 + 2 / a)) ^ 2)
  let N := nearYM_secondMomentConstant Conn
  let A := 2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((M + CC) * N + 2 * (Real.sqrt CR * Real.sqrt N)) +
    2 * CJ' + 8 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M ^ 2 * N
  have hA : 0 ≤ A := by
    have hHeat := zero_le_one.trans exists_torusHeatKernel_le_div_of_le_one.choose_spec.1
    dsimp only [A, CJ', N, nearYM_secondMomentConstant]
    positivity
  obtain ⟨C, hC, hAbs⟩ := nearYM_logarithmic_absorption_internal
    (b := 2 * b) (by positivity) (show 0 < 1 + η by positivity) hA
  refine ⟨δD, hδD, (b, η, C), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  refine ⟨hb, hη, hC, ?_⟩
  have hPrepared (q : RestartState S ϰ a ε δ γ₀) := (hOrd.2.2.2.1 q).1
  have hTcap (q : RestartState S ϰ a ε δ γ₀) {s : ℝ} (hs : ε ≤ s) :
      (stateCap S ϰ a ε δ γ₀ q : ℝ) ∈ Ioc 0 s :=
    ordinaryRestart_preparedCap_range_internal ⟨hε.1, hs⟩ q (hPrepared q).1
  have hT₁₂₈ (q : RestartState S ϰ a ε δ γ₀) :
      (stateCap S ϰ a ε δ γ₀ q : ℝ) ∈ Ioc 0 (1 / 128) :=
    hTcap q (heA.trans hεA.2)
  have hT₁ (q : RestartState S ϰ a ε δ γ₀) :
      (stateCap S ϰ a ε δ γ₀ q : ℝ) ∈ Ioc 0 1 :=
    Ioc_subset_Ioc_right (by norm_num) (hT₁₂₈ q)
  obtain ⟨v, hv, hLaw⟩ := hWindow ρ hρ ⟨hε.1, heW⟩ hOrd
  obtain ⟨hSections, hDiag⟩ := hLaw hW
  apply nearYM_unmaskedMean_of_fixedWindow_internal hW hRun.1 hOrd hε.1
    ?_ hv hSections (hDiag hRun.1)
  intro q T d hActive hStrict v' hv' hWin f
  have hT : T ∈ Ioc (0 : ℝ) (1 / 128) := hT₁₂₈ q
  have hT' : T ∈ Ioc (0 : ℝ) 1 := hT₁ q
  obtain ⟨hCap, hSlab, hIter, _, _⟩ := hOrd.2.2.2.1 q
  have hConv : T.toNNReal = stateCap S ϰ a ε δ γ₀ q := Real.toNNReal_coe
  obtain ⟨_, _, _, _, hFlow, _, _, _, _, _, _, _, _, _, _, hKernel, _, _⟩ := hCap.1
  have hFlow' : IsYMFlowOn S (Icc 0 T) d.Bplus := hFlow.1.mono Icc_subset_Ici_self
  obtain ⟨hLoss, hSmooth⟩ := hDecay δ hδ D q hFlow hActive hStrict
  have hSq := hCurl ε ⟨hε.1, heJ⟩ δ hδ.1 D k hChange₀ hc₄.1.le hcᵣ.1.le
    hχ hρ hOrd q hActive hT hW hWin
  exact nearYM_windowMean_of_preparation S (ϰ := ϰ) (a := a) (γ₀ := γ₀) (d := d)
    (CJ := CJ') (b := b) (η := η) (C := C) hW hT hκ₀ hκ₁ hBracket hM.le hCC.le hCR.le
    hα₀ hα hαg hExp (hConv.symm ▸ hCap) hIter hLoss
    (hCorr (hTcap q heA) (hConv.symm ▸ hCap.1) hSlab hIter)
    (hCurv hT' (hTcap q heC).2 hFlow' hSlab hIter)
    (fun Q hq => hSmooth Q hq P 𝓕 (fun x t => noiseConn (W x t)) hW.noiseConn)
    (fun {_} hq => hDiff hT' (hTcap q heR).2 hFlow' hSlab hIter hKernel hq hLoss
      P 𝓕 (fun x t => noiseConn (W x t)) hW.noiseConn)
    hχ hρ hv' hWin hSq (hAbs T hT')

private theorem nearYM_completionRegime (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S (ℝ × ℝ)
      (fun _ χ ρ B _ _ {ϰ _ _ _ _ _} [_] _ D _ R P W =>
        0 < B.2 ∧
        (∀ T ∈ Ioc (0 : ℝ) 1,
          T ^ (-4 : ℝ) * (B.1⁻¹ * Real.exp (-B.1 * T ^ (-lambda1Of ϰ))) ≤ B.2) ∧
        (∀ m x, R.T (m + 1) x ∈ Ioc (0 : ℝ) 1) ∧
        ∀ m, LifetimeAtConclusion χ ρ B.1 P W (R.t m) (R.stop m) (R.state m)
          (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m)) := by
  intro χ hχ
  filter_upwards [universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ] with C₀ hTail
  refine Filter.Eventually.of_forall fun γ₀ => Filter.Eventually.of_forall fun γ₁ =>
    Filter.Eventually.of_forall fun a => ?_
  filter_upwards [hTail, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ϰ hTail hϰ
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  obtain ⟨K, hK, hKpow⟩ := nearYM_shortening_power_internal hc
    (show 0 < lambda1Of ϰ from pow_pos hϰ.1 _) (p := 4) (by norm_num)
  let e := min (10 ^ (-10 : ℤ) : ℝ) T₀
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨lt_min (by norm_num) hT₀.1, min_le_left _ _⟩
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ hc₄ cᵣ hcᵣ Krough hKrough =>
    ⟨1, zero_lt_one, fun Kmid hKmid =>
    ⟨e, he, fun ε hε => ⟨1, zero_lt_one, fun Cchange hChange =>
    ⟨1, zero_lt_one, (c, K), ?_⟩⟩⟩⟩⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  have hPrepared (q : RestartState S ϰ a ε δ γ₀) := (hOrd.2.2.2.1 q).1
  have hTcap (q : RestartState S ϰ a ε δ γ₀) : (stateCap S ϰ a ε δ γ₀ q : ℝ) ∈ Ioc 0 T₀ :=
    ordinaryRestart_preparedCap_range_internal ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
      q (hPrepared q).1
  refine ⟨hK, hKpow, fun m x =>
    Ioc_subset_Ioc_right (hT₀.2.trans (by norm_num)) (hTcap (R.state m x)), fun m => ?_⟩
  have hMeas := (hRun.1.2.2.2.1 m).1
  have hPreparing : @MeasurablePreparation _ _ _ _ _ _ _ _ _ Ω (R.stop m).measurableSpace
      S (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hOrd.1
    exact ⟨fun φ => ⟨(h₁ φ).1.comp hMeas, (h₁ φ).2.comp hMeas⟩,
      fun F h => (h₂ F h).comp (hMeas.prodMap measurable_id),
      h₃.comp (hMeas.prodMap measurable_id), h₄.comp (hMeas.prodMap measurable_id),
      h₅.comp (hMeas.prodMap measurable_id),
      fun K h => (h₆ K h).comp (hMeas.prodMap measurable_id),
      h₇.comp (hMeas.prodMap measurable_id)⟩
  exact hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t m) (R.stop m)
    (clock_ne_top hRun.1 m) (R.state m) hMeas (fun x => hTcap (R.state m x))
    (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m)
    (fun x => hPrepared (R.state m x)) hPreparing

/-- Internal (#98; TeX L14746–14884). The active completed strict-subcap second group
has a negative logarithmic mean at the incoming history. -/
theorem nearYMExpectationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    nearYMExpectationGoal.{uLaw, _, _} S := by
  have hE := unrestrictedForecastGoal_internal_thm.{uLaw, _, _} S
  have hG := firstMeanGoal_internal_thm.{uLaw, _, _} S
  unfold unrestrictedForecastGoal at hE
  unfold firstMeanGoal at hG
  have hRows := rareErrors_forModifiedRuns_prod (nearYM_completionRegime.{uLaw, _, _} S)
    (rareErrors_forModifiedRuns_prod (nearYM_signedWindowRun.{uLaw, _, _} S)
      (rareErrors_forModifiedRuns_prod hE hG))
  unfold nearYMExpectationGoal ForModifiedRuns
  intro χ hχ
  filter_upwards [hRows χ hχ] with C₀ hRows
  filter_upwards [hRows] with γ₀ hRows
  filter_upwards [hRows] with γ₁ hRows
  filter_upwards [hRows] with a hRows
  filter_upwards [hRows] with ϰ hRows
  obtain ⟨c₄max, cᵣmax, hc₄, hcᵣ, hRows⟩ := hRows
  refine ⟨c₄max, cᵣmax, hc₄, hcᵣ, fun c₄ hc₄ cᵣ hcᵣ Krough hKrough => ?_⟩
  obtain ⟨Kmin, hKmin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨Kmin, hKmin, fun Kmid hKmid => ?_⟩
  obtain ⟨ε₀, hε₀, hRows⟩ := hRows Kmid hKmid
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hε
  refine ⟨Cmin, hCmin, fun Cchange hChange => ?_⟩
  obtain ⟨δ₀, hδ₀, ⟨⟨c, K⟩, ⟨b, η, C⟩, Cp, _⟩, hRows⟩ := hRows Cchange hChange
  refine ⟨δ₀, hδ₀, (b, η, fun δ => C + (K + Cp δ 1)), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  obtain ⟨⟨hK, hKpow, hT, hLife⟩, ⟨hb, hη, hC, hMean⟩, hForecast, _⟩ :=
    hRows ρ hρ δ hδ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  exact nearYMExpectationAt_of_unmasked_internal hRun.1 hForecast hK hKpow hb hη hC hT hLife hMean

end YangMillsGlobal.Modified

end
