/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedNearYMExpectation
public import YangMillsGlobal.Global.OrdinaryRoughJumpFive

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryRoughJumpSeven
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedUhL2Forcing
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.SmoothUniqueness

/-! # The uncentered curl-square bound without an outgoing cap -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
/-- Internal (#98; curl-square). The preparatory loss bounds the real response growth
on every subinterval of the incoming slab. -/
private theorem nearYM_exp_growth_internal (S : YMHSetting n 𝔤 V) {T C₀ ϰ : ℝ}
    {B : ℝ → Torus2 → Conn} (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    let N := ‖S.bracket.toContinuousBilinearMap‖
    let F r := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
    IntervalIntegrable F volume 0 T ∧ ∀ {s r : ℝ}, 0 ≤ s → s ≤ r → r ≤ T →
      Real.exp (2 * N * ∫ u in s..r, F u) ≤ T ^ (-deltaLossOf ϰ) := by
  intro N F
  obtain ⟨hInt, hg⟩ := roughJump_response_growth_internal S le_rfl hT hB hC₀ hLoss
  have h₀ (r : ℝ) : 0 ≤ F r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hFull : Real.exp (2 * N * ∫ u in (0 : ℝ)..T, F u) ≤ T ^ (-deltaLossOf ϰ) := by
    let G := Real.exp (2 * N * ∫ u in (0 : ℝ)..T, F u)
    have hG : 1 ≤ G := Real.one_le_exp (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT.le fun r _ => h₀ r))
    have hSq : G ^ 2 ≤ T ^ (-deltaLossOf ϰ) := by
      apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp
      rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
      exact (le_mul_of_one_le_right' le_self_add).trans hg
    exact (by nlinarith : G ≤ G ^ 2).trans hSq
  refine ⟨hInt, fun hs hsr hr => ?_⟩
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hs hsr hr (Eventually.of_forall h₀) hInt)
    (by positivity))).trans hFull


/-- Internal (#98; curl-square). The outgoing Duhamel response retains the incoming length
and uses the outgoing integrated curvature supremum. -/
private theorem nearYM_outgoing_response_bound_internal (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ ϰ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {qm qp Q : Kernel Conn}
      {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp →
      (∀ t ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y))) →
      (∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
        Q r y t x = ∫ w, (Kp t x w).comp (qm (r - s) y (T - s) w)) →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      (∀ r ∈ Ioc T (T + b), Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ u in T..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ b ^ (-deltaLossOf ϰ)) →
      ContinuousOn h (Icc s T ×ˢ univ) → ∀ r ∈ Ioc T (T + b),
      (∫ x, ‖∫ v in s..T, ∫ y, Q v y r x (h (v, y))‖ ^ p) ≤
        (C * (T ^ (-deltaLossOf ϰ) * b ^ (-deltaLossOf ϰ)) * T ^ (1 / p)) ^ p *
          (∫ v in s..T, ∫ y, ‖h (v, y)‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hL⟩ := exists_integral_norm_rpow_duhamel_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨C, hC, ?_⟩
  intro S s T b C₀ ϰ Bm Bp qm qp Q Kp h hs hsT _hb ht hBm hBp hqm hqp hKp hQ hC₀ hm hp' hhc r hr
  have hT := hs.trans_lt hsT
  have hBm' := hBm.mono (show Ioc s T ⊆ Ioc 0 T from fun _ hz => ⟨hs.trans_lt hz.1, hz.2⟩)
  obtain ⟨hI, hM⟩ := nearYM_exp_growth_internal S hT hBm hC₀ hm
  have hInt := hI.mono_set (by
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hs)
  have hEst := hL S (Q := Q) (h := fun v y => h (v, y)) hBm' hBp hInt hqm hqp hKp hQ
    hsT hr.1 (hr.2.trans ht) hhc
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let X := ∫ v in s..T, ⨆ y : Torus2, ‖curvature S (Bm v) y 0 1‖
  let Y := ∫ v in T..r, ⨆ y : Torus2, ‖curvature S (Bp v) y 0 1‖
  have hM' : Real.exp (2 * N * X) ≤ T ^ (-deltaLossOf ϰ) := hM hs hsT.le le_rfl
  have hP' : Real.exp (2 * N * Y) ≤ b ^ (-deltaLossOf ϰ) := hp' r hr
  have hExp : Real.exp (2 * N * (X + Y)) ≤ T ^ (-deltaLossOf ϰ) * b ^ (-deltaLossOf ϰ) := by
    rw [mul_add, Real.exp_add]
    exact mul_le_mul hM' hP' (Real.exp_pos _).le (Real.rpow_nonneg hT.le _)
  have hE : 0 ≤ ∫ v in s..T, ∫ y, ‖h (v, y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE _))
  apply Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hExp hC.le)
    (Real.rpow_le_rpow (sub_nonneg.mpr hsT.le) (sub_le_self T hs) (by positivity))
    (Real.rpow_nonneg (sub_nonneg.mpr hsT.le) _) (by positivity)

/-- Internal (#98; curl-square). Scalar propagation of a bracket is dominated by the
flat heat weight times the product of the two input norms. -/
private theorem nearYM_scalar_bracket_bound_internal (S : YMHSetting n 𝔤 V)
    {P : 𝔤 →L[ℝ] 𝔤} {k d u : ℝ} (hk : 0 ≤ k) (hP : ‖P‖ ≤ k)
    {F U : 𝔤} (hF : ‖F‖ ≤ d) (hU : ‖U‖ ≤ u) :
    ‖P ((2 : ℝ) • S.bracket F U)‖ ≤ (2 * ‖S.bracket.toContinuousBilinearMap‖) * (k * d * u) := by
  have hd := (norm_nonneg _).trans hF
  have hbr := norm_nonneg S.bracket.toContinuousBilinearMap
  have hnorm := S.bracket.toContinuousBilinearMap.le_opNorm₂ F U
  change ‖S.bracket F U‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖F‖ * ‖U‖ at hnorm
  calc
    _ ≤ ‖P‖ * ‖(2 : ℝ) • S.bracket F U‖ := P.le_opNorm _
    _ ≤ k * (2 * (‖S.bracket.toContinuousBilinearMap‖ * d * u)) := by
      have h₂ : ‖(2 : ℝ) • S.bracket F U‖ ≤
          2 * (‖S.bracket.toContinuousBilinearMap‖ * d * u) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hF hbr) hU (norm_nonneg _) (by positivity)))
          (by norm_num)
      exact mul_le_mul hP h₂ (norm_nonneg _) hk
    _ = _ := by ring


/-- Internal (#98; curl-square). The outgoing scalar bracket term has the second
dissipation coefficient for the glued response. -/
private theorem nearYM_outgoing_dissipation_row_internal :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b C₀ ϰ : ℝ}
      {Bm Bp : ℝ → Torus2 → Conn} {qm qp Q : Kernel Conn} {pp : Kernel 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → 0 < b → T + b ≤ s + 2 →
      IsYMFlowOn S (Ioc 0 T) Bm → IsYMFlowOn S (Icc T (s + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm →
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp →
      IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
      (∀ t ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y))) →
      (∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
        Q r y t x = ∫ w, (Kp t x w).comp (qm (r - s) y (T - s) w)) →
      5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      (∀ r ∈ Ioc T (T + b), Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ u in T..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ b ^ (-deltaLossOf ϰ)) →
      ContinuousOn h (Icc s T ×ˢ univ) →
      ∀ (x : Torus2) (i : Fin 2) {u : ℝ × Torus2 → Conn},
      ContinuousOn u (Icc T (T + b) ×ˢ univ) →
      (∀ r ∈ Ioo T (T + b), ∀ y, u (r, y) = ∫ v in s..T, ∫ z, Q v z r y (h (v, z))) →
      let F (z : ℝ × Torus2) := covD S.bracket (Bp z.1) i
        (fun y => curvature S (Bp z.1) y 0 1) z.2
      let D (z : ℝ × Torus2) := ‖F z‖
      let J r y := pp (r - T) y b x ((2 : ℝ) • S.bracket (F (r, y)) (u (r, y) i))
      IntervalIntegrable (fun r => ∫ y, J r y) volume T (T + b) ∧
      ‖∫ r in T..(T + b), ∫ y, J r y‖ ^ 2 ≤
        C * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
          (T ^ (-2 * deltaLossOf ϰ + 1 / 2) * b ^ (-2 * deltaLossOf ϰ + 1 / 2)) *
          roughJump_heatEnergy_internal T (T + b) (T + b) x D *
          (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) := by
  obtain ⟨C, hC, hLate⟩ := roughJump_late_dissipation_of_majorant_internal (𝔤 := 𝔤)
  obtain ⟨G, hG, hLp⟩ := nearYM_outgoing_response_bound_internal
    (n := n) (𝔤 := 𝔤) (V := V) 4 (by norm_num)
  refine ⟨4 * C * G ^ 2, by positivity, ?_⟩
  intro S s T b C₀ ϰ Bm Bp qm qp Q pp Kp h hs hsT hb ht hBm hBp hqm hqp hpp hKp hQ hC₀
    hLoss hLoss' hh x i u hu hEq F D J
  have hTb : T < T + b := by linarith
  have hB := hBp.mono (Icc_subset_Icc_right ht)
  have hF : ContinuousOn F (Icc T (T + b) ×ˢ univ) := by
    apply roughJump_continuousOn_slab_internal
    have hCurv := Proofs.contDiffOn_curvature_torusLift S hTb (m := (⊤ : ℕ∞))
      (by simpa using hB.1) 0 1
    exact (Proofs.contDiffOn_covD_torusLift S.bracket hTb (m := (⊤ : ℕ∞)) hB.1
      (u := fun r y => curvature S (Bp r) y 0 1) (by simpa using hCurv) i).continuousOn
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hP : ContinuousOn (fun z : ℝ × Torus2 => pp (z.1 - T) z.2 b (torusProj ξ))
      (Ioo T (T + b) ×ˢ univ) := by
    apply roughJump_continuousOn_slab_internal
    exact hpp.1.continuousOn.comp
      (((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousOn)
      (fun z hz => show 0 < z.1 - T ∧ z.1 - T < b ∧ b ≤ s + 2 - T from
        ⟨sub_pos.mpr hz.1.1, by linarith [hz.1.2], by linarith⟩)
  have hJ : ContinuousOn (fun z : ℝ × Torus2 => J z.1 z.2) (Ioo T (T + b) ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    exact hP.clm_apply ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hF.mono (prod_mono_left Ioo_subset_Icc_self))).clm_apply (P.continuous.comp_continuousOn
      (hu.mono (prod_mono_left Ioo_subset_Icc_self))) |>.const_smul (2 : ℝ))
  have hMaj (z : ℝ × Torus2) (hz : z ∈ Ioo T (T + b) ×ˢ (univ : Set Torus2)) :
      ‖J z.1 z.2‖ ≤ (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        (torusHeatKernel (T + b - z.1) (torusProj ξ - z.2) * D z * ‖u z‖) := by
    have hhK := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
      S.inner_bracket_left hpp (by linarith [hz.1.1] : 0 < z.1 - T)
      (by linarith [hz.1.2] : z.1 - T < b) (by linarith)
      (fun r hr => (contDiff_torusLift_slice hB.1 (show T + r ∈ Icc T (T + b) from
        ⟨by linarith [hz.1.1, hr.1], by linarith [hr.2]⟩)).of_le (by simp)) z.2 (torusProj ξ)
    rw [show b - (z.1 - T) = T + b - z.1 by ring] at hhK
    exact nearYM_scalar_bracket_bound_internal S
      (torusHeatKernel_pos (sub_pos.mpr hz.1.2) _).le hhK le_rfl (PiLp.norm_apply_le _ i)
  have hE : 0 ≤ ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hi, hEst⟩ := hLate hs hsT hb ht hE (torusProj ξ) hF.norm hu.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖) hG.le hJ hMaj
    (fun r hr => by
      simp_rw [hEq r hr]
      simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using
        hLp S hs hsT hb ht hBm hBp hqm hqp hKp hQ hC₀ hLoss hLoss' hh r
          (Ioo_subset_Ioc_self hr))
  exact ⟨hi, hEst.trans_eq (by ring)⟩

private theorem nearYM_continuousOn_heat_dissipation_internal {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2)) :
    ContinuousOn (fun z : Torus2 × (ℝ × Torus2) =>
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * d z.2.1 z.2.2)
      (univ ×ˢ (Ioo a b ×ˢ univ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : Continuous (fun q : Ioi (0 : ℝ) × Torus2 => torusHeatKernel q.1 q.2) :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hval := continuous_subtype_val
    (p := (· ∈ univ ×ˢ (Ioo a b ×ˢ univ) : Torus2 × (ℝ × Torus2) → Prop))
  have htime := continuous_fst.comp (continuous_snd.comp hval)
  have hy := continuous_snd.comp (continuous_snd.comp hval)
  exact (hp.comp (((continuous_const.sub htime).subtype_mk
    (fun z => sub_pos.mpr (z.property.2.1.2.trans_le hbt))).prodMk
      ((continuous_fst.comp hval).sub hy))).mul
    (hd.comp ((htime.subtype_mk
      (fun z => Ioo_subset_Icc_self z.property.2.1)).prodMk hy))

private theorem nearYM_integrable_heat_dissipation_prod_internal {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    let μ := (volume : Measure Torus2)
    let ν := (volume : Measure ℝ).restrict (Ioo a b)
    let D (z : ℝ × Torus2) := d z.1 z.2
    let F (z : Torus2 × (ℝ × Torus2)) :=
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
    Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D := by
  intro μ ν D F
  have hd' : ContinuousOn D (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hd.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.property.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hD : Integrable D (ν.prod μ) := by
    have heq : ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) :=
      Measure.restrict_prod_eq_prod_univ (Ioo a b)
    rw [heq]
    exact (hd'.integrableOn_compact (μ := (volume : Measure ℝ).prod μ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hmeas : AEStronglyMeasurable F (μ.prod (ν.prod μ)) := by
    rw [show ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ (Ioo a b)]
    have heq := Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ).prod μ)
      (univ : Set Torus2) (Ioo a b ×ˢ (univ : Set Torus2))
    rw [Measure.restrict_univ] at heq
    rw [heq]
    exact (nearYM_continuousOn_heat_dissipation_internal hbt hd).aestronglyMeasurable
      (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hs : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Ioo a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      (hν.mono fun _ hz => Filter.Eventually.of_forall fun _ => hz)
  have hslice {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) :
      Integrable (fun x => F (x, z)) μ := by
    have hK : Continuous (fun x : Torus2 => torusHeatKernel (t - z.1) (x - z.2)) :=
      (continuous_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt))).comp
        (continuous_id.sub (continuous_const (y := z.2)))
    have hc : Continuous (fun x => F (x, z)) :=
      hK.mul (continuous_const (y := D z))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) : ∫ x, F (x, z) ∂μ = D z := by
    simp only [F, integral_mul_const]
    rw [integral_sub_right_eq_self (torusHeatKernel (t - z.1)) z.2,
      integral_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt)), one_mul]
  have hnorm : (fun z => ∫ x, ‖F (x, z)‖ ∂μ) =ᵐ[ν.prod μ] D := by
    filter_upwards [hs] with z hz
    rw [integral_congr_ae (Filter.Eventually.of_forall (fun x =>
      Real.norm_of_nonneg (mul_nonneg
        (torusHeatKernel_pos (sub_pos.mpr (hz.2.trans_le hbt)) (x - z.2)).le
        (hd₀ z.1 z.2)))), hmass hz]
  have hF : Integrable F (μ.prod (ν.prod μ)) :=
    (integrable_prod_iff' hmeas).2 ⟨hs.mono fun _ => hslice, hD.congr hnorm.symm⟩
  exact ⟨hF, hD, hs.mono fun _ => hmass⟩
private theorem nearYM_integrable_and_integral_heat_dissipation_internal {a b t : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    Integrable (fun x => ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) ∧
      (∫ x, ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) =
        ∫ s in a..b, ∫ y, d s y := by
  let μ := (volume : Measure Torus2)
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  let D (z : ℝ × Torus2) := d z.1 z.2
  let F (z : Torus2 × (ℝ × Torus2)) :=
    torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
  have hprod : Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D :=
    nearYM_integrable_heat_dissipation_prod_internal hbt hd hd₀
  obtain ⟨hF, hD, hmass⟩ := hprod
  have hinterval (g : ℝ → ℝ) : (∫ s in a..b, g s) = ∫ s, g s ∂ν :=
    (intervalIntegral.integral_of_le hab).trans integral_Ioc_eq_integral_Ioo
  simp only [hinterval]
  have hrow : (fun x => ∫ z, F (x, z) ∂(ν.prod μ)) =ᵐ[μ]
      (fun x => ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν) := by
    filter_upwards [hF.prod_right_ae] with x hx
    exact integral_prod _ hx
  refine ⟨hF.integral_prod_left.congr hrow, ?_⟩
  calc
    (∫ x, ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν ∂μ) =
        ∫ x, ∫ z, F (x, z) ∂(ν.prod μ) ∂μ := integral_congr_ae hrow.symm
    _ = ∫ z, ∫ x, F (x, z) ∂μ ∂(ν.prod μ) :=
      integral_integral_swap (f := fun x z => F (x, z)) hF
    _ = ∫ z, D z ∂(ν.prod μ) := integral_congr_ae hmass
    _ = ∫ s, ∫ y, d s y ∂μ ∂ν := integral_prod _ hD

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem nearYM_sum_eight_sq_internal (f : Fin 8 → 𝔤) :
    ‖∑ i, f i‖ ^ 2 ≤ 8 * ∑ i, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖))

private theorem nearYM_norm_curvatureDerivative_le_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (i : Fin 2) (z : ℝ × Torus2) :
    ‖roughJump_curvatureDerivative_internal S B i z‖ ≤ ‖covDivCurvature S (B z.1) z.2‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_covDivCurvature_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem nearYM_dissipation_cont_internal (S : YMHSetting n 𝔤 V) {u v : ℝ}
    (huv : u < v) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc u v) B) :
    ContinuousOn (fun z : ℝ × Torus2 => ‖covDivCurvature S (B z.1) z.2‖)
      (Icc u v ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hval := continuous_subtype_val
    (p := (· ∈ Icc u v ×ˢ (univ : Set Torus2) : ℝ × Torus2 → Prop))
  have h := (hB.continuous_energy_densities S huv).2.comp
    (((continuous_fst.comp hval).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp hval))
  change Continuous (fun z : {z : ℝ × Torus2 // z ∈ Icc u v ×ˢ univ} =>
    ‖covDivCurvature S (B z.1.1) z.1.2‖)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- Internal (#98; curl-square). The adjoint transform of the smooth derivative is
continuous in the interior of the incoming slab. -/
private theorem nearYM_transported_derivative_cont_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B) {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (i : Fin 2) :
    ContinuousOn (fun z : ℝ × Torus2 => S.matrixAdjointOperator (g z.1 z.2)
      (roughJump_curvatureDerivative_internal S B i z)) (Ioo s T ×ˢ univ) := by
  have hBM := (roughJump_curvatureDerivative_cont_internal S (hs.trans_lt hsT) hB i).mono
    (prod_mono_left (show Ioo s T ⊆ Icc 0 T from fun _ h => ⟨hs.trans h.1.le, h.2.le⟩))
  apply ContinuousOn.clm_apply _ hBM
  have hM := (roughJump_continuousOn_slab_internal
    (f := fun z => gaugeMatrix S (g z.1) z.2) hg.continuousOn).mono
    (prod_mono_left (show Ioo s T ⊆ Ioc 0 T from fun _ h => ⟨hs.trans_lt h.1, h.2.le⟩))
  obtain ⟨C, _, hC⟩ := S.exists_lipschitz_matrixAdjointOperator
  rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
  apply continuous_iff_continuousAt.2
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => hC (g y.1.1 y.1.2) (g x.1.1 x.1.2)) ?_)
  let A (y : {z : ℝ × Torus2 // z ∈ Ioo s T ×ˢ univ}) :=
    gaugeMatrix S (g y.1.1) y.1.2
  have hcont : Continuous (fun y => C * ‖A y - A x‖) :=
    continuous_const.mul ((show Continuous A from hM).sub continuous_const).norm
  simpa [A, gaugeMatrix, YMHSetting.matrixOf] using hcont.tendsto x

private theorem nearYM_heatEnergy_intervalIntegrable_internal {u v t : ℝ}
    (huv : u ≤ v) (hvt : v ≤ t) (x : Torus2) {D : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc u v ×ˢ univ)) :
    IntervalIntegrable
      (fun r => ∫ y, torusHeatKernel (t - r) (x - y) * D (r, y) ^ 2) volume u v := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hD
  have hC₀ := (norm_nonneg (D (u, 0))).trans (hC _ ⟨⟨le_rfl, huv⟩, mem_univ _⟩)
  obtain ⟨hk, hi⟩ := roughJump_heat_majorant_internal (a := u) hvt x
  have hD' := hD.mono (prod_mono_left Ioo_subset_Icc_self)
  have hμ : (volume.restrict (Ioo u v)).prod (volume : Measure Torus2) =
      volume.restrict (Ioo u v ×ˢ (univ : Set Torus2)) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hF : Integrable (fun z : ℝ × Torus2 =>
      torusHeatKernel (t - z.1) (x - z.2) * D z ^ 2)
      ((volume.restrict (Ioo u v)).prod (volume : Measure Torus2)) := by
    apply (hi.mul_const (C ^ 2)).mono'
    · rw [hμ]
      exact (hk.mul (hD'.pow 2)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · rw [hμ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      have hp := (torusHeatKernel_pos (sub_pos.mpr (hz.1.2.trans_le hvt)) (x - z.2)).le
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hp
      rw [← sq_abs (D z)]
      exact pow_le_pow_left₀ (abs_nonneg (D z))
        (hC z (prod_mono_left Ioo_subset_Icc_self hz)) 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
  exact hF.integral_prod_left

private theorem nearYM_heatEnergy_mono_internal {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t)
    (x : Torus2) {D E : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc u v ×ˢ univ)) (hE : ContinuousOn E (Icc u v ×ˢ univ))
    (h : ∀ z, 0 ≤ D z ∧ D z ≤ E z) :
    roughJump_heatEnergy_internal u v t x D ≤ roughJump_heatEnergy_internal u v t x E := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo huv
    (nearYM_heatEnergy_intervalIntegrable_internal huv hvt x hD)
    (nearYM_heatEnergy_intervalIntegrable_internal huv hvt x hE)
  intro r hr
  have hc := (continuous_torusHeatKernel (sub_pos.mpr (hr.2.trans_le hvt))).comp
    (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
  have hCont (F : ℝ × Torus2 → ℝ) (hF : ContinuousOn F (Icc u v ×ˢ univ)) :
      Continuous (fun y => F (r, y)) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨Ioo_subset_Icc_self hr, mem_univ y⟩)
  apply integral_mono ((hc.mul ((hCont D hD).pow 2)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hc.mul ((hCont E hE).pow 2)).integrable_of_hasCompactSupport
    (.of_compactSpace _))
  intro y
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h (r, y)).1 (h (r, y)).2 2)
    (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_le hvt)) _).le

private theorem nearYM_scalar_source_trace_internal (S : YMHSetting n 𝔤 V) {b : ℝ}
    (hb : 0 < b) (hb₂ : b ≤ 2) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 b) B) {p : Kernel 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 B p) :
    ∃ K : Torus2 → Torus2 → 𝔤 →L[ℝ] 𝔤, ∀ x y,
      Tendsto (fun r => p r y b x) (𝓝[>] 0) (𝓝 (K y x)) := by
  obtain ⟨K, hK, hEq, _⟩ := exists_covHeatKernel_closed_source_joint S.bracket
    S.inner_bracket_left (half_pos hb) (half_lt_self hb) hb₂ hB.1 hp
  refine ⟨K 0, fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := torusProj_surjective x
  obtain ⟨y', rfl⟩ := torusProj_surjective y
  have hC : ContinuousOn (fun r => K r (torusProj y') (torusProj x')) (Icc 0 (b / 2)) :=
    hK.continuousOn.comp (continuous_id.prodMk
      (continuous_const (y := (y', x')))).continuousOn (fun _ hr => ⟨hr, trivial⟩)
  have hlim := hC 0 ⟨le_rfl, (half_pos hb).le⟩
  rw [ContinuousWithinAt] at hlim
  refine (hlim.mono_left ((nhdsWithin_mono _ Ioc_subset_Icc_self).trans_eq'
    (nhdsWithin_Ioc_eq_nhdsGT (half_pos hb)))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with r hr
  exact hEq r hr _ _

/-- Internal (#98; TeX L12570–12593). The incoming rough bracket bound
at a fixed loss coefficient. -/
@[expose] def nearYM_roughBracketAt_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ a γ₀ Krough : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
    ∀ (T b s : ℝ) (z : Split 𝔤 V) (L : ℕ) (d : Prepared S)
      (Bext Bp : ℝ → Torus2 → Conn),
    T ∈ Ioc 0 (1 / 128) → b ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
    T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
    IsLAdmissible S ϰ a ε δcap γ₀ L z →
    IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
    HasIterationWitness S C₀ ϰ a Krough T z d →
    IsYMFlowOn S (Icc T (s + 2)) Bp →
    ∀ (pm pp : Kernel 𝔤),
    IsCovHeatKernel S.bracket (T - s) (fun r => d.B (s + r)) pm →
    IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
    ∀ (x : Torus2) (Pp : Torus2 → 𝔤 →L[ℝ] 𝔤),
    (∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) →
    ∀ h : ℝ × Torus2 → Conn,
    ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
    ∀ c e : ℝ, s < c → e < T → (∀ z : ℝ × Torus2, z.1 ∉ Icc c e → h z = 0) →
    ∀ i : Fin 2,
    let u r y := ∫ v in s..r, ∫ w, d.q v w r y (h (v, w))
    let W (q : ℝ × Torus2) := (2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S d.B i q) (u q.1 q.2 i)
    let F (q : ℝ × Torus2) := S.matrixAdjointOperator (d.g q.1 q.2)
      (roughJump_curvatureDerivative_internal S d.Bplus i q)
    ‖roughJump_scalarThroughJump_internal s T pm Pp W -
      roughJump_incomingBracket_internal S s T pm Pp u i F‖ ^ 2 ≤
      C * (T ^ (-2 * α + 1 / 4) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) *
        ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a))) *
        (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2)

/-- Internal (#98; TeX L12570–12593, L14857–14868). The five-term glued
curl-square estimate at a fixed loss coefficient and given outgoing growth bound. -/
@[expose] def nearYM_gluedCurlSquareAt_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ a γ₀ Krough : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
    ∀ (T b s : ℝ) (z : Split 𝔤 V) (L : ℕ) (d : Prepared S)
      (A : Torus2 → Conn) (Bext Bp : ℝ → Torus2 → Conn),
    T ∈ Ioc 0 (1 / 128) → b ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
    T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
    IsLAdmissible S ϰ a ε δcap γ₀ L z →
    IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
    HasIterationWitness S C₀ ϰ a Krough T z d →
    IsSmoothYMFlowFrom S A Bp →
    (∀ r ∈ Ioc 0 b, Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ∫ u in (0 : ℝ)..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ b ^ (-α)) →
    ∀ (qp : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn),
    IsCovHeatKernelCurv S S.bracket (s + 2 - T) Bp qp →
    ∀ (Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn),
    (∀ b ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y))) →
    let Q r y x := ∫ w, (Kp (T + b) x w).comp (d.q r y T w)
    let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
      ∫ r in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2
    let jump := ⨆ y, ‖A y - d.B T y‖
    (∫ x, ∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
      ‖covariantCurl S (Bp b) (fun x' => Q ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
      C * (b⁻¹ + T ^ (-2 * α + 4 / 3) * b ^ (-1 / 3 : ℝ) * drop d.Bplus T +
        T ^ (-2 * α + 1 / 2) * b ^ (-2 * α + 1 / 2) * drop Bp b +
        T ^ (-2 * α + 1 - κ) * b ^ (-1 + κ) * jump ^ 2 +
        T ^ (-2 * α + 1 / 4) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) *
          ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a)))

/-- Internal (#98; TeX L12570–12593, L14857–14868). The C7 five-term deterministic
curl-square bound uses the integrated curvature supremum of the outgoing flow.
Only the incoming slab uses an admissible cap. -/
theorem nearYM_gluedCurlSquare_of_outgoingBounds (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ Krough : ℝ} (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hR : nearYM_roughBracketAt_internal S C₀ ϰ a γ₀ Krough) :
    nearYM_gluedCurlSquareAt_internal S C₀ ϰ a γ₀ Krough := by
  unfold nearYM_gluedCurlSquareAt_internal
  intro κ α
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hκ₀ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ < 1 := hκ.trans (by norm_num)
  obtain ⟨Cfor, hCfor, hFor⟩ := roughJump_forcing_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cjmp, hCjmp, hJmp⟩ :=
    roughJump_jump_row_internal (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ₁
  obtain ⟨Cin, hCin, hIn⟩ :=
    roughJump_incoming_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cout, hCout, hOut⟩ :=
    nearYM_outgoing_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨εR, hεR, CR, hCR, hR⟩ := hR
  let C := Cfor + Cjmp * N ^ 2 + 2 * Cin * N ^ 2 + 2 * Cout * N ^ 2 + 2 * CR
  have hC : 0 < C := by dsimp [C]; positivity
  let D := max 1 (Module.finrank ℝ 𝔤 : ℝ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let m := (volume : Measure Torus2).real univ
  let m' := max 1 m
  have hm' : 0 < m' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨εR, hεR, 8 * D * C * m', by positivity, ?_⟩
  intro ε hε δcap hδ T b s z L d A Bext Bp hT hb hs hcap
    hAd hPrep hW hBp hGrowth qp hqp Kp hKp Q₀ drop jump
  have hsT : s < T := hs.2.trans_lt (half_lt_self hT.1)
  have hTb : T < T + b := by linarith [hb.1]
  have ht : T + b ≤ s + 2 := by linarith [hT.2, hb.2, hs.1]
  have ht' : T + b ∈ Ioc T (s + 2) := ⟨hTb, ht⟩
  have H : s + 2 - T ≤ 2 := by linarith [hsT.le]
  have hbH : b ≤ s + 2 - T := by linarith
  let B := fun r => Bp (-T + r)
  have hBadd : (fun r => B (T + r)) = Bp := by
    funext r
    simp only [B, ← add_assoc, neg_add_cancel, zero_add]
  have hBend := congrFun hBadd b
  have hBstart : B T = A := by simpa only [B, neg_add_cancel] using hBp.2
  have hB₂ : IsYMFlowOn S (Icc T (T + 2)) B :=
    (hBp.1.comp_const_add (-T)).mono fun r hr =>
      show 0 ≤ -T + r by linarith [(show r ∈ Icc T (T + 2) from hr).1]
  have hB : IsYMFlowOn S (Icc T (s + 2)) B := hB₂.mono (Icc_subset_Icc_right (by linarith))
  have hqp' : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => B (T + r)) qp := by
    rw [hBadd]
    exact hqp
  have hPr := hPrep.1
  unfold IsPrepared at hPr
  rw [Real.coe_toNNReal _ hT.1.le] at hPr
  obtain ⟨_, _, _, _, hBs, _, _, _, hInit, _, _, _, _, _, _, hqm, _⟩ := hPr
  have hBm : IsYMFlowOn S (Ioc 0 T) d.B := hInit.1.2.1
  have hBm' : IsYMFlowOn S (Ioc s T) d.B :=
    hBm.mono fun _ hr => ⟨hs.1.trans_lt hr.1, hr.2⟩
  have hLoss : lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-α)) := by
    simpa only [Real.coe_toNNReal _ hT.1.le] using hPrep.2.2.2
  have hGrowth' (r : ℝ) (hr : r ∈ Ioc T (T + b)) :
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ u in T..r, ⨆ y : Torus2, ‖curvature S (B u) y 0 1‖) ≤ b ^ (-α) := by
    have h := hGrowth (r - T) ⟨sub_pos.mpr hr.1, by linarith [hr.2]⟩
    simpa only [B, ← sub_eq_neg_add, sub_self] using
      (show _ ≤ _ from
        (le_of_eq (congrArg (fun x : ℝ => Real.exp (2 *
          ‖S.bracket.toContinuousBilinearMap‖ * x))
          (intervalIntegral.integral_comp_sub_right
            (f := fun u => ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖)
            (a := T) (b := r) T))).trans (by simpa using h))
  obtain ⟨hInt, _⟩ := roughJump_response_growth_internal S hs.1 hsT hBm hC₀ hLoss
  let qm' : Kernel Conn := fun r y t x => d.q (s + r) y (s + t) x
  have hqm' : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) qm' :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs.1 hqm
  have hBshift : IsYMFlowOn S (Ioc 0 (T - s)) (fun r => d.B (s + r)) :=
    (hBm'.comp_const_add s).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨pm, hpm⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S hBshift).1
  obtain ⟨pp, hpp₂⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S
    (hBp.1.mono (show Ioc (0 : ℝ) 2 ⊆ Ici 0 from fun _ hr => hr.1.le))).1
  have hpp₂' : IsCovHeatKernel S.bracket 2 (fun r => B (T + r)) pp := by
    rw [hBadd]
    exact hpp₂
  have hpp : IsCovHeatKernel S.bracket (s + 2 - T) (fun r => B (T + r)) pp :=
    IsFundamentalSolOn.mono_horizon H hpp₂'
  have hBb : IsYMFlowOn S (Icc 0 b) Bp := hBp.1.mono Icc_subset_Ici_self
  obtain ⟨Pp, hPp⟩ := nearYM_scalar_source_trace_internal S hb.1 (hbH.trans H) hBb hpp₂
  let Q : Kernel Conn := fun r y t x => ∫ w, (Kp t x w).comp (d.q r y T w)
  have hQ (r : ℝ) (_hr : r ∈ Ioo s T) (y : Torus2)
      (t : ℝ) (_ht : t ∈ Ioc T (s + 2)) (x : Torus2) :
      Q r y t x = ∫ w, (Kp t x w).comp (qm' (r - s) y (T - s) w) := by
    simp only [Q, qm', add_sub_cancel]
  let F (i : Fin 2) (q : ℝ × Torus2) := S.matrixAdjointOperator (d.g q.1 q.2)
    (roughJump_curvatureDerivative_internal S d.Bplus i q)
  let Dm (q : ℝ × Torus2) := ‖covDivCurvature S (d.Bplus q.1) q.2‖
  let Dp (q : ℝ × Torus2) := ‖covDivCurvature S (B q.1) q.2‖
  have hBs' : IsYMFlowOn S (Icc 0 T) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hg := hW.choose_spec.choose_spec.1.2.2.2.1
  have hF (i : Fin 2) : ContinuousOn (F i) (Ioo s T ×ˢ univ) :=
    nearYM_transported_derivative_cont_internal S hs.1 hsT hBs' hg i
  have hDm₀ := nearYM_dissipation_cont_internal S hT.1 hBs'
  have hDm : ContinuousOn Dm (Icc s T ×ˢ univ) :=
    hDm₀.mono (prod_mono_left (Icc_subset_Icc_left hs.1))
  have hBTb := hB.mono (Icc_subset_Icc_right ht)
  have hDp : ContinuousOn Dp (Icc T (T + b) ×ˢ univ) :=
    nearYM_dissipation_cont_internal S hTb hBTb
  have hFd (i : Fin 2) (q : ℝ × Torus2) : ‖F i q‖ ≤ Dm q := by
    change ‖S.matrixAdjointOperator (d.g q.1 q.2)
      (roughJump_curvatureDerivative_internal S d.Bplus i q)‖ ≤ Dm q
    rw [S.norm_matrixAdjointOperator_apply]
    exact nearYM_norm_curvatureDerivative_le_internal S d.Bplus i q
  let w₀ := b⁻¹
  let w₁ := T ^ (-2 * α + 4 / 3) * b ^ (-1 / 3 : ℝ)
  let w₂ := T ^ (-2 * α + 1 / 2) * b ^ (-2 * α + 1 / 2)
  let w₃ := T ^ (-2 * α + 1 - κ) * b ^ (-1 + κ) * jump ^ 2
  let w₄ := T ^ (-2 * α + 1 / 4) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) *
    ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a))
  let Em x := roughJump_heatEnergy_internal s T (T + b) x Dm
  let Ep x := roughJump_heatEnergy_internal T (T + b) (T + b) x Dp
  let M x := w₀ + w₁ * Em x + w₂ * Ep x + w₃ + w₄
  have hw₀ : 0 ≤ w₀ := inv_nonneg.mpr hb.1.le
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; positivity [hT.1, hb.1]
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity [hT.1, hb.1]
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; positivity [hT.1, hb.1]
  have hw₄ : 0 ≤ w₄ := by dsimp [w₄]; positivity [hT.1, hb.1]
  have hEm x : 0 ≤ Em x := roughJump_heatEnergy_nonneg_internal hsT.le hTb.le x Dm
  have hEp x : 0 ≤ Ep x := roughJump_heatEnergy_nonneg_internal hTb.le le_rfl x Dp
  have hM x : 0 ≤ M x := by dsimp only [M]; positivity [hEm x, hEp x]
  have hPoint (x : Torus2) :
      (∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
        ‖covariantCurl S (Bp b)
          (fun x' => Q₀ ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
        8 * D * C * M x := by
    rw [← hBend]
    change (∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i, ‖covariantCurl S (B (T + b))
      (fun x' => Q ζ.1 ζ.2 (T + b) x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤ _
    refine (roughJump_glued_square_of_test_internal S hsT.le
      (show 0 ≤ 8 * C * M x by positivity [hM x]) hBm' hInt hB hqm' hqp' hKp hQ ht' x ?_).trans ?_
    swap
    · exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity [hM x] : 0 ≤ 8 * C * M x)).trans_eq (by ring)
    intro h hh c e hsc heT hcut
    have hhc := ((IsOpenQuotientMap.id (X := ℝ)).prodMap
      torusProj_isOpenQuotientMap).continuous_comp_iff.1 hh.continuous
    have hzero (q : ℝ × Torus2) (hq : q.1 < c) : h q = 0 := hcut q fun hq' => hq.not_ge hq'.1
    let u r y := ∫ v in s..r, ∫ w, d.q v w r y (h (v, w))
    let W (i : Fin 2) (q : ℝ × Torus2) := (2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S d.B i q) (u q.1 q.2 i)
    let J (i : Fin 2) := roughJump_incomingBracket_internal S s T pm (fun y => Pp y x) u i (F i)
    let R (i : Fin 2) := roughJump_scalarThroughJump_internal s T pm (fun y => Pp y x) (W i) - J i
    let f := roughJump_scalarThroughJump_internal s T pm (fun y => Pp y x)
      (fun q => covariantCurl S (d.B q.1) (fun y => h (q.1, y)) q.2)
    let j := ∫ y, Pp y x (covariantCurl S (B T) (u T) y - covariantCurl S (d.B T) (u T) y)
    let G (i : Fin 2) := ∫ r in T..(T + b), ∫ y, pp (r - T) y b x ((2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S B i (r, y))
      ((∫ v in s..T, ∫ w, Q v w r y (h (v, w))) i))
    let E := ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2
    have hE : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    have hf : ‖f‖ ^ 2 ≤ Cfor * w₀ * E :=
      hFor S hsT hb.1 ht hBm' hB₂ hpm hpp₂' x (hPp x) hh hsc hzero
    have hj : ‖j‖ ^ 2 ≤ Cjmp * N ^ 2 * w₃ * E := by
      simpa only [j, u, qm', add_sub_cancel, w₃, jump, hBstart, N, E] using
        hJmp S hs.1 hsT hb.1 ht hBm hB hqm' hpp hC₀ hLoss x (hPp x) hhc.continuousOn
    have hJ (i : Fin 2) : ‖J i‖ ^ 2 ≤ Cin * N ^ 2 * w₁ * Em x * E :=
      (hIn S hs.1 hsT (hT.2.trans (by norm_num)) hb.1 ht hBm hB hqm hpm hpp hC₀ hLoss
        x (hPp x) hh hsc hzero i (hF i) hDm (hFd i)).2
    have hR' (i : Fin 2) : ‖R i‖ ^ 2 ≤ CR * w₄ * E :=
      hR ε hε δcap hδ T b s z L d Bext B hT hb hs hcap hAd hPrep hW hB
        pm pp hpm hpp x (fun y => Pp y x) (hPp x) h hh c e hsc heT hcut i
    obtain ⟨v, hv, hvEq⟩ := roughJump_outgoing_response_cont_internal
      S hBm' hB hqm' hqp' hKp hQ hh hsc heT hcut hsT (hTb.trans_le ht)
    have hG (i : Fin 2) : ‖G i‖ ^ 2 ≤ Cout * N ^ 2 * w₂ * Ep x * E := by
      have hv' := hv.mono (prod_mono_left (Icc_subset_Icc_right ht))
      have hLe := (hOut S hs.1 hsT hb.1 ht hBm hB hqm' hqp' hpp hKp hQ hC₀ hLoss hGrowth'
        hhc.continuousOn x i hv' (fun r hr y => hvEq r ⟨hr.1, hr.2.le.trans ht⟩ y)).2
      have hcont := (roughJump_curvatureDerivative_cont_internal S hTb hBTb i).norm
      have hmono := nearYM_heatEnergy_mono_internal hTb.le le_rfl x hcont hDp (fun q =>
        ⟨norm_nonneg _, nearYM_norm_curvatureDerivative_le_internal S B i q⟩)
      refine le_trans ?_ (le_trans hLe ?_)
      · apply le_of_eq
        congr 2
        apply intervalIntegral.integral_congr_Ioo_of_le hTb.le
        intro r hr
        exact integral_congr_ae (ae_of_all _ fun y => by
          simp only [hvEq r ⟨hr.1, hr.2.le.trans ht⟩ y, roughJump_curvatureDerivative_internal])
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (by positivity [hw₂] : 0 ≤ Cout * N ^ 2 * w₂)) hE
    let g : Fin 8 → 𝔤 := ![f, j, -J 1, -R 1, -J 0, -R 0, -G 1, -G 0]
    have hsplit := roughJump_curl_split_internal S hsT hb.1 ht hBm' hB hInt hqm' hqp'
      hpm hpp hKp hQ hh hsc heT hcut x (hPp x)
    have hEq : covariantCurl S (B (T + b))
        (fun x' => ∫ r in s..T, ∫ y, Q r y (T + b) x' (h (r, y))) x = ∑ i, g i := by
      simp only [qm', add_sub_cancel] at hsplit
      rw [hsplit]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, g, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      change f + j - _ - _ - G 1 - G 0 = _
      dsimp only [R, W]
      abel
    rw [hEq]
    refine (nearYM_sum_eight_sq_internal g).trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, g, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, norm_neg]
    have hsum := add_le_add hf (add_le_add hj (add_le_add (hJ 1) (add_le_add (hR' 1)
      (add_le_add (hJ 0) (add_le_add (hR' 0) (add_le_add (hG 1) (hG 0)))))))
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    dsimp only [M]
    have hc₁ : 0 ≤ 2 * Cin * N ^ 2 := by positivity
    have hc₂ : 0 ≤ 2 * Cout * N ^ 2 := by positivity
    have hc₃ : 0 ≤ Cjmp * N ^ 2 := by positivity
    have hc₄ : 0 ≤ 2 * CR := by positivity
    have h₀ : Cfor ≤ C := by dsimp only [C]; linarith only [hc₁, hc₂, hc₃, hc₄]
    have h₁ : 2 * Cin * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₂, hc₃, hc₄]
    have h₂ : 2 * Cout * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₃, hc₄]
    have h₃ : Cjmp * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₂, hc₄]
    have h₄ : 2 * CR ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₂, hc₃]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hw₀ hE),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg hw₁ (hEm x)) hE),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hw₂ (hEp x)) hE),
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hw₃ hE),
      mul_le_mul_of_nonneg_right h₄ (mul_nonneg hw₄ hE)]
  have hDmC : Continuous (fun q : Icc s T × Torus2 => Dm (q.1, q.2) ^ 2) :=
    (hDm.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun q => ⟨q.1.property, trivial⟩)).pow 2
  have hDpC : Continuous (fun q : Icc T (T + b) × Torus2 => Dp (q.1, q.2) ^ 2) :=
    (hDp.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun q => ⟨q.1.property, trivial⟩)).pow 2
  obtain ⟨hEment, hEmMass⟩ :=
    nearYM_integrable_and_integral_heat_dissipation_internal hsT.le hTb.le
      (d := fun r y => Dm (r, y) ^ 2) hDmC
      (fun _ _ => sq_nonneg _)
  obtain ⟨hEpent, hEpMass⟩ :=
    nearYM_integrable_and_integral_heat_dissipation_internal hTb.le le_rfl
      (d := fun r y => Dp (r, y) ^ 2) hDpC
      (fun _ _ => sq_nonneg _)
  have hMent : Integrable M := (((integrable_const w₀).add (hEment.const_mul w₁)).add
    (hEpent.const_mul w₂)).add (integrable_const w₃) |>.add (integrable_const w₄)
  have hMass : (∫ x, M x) =
      m * w₀ + w₁ * (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) +
        w₂ * (∫ r in T..(T + b), ∫ y, Dp (r, y) ^ 2) + m * w₃ + m * w₄ := by
    have h₀ := integrable_const (μ := (volume : Measure Torus2)) w₀
    have h₁ : Integrable (fun x => w₁ * Em x) := hEment.const_mul w₁
    have h₂ : Integrable (fun x => w₂ * Ep x) := hEpent.const_mul w₂
    have h₃ := integrable_const (μ := (volume : Measure Torus2)) w₃
    have h₄ := integrable_const (μ := (volume : Measure Torus2)) w₄
    have h₅ := integral_add (((h₀.add h₁).add h₂).add h₃) h₄
    have h₆ := integral_add ((h₀.add h₁).add h₂) h₃
    have h₇ := integral_add (h₀.add h₁) h₂
    have h₈ := integral_add h₀ h₁
    simp only [Pi.add_apply] at h₅ h₆ h₇ h₈
    dsimp only [M]
    rw [h₅, h₆, h₇, h₈]
    simp only [integral_const_mul, Em, Ep, roughJump_heatEnergy_internal, hEmMass, hEpMass,
      integral_const, smul_eq_mul, m]
  have hBpMass : (∫ r in T..(T + b), ∫ y, Dp (r, y) ^ 2) = drop Bp b := by
    simpa only [Dp, B, ← sub_eq_neg_add, drop, sub_self, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right (a := T) (b := T + b)
        (f := fun r => ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) T)
  have hBmMass : (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) ≤ drop d.Bplus T := by
    apply intervalIntegral.integral_mono_interval hs.1 hsT.le le_rfl
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    exact (continuousOn_integral_of_compact_support isCompact_univ (hDm₀.pow 2) (by simp))
      |>.intervalIntegrable_of_Icc hT.1.le
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hMent.const_mul (8 * D * C)) (ae_of_all _ hPoint)).trans ?_
  rw [integral_const_mul, hMass, hBpMass]
  rw [mul_assoc (8 * D * C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ m' * (w₀ + w₁ * drop d.Bplus T + w₂ * drop Bp b + w₃ + w₄)
  have hdrop₀ : 0 ≤ drop d.Bplus T := intervalIntegral.integral_nonneg hT.1.le
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hdrop₁ : 0 ≤ drop Bp b := intervalIntegral.integral_nonneg hb.1.le
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hMone : 1 ≤ m' := le_max_left _ _
  have hMle : m ≤ m' := le_max_right _ _
  have hEarlyMass : w₁ * (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) ≤ m' * (w₁ * drop d.Bplus T) :=
    (mul_le_mul_of_nonneg_left hBmMass hw₁).trans
      (le_mul_of_one_le_left (mul_nonneg hw₁ hdrop₀) hMone)
  calc
    _ ≤ m' * w₀ + m' * (w₁ * drop d.Bplus T) + m' * (w₂ * drop Bp b) + m' * w₃ + m' * w₄ :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hMle hw₀) hEarlyMass)
        (le_mul_of_one_le_left (mul_nonneg hw₂ hdrop₁) hMone))
          (mul_le_mul_of_nonneg_right hMle hw₃)) (mul_le_mul_of_nonneg_right hMle hw₄)
    _ = _ := by ring

/-- Internal (#98; TeX L14857–14868). On a subinterval of the prepared rough
flow the outgoing response growth is controlled by the original slab's loss. -/
theorem nearYM_outgoingGrowth_of_preparedFlow_internal (S : YMHSetting n 𝔤 V)
    {T a b C₀ ϰ : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hab : a + b ≤ T)
    (hα : 0 ≤ deltaLossOf ϰ) (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B Bp : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hAgree : EqOn Bp (fun r => B (a + r)) (Icc 0 b)) :
    ∀ r ∈ Ioc 0 b, Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ∫ u in (0 : ℝ)..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ b ^ (-deltaLossOf ϰ) := by
  have hbT : b ≤ T := (le_add_of_nonneg_left ha).trans hab
  obtain ⟨_, hGrowth⟩ := nearYM_exp_growth_internal S (hb.trans_le hbT) hB hC₀ hLoss
  intro r hr
  let F (u : ℝ) := ⨆ y : Torus2, ‖curvature S (B u) y 0 1‖
  have hEq : (∫ u in (0 : ℝ)..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) =
      ∫ u in a..(a + r), F u := by
    calc
      _ = ∫ u in (0 : ℝ)..r, F (a + u) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hr.1.le]
        intro u hu
        unfold F
        dsimp only
        rw [hAgree (Icc_subset_Icc_right hr.2 hu)]
      _ = _ := by
        simpa only [add_comm a, zero_add] using
          intervalIntegral.integral_comp_add_right (a := 0) (b := r) F a
  rw [hEq]
  exact (hGrowth ha (le_add_of_nonneg_right hr.1.le) (by linarith [hr.2])).trans
    (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hb hbT hα)

private theorem nearYM_eLpNorm_two_sq_internal {f : Torus2 → 𝔤} (hf : Continuous f) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := volume)
    (by norm_num) (by norm_num) hf.aestronglyMeasurable
  have he : eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [h, ← ENNReal.rpow_mul]
    simp
  rw [ENNReal.rpow_two] at he
  have hInt : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI : ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    refine (ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun x => sq_nonneg ‖f x‖)).trans ?_
    apply lintegral_congr
    intro x
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hI.symm] at he
  rw [← ENNReal.toReal_pow, he, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- Internal (#98; TeX L14857–14868). The original rough comparison witness
controls the dissipation of the rough flow over a positive-time subinterval. -/
theorem nearYM_subslab_dissipation_of_sameWitness_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a Krough T m M : ℝ} (hm : 0 < m) (hmT : m < T)
    (hκ : 0 ≤ kappaOf ϰ) (hKrough : 0 ≤ Krough)
    {z : Split 𝔤 V} {d : Prepared S}
    (hB : IsYMFlowOn S (Ioc 0 T) d.B) (hBs : IsYMFlowOn S (Icc 0 T) d.Bplus)
    (hW : HasIterationWitness S C₀ ϰ a Krough T z d)
    (hF : ∀ s ∈ Icc m T, curvatureL2 S (d.Bplus s) ≤ M) :
    let E := Krough * T ^ (-2 * a) * m ^ (-(kappaOf ϰ / 2)) * (m⁻¹ + M)
    (∫ r in m..T, ∫ y, ‖covDivCurvature S (d.B r) y‖ ^ 2) ≤
      4 * (∫ r in m..T, ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2) + 2 * E ^ 2 * (T - m) := by
  intro E
  obtain ⟨U, v, hW, _⟩ := hW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCompare, _⟩ := hW
  have hsub : Icc m T ⊆ Ioc (0 : ℝ) T := fun _ hr => ⟨hm.trans_le hr.1, hr.2⟩
  have hsub' : Icc m T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left hm.le
  have hBr := hB.mono hsub
  have hBsr := hBs.mono hsub'
  have hCont {B : ℝ → Torus2 → Conn} (h : IsYMFlowOn S (Icc m T) B) :
      ContinuousOn (fun r => ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2) (Icc m T) := by
    have hD := nearYM_dissipation_cont_internal S hmT h
    exact continuousOn_integral_of_compact_support isCompact_univ (hD.pow 2) (by simp)
  have hIS : IntervalIntegrable (fun r => ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2)
      volume m T := (hCont hBsr).intervalIntegrable_of_Icc hmT.le
  have hIE := (hIS.const_mul 4).add (intervalIntegrable_const (c := 2 * E ^ 2))
  have hBound (r : ℝ) (hr : r ∈ Icc m T) :
      (∫ y, ‖covDivCurvature S (d.B r) y‖ ^ 2) ≤
        4 * (∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2) + 2 * E ^ 2 := by
    let J (B : ℝ → Torus2 → Conn) (i : Fin 2) := roughJump_curvatureDerivative_internal S B i
    have hc {B : ℝ → Torus2 → Conn} (h : IsYMFlowOn S (Icc m T) B) (i : Fin 2) :
        Continuous (fun y => J B i (r, y)) :=
      (roughJump_curvatureDerivative_cont_internal S hmT h i).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
    let N (B : ℝ → Torus2 → Conn) (i : Fin 2) := (eLpNorm (fun y => J B i (r, y)) 2 volume).toReal
    have hd {B : ℝ → Torus2 → Conn} (h : IsYMFlowOn S (Icc m T) B) :
        (∫ y, ‖covDivCurvature S (B r) y‖ ^ 2) = N B 0 ^ 2 + N B 1 ^ 2 := by
      have hJ (i : Fin 2) : Integrable (fun y => ‖J B i (r, y)‖ ^ 2) volume :=
        ((hc h i).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      calc
        _ = ∫ y, ‖J B 0 (r, y)‖ ^ 2 + ‖J B 1 (r, y)‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ (norm_covDivCurvature_sq S (B r)))
        _ = _ := (integral_add (hJ 0) (hJ 1)).trans (congrArg₂ (· + ·)
          (nearYM_eLpNorm_two_sq_internal (hc h 0)).symm
          (nearYM_eLpNorm_two_sq_internal (hc h 1)).symm)
    let K := Krough * T ^ (-2 * a) * r ^ (-(kappaOf ϰ / 2))
    have hK : 0 ≤ K := by dsimp only [K]; positivity [hm.trans_le hr.1, hm.trans hmT]
    let F := fun y => curvature S (d.Bplus r) y 0 1
    have hFc : Continuous F := continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := (⊤ : ℕ∞))
        (by simpa using contDiff_torusLift_slice hBs.1 (hsub' hr)) 0 1).continuous
    have hFn : eLpNorm F 2 volume ≠ ⊤ :=
      (hFc.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
    have hFM : (eLpNorm F 2 volume).toReal ≤ M := by
      rw [← eLpNorm_norm F hFc.aestronglyMeasurable]
      simpa only [curvatureL2, twoFormNorm_curvature_eq_norm, F] using hF r hr
    have hn (i : Fin 2) : eLpNorm (fun y => J d.Bplus i (r, y)) 2 volume ≠ ⊤ :=
      ((hc hBsr i).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
    have hh := (hCompare r (hsub hr) 2 (Or.inl rfl)).2
    simp only [Fin.sum_univ_two] at hh
    have hErrorFin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := r ^ (-1 : ℝ)), hFn⟩)
    have hright : (eLpNorm (fun y => J d.Bplus 0 (r, y)) 2 volume +
        eLpNorm (fun y => J d.Bplus 1 (r, y)) 2 volume +
        ENNReal.ofReal K * (ENNReal.ofReal (r ^ (-1 : ℝ)) + eLpNorm F 2 volume)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hn 0, hn 1⟩, hErrorFin⟩
    have hSum := ENNReal.toReal_mono hright hh
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hn 0, hn 1⟩) hErrorFin,
      ENNReal.toReal_add (hn 0) (hn 1), ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hFn, ENNReal.toReal_ofReal hK,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hm.trans_le hr.1).le _), Real.rpow_neg_one] at hSum
    have hErr : K * (r⁻¹ + (eLpNorm F 2 volume).toReal) ≤ E := by
      have hKm : K ≤ Krough * T ^ (-2 * a) * m ^ (-(kappaOf ϰ / 2)) := by
        dsimp only [K]
        exact mul_le_mul_of_nonneg_left (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hm hr.1
          (div_nonneg hκ (by norm_num))) (by positivity [hm.trans hmT])
      exact mul_le_mul hKm (add_le_add ((inv_le_inv₀ (hm.trans_le hr.1) hm).2 hr.1) hFM)
        (add_nonneg (inv_nonneg.mpr (hm.trans_le hr.1).le) ENNReal.toReal_nonneg)
        (by positivity [hm, hm.trans hmT])
    rw [hd hBr, hd hBsr]
    have hN : ∀ B i, 0 ≤ N B i := fun _ _ => ENNReal.toReal_nonneg
    have hA : N d.B 0 + N d.B 1 ≤ N d.Bplus 0 + N d.Bplus 1 + E := by
      rw [← ENNReal.toReal_add
        ((hc hBr 0).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
        ((hc hBr 1).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top]
      exact hSum.trans (add_le_add_right hErr (N d.Bplus 0 + N d.Bplus 1))
    have hP := pow_le_pow_left₀ (add_nonneg (hN _ _) (hN _ _)) hA 2
    nlinarith only [hP, mul_nonneg (hN d.B 0) (hN d.B 1),
      sq_nonneg (N d.Bplus 0 - N d.Bplus 1), sq_nonneg (N d.Bplus 0 + N d.Bplus 1 - E)]
  refine (intervalIntegral.integral_mono_on hmT.le
    ((hCont hBr).intervalIntegrable_of_Icc hmT.le) hIE hBound).trans_eq ?_
  rw [intervalIntegral.integral_add (hIS.const_mul 4) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Internal (#98; TeX L14857–14868). The smooth restart at the positive-time
midpoint continues the same rough background and has the outgoing response and
dissipation bounds on the remaining half. -/
theorem nearYM_midpoint_outgoingBounds_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a Krough T M : ℝ} (hT : 0 < T) (hκ : 0 ≤ kappaOf ϰ)
    (hα : 0 ≤ deltaLossOf ϰ) (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hKrough : 0 ≤ Krough) {z : Split 𝔤 V} {d : Prepared S}
    (hB : IsYMFlowOn S (Ioc 0 T) d.B) (hBs : IsYMFlowOn S (Icc 0 T) d.Bplus)
    (hLoss : lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hW : HasIterationWitness S C₀ ϰ a Krough T z d)
    (hF : ∀ s ∈ Icc (T / 2) T, curvatureL2 S (d.Bplus s) ≤ M) :
    let m := T / 2
    let E := Krough * T ^ (-2 * a) * m ^ (-(kappaOf ϰ / 2)) * (m⁻¹ + M)
    ∃ Bp : ℝ → Torus2 → Conn, IsSmoothYMFlowFrom S (d.B m) Bp ∧
      EqOn Bp (fun s => d.B (m + s)) (Icc 0 m) ∧
      (∀ r ∈ Ioc 0 m, Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ u in (0 : ℝ)..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ m ^ (-deltaLossOf ϰ)) ∧
      (∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤
        4 * (∫ r in m..T, ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2) + 2 * E ^ 2 * m := by
  intro m E
  have hm : 0 < m := half_pos hT
  have hmT : m < T := half_lt_self hT
  have hmm : m + m = T := by dsimp only [m]; ring
  have hShift : IsYMFlowOn S (Icc 0 m) (fun s => d.B (m + s)) :=
    (hB.comp_const_add m).mono fun s hs =>
      show m + s ∈ Ioc 0 T from
        ⟨add_pos_of_pos_of_nonneg hm hs.1, (add_le_add_right hs.2 m).trans_eq hmm⟩
  obtain ⟨Bp, hBp⟩ := (existsUnique_isSmoothYMFlowFrom S
    (contDiff_torusLift_slice hB.1 (show m ∈ Ioc 0 T from ⟨hm, hmT.le⟩))).1
  have hAgree := isYMFlowOn_Icc_unique S (hBp.1.mono Icc_subset_Ici_self) hShift
    (by simpa only [add_zero] using hBp.2)
  refine ⟨Bp, hBp, hAgree, nearYM_outgoingGrowth_of_preparedFlow_internal
    S hm hm.le hmm.le hα hC₀ hB hLoss hAgree, ?_⟩
  have hEq : (∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) =
      ∫ r in m..T, ∫ y, ‖covDivCurvature S (d.B r) y‖ ^ 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (d.B (m + r)) y‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hm.le]
        intro r hr
        dsimp only
        rw [hAgree r hr]
      _ = _ := by
        simpa only [add_comm, zero_add, hmm] using
          intervalIntegral.integral_comp_add_right (a := 0) (b := m)
            (fun r => ∫ y, ‖covDivCurvature S (d.B r) y‖ ^ 2) m
  rw [hEq]
  have hLag : T - m = m := by linarith only [hmm]
  simpa only [hLag] using nearYM_subslab_dissipation_of_sameWitness_internal S hm hmT hκ hKrough
    hB hBs hW hF

/-- Internal (#98; TeX L14857–14868). The no-jump glued kernel is the original
rough kernel. The outgoing right source trace is taken at a positive original time. -/
theorem nearYM_noJump_kernel_internal (S : YMHSetting n 𝔤 V)
    {T m : ℝ} (hm : 0 < m) (hmT : m < T)
    {B Bp : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hAgree : EqOn Bp (fun u => B (m + u)) (Icc 0 (T - m)))
    {q qp : Kernel Conn} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hqp : IsCovHeatKernelCurv S S.bracket (T - m) Bp qp)
    {Kp : Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hTrace : ∀ x y, Tendsto (fun r => qp r y (T - m) x) (𝓝[>] (0 : ℝ)) (𝓝 (Kp x y))) :
    ∀ s ∈ Ioo 0 m, ∀ y x, q s y T x = ∫ w, (Kp x w).comp (q s y m w) := by
  let d := T - m
  let Q : Kernel Conn := fun r y u x => q (m + r) y (m + u) x
  have hd : 0 < d := sub_pos.mpr hmT
  have hShift : IsYMFlowOn S (Ioc 0 d) (fun u => B (m + u)) :=
    (hB.comp_const_add m).mono fun u hu =>
      show m + u ∈ Ioc 0 T from ⟨by linarith [hu.1], by dsimp [d] at hu; linarith [hu.2]⟩
  have hQ : IsCovHeatKernelCurv S S.bracket d (fun r => B (m + r)) Q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hm.le hq
  have hp' : IsCovHeatKernelCurv S S.bracket d (fun r => B (m + r)) qp := by
    refine ⟨hqp.1, fun r hr f hf => ?_⟩
    obtain ⟨v, hv, hv₀, hvq⟩ := hqp.2 r hr f hf
    refine ⟨v, ⟨hv.1, fun u hu x => ?_⟩, hv₀, hvq⟩
    change HasDerivAt (fun r => v r x) (covLapCurv S S.bracket (B (m + u)) (v u) x) u
    have hmem := interior_subset hu
    have heq : Bp u = B (m + u) := hAgree ⟨hr.1.le.trans hmem.1, hmem.2⟩
    rw [← heq]
    exact hv.2 u hu x
  have hUnique := isCovHeatKernelCurv_unique_on S hShift _ _ hp' hQ
  have hSlice (x y : Torus2) : Kp x y = q m y T x := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    let f (r : ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (m + r, η, T, ξ)
    have hf : Continuous f := (continuous_const.add continuous_id).prodMk continuous_const
    have hMaps : MapsTo f (Ioo (-m) d) {z | 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T} :=
      fun r hr => ⟨by dsimp [f]; linarith [hr.1], by dsimp [f, d] at *; linarith [hr.2], le_rfl⟩
    have hCont := hq.1.continuousOn.comp hf.continuousOn hMaps
    have hAt := hCont.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hm, hd⟩)
    have hlim : Tendsto (fun r => q (m + r) (torusProj η) T (torusProj ξ)) (𝓝[>] (0 : ℝ))
        (𝓝 (q m (torusProj η) T (torusProj ξ))) := by
      simpa only [f, Function.comp_def, add_zero] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique (hTrace _ _)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    simpa only [Q, d, add_sub_cancel] using (hUnique r (torusProj η) d (torusProj ξ)
      hr.1 hr.2 le_rfl).symm
  intro s hs y x
  simp_rw [hSlice]
  exact Proofs.isCovHeatKernelCurv_bracket_comp S hB hq hs.1 hs.2 hmT le_rfl y x

private theorem nearYM_smoothCurvature_le_of_cap (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ : ℝ} (ha : 0 < a) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (b : RestartState S ϰ a ε δ γ₀) {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S b.val.1.Aplus B) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    0 < T → ∀ s ≥ 0, curvatureL2 S (B s) ≤ (2 / a) * T ^ (-1 - a) := by
  intro T hT s hs
  let F := eLpNorm (fun x => twoFormNorm (curvature S b.val.1.Aplus x)) 2 volume
  let P := timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus
  have hP : P ≤ ENNReal.ofReal ε := AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _
  have hFin : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
  have hCap : T ≤ P.toReal := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hFin ((min_le_left _ _).trans (min_le_left _ _))
  have hT₁ : T ≤ 1 := hCap.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hP).trans
    ((ENNReal.toReal_ofReal hε.1.le).le.trans (hε.2.trans (by norm_num))))
  have hSize : T * F.toReal ≤ 2 * ε * |Real.log T| :=
    mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ (rOf ϰ) γ₀ hε.1 hε.2 hT hCap
  have hA := b.property.2.1
  have hF : F ≠ ⊤ := (eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))).ne
  have hE := hB.energy_identity S hs
  have hMon : curvatureL2 S (B s) ≤ F.toReal := by
    apply ENNReal.toReal_mono hF
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simpa only [ENNReal.rpow_two] using le_self_add.trans_eq hE
  refine hMon.trans (le_of_mul_le_mul_left ?_ hT)
  have hLog := (Real.abs_log_mul_self_rpow_lt T a hT hT₁ ha).le
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hT.le a)] at hLog
  have hLog' : |Real.log T| ≤ T ^ (-a) / a := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hT a)).mp
    calc
      T ^ a * |Real.log T| = |Real.log T| * T ^ a := mul_comm _ _
      _ ≤ 1 / a := hLog
      _ = T ^ a * (T ^ (-a) / a) := by
        rw [← mul_div_assoc, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ 2 * ε * |Real.log T| := hSize
    _ ≤ 2 * (T ^ (-a) / a) := mul_le_mul (by linarith [hε.2]) hLog' (abs_nonneg _) (by norm_num)
    _ = T * ((2 / a) * T ^ (-1 - a)) := by
      have hPow : T * T ^ (-1 - a) = T ^ (-a) := by
        conv_lhs => lhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hT, show 1 + (-1 - a) = -a by ring]
      rw [mul_left_comm T, hPow]
      ring

/-- Internal (#98; TeX L14857–14868). At an active prepared state, the midpoint
has a smooth outgoing continuation with the required growth and dissipation scales. -/
theorem nearYM_activeMidpoint_of_ordinaryMap_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a ε δ γ₀ Krough : ℝ} (ha : 0 < a) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hκ : 0 ≤ kappaOf ϰ) (hα : 0 ≤ deltaLossOf ϰ)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hKrough : 0 ≤ Krough)
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (hChange : 0 ≤ k.Cchange) (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ)
    {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hMap : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (b : RestartState S ϰ a ε δ γ₀) (hActive : plannedHalf D k b ≠ 0) :
    let T : ℝ := stateCap S ϰ a ε δ γ₀ b
    let m := T / 2
    let d := D.base.plan b
    let M := (2 / a) * T ^ (-1 - a)
    let e := Krough * T ^ (-2 * a) * m ^ (-(kappaOf ϰ / 2)) * (m⁻¹ + M)
    0 < T → ∃ Bp : ℝ → Torus2 → Conn, IsSmoothYMFlowFrom S (d.B m) Bp ∧
      EqOn Bp (fun s => d.B (m + s)) (Icc 0 m) ∧
      (∀ r ∈ Ioc 0 m, Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ u in (0 : ℝ)..r, ⨆ y : Torus2, ‖curvature S (Bp u) y 0 1‖) ≤ m ^ (-deltaLossOf ϰ)) ∧
      (∫ r in (0 : ℝ)..m, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤
        4 * ((16 * k.Cchange + 1) / T) + 2 * e ^ 2 * m := by
  intro T m d M e hT
  obtain ⟨hCap, hSlab, hW, _, hInit⟩ := hMap.2.2.2.1 b
  obtain ⟨_, _, _, _, hBs, _⟩ := hCap.1
  have hBsc := hBs.1.mono (show Icc (0 : ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)
  have hF := nearYM_smoothCurvature_le_of_cap S ha hε b hBs hT
  obtain ⟨Bp, hBp, hEq, hGrowth, hDiss⟩ := nearYM_midpoint_outgoingBounds_internal S hT hκ hα
    hC₀ hKrough hInit.1.2.1 hBsc hSlab.2.1 hW
    (fun s hs => hF s ((half_pos hT).le.trans hs.1))
  refine ⟨Bp, hBp, hEq, hGrowth, hDiss.trans ?_⟩
  let f (r : ℝ) := ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2
  have hf : IntervalIntegrable f volume 0 T := by
    have h := nearYM_dissipation_cont_internal S hT hBsc
    exact (continuousOn_integral_of_compact_support isCompact_univ (h.pow 2) (by simp))
      |>.intervalIntegrable_of_Icc hT.le
  have hsub : (∫ r in m..T, f r) ≤ ∫ r in (0 : ℝ)..T, f r :=
    intervalIntegral.integral_mono_interval (half_pos hT).le (half_le_self hT.le) le_rfl
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) hf
  have hAct := activeHalfDelay_dissipation_internal D k b hChange hc₄ hcᵣ hActive
  have hAll : (∫ r in (0 : ℝ)..T, f r) ≤ (16 * k.Cchange + 1) / T := by
    have hNonneg : 0 ≤ ∫ r in (0 : ℝ)..T, f r :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
    dsimp only [nearYMWholeSlab_dissipation] at hAct
    rw [← intervalIntegral.integral_of_le hT.le] at hAct
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAct 2
    rwa [Real.sq_sqrt hNonneg, div_pow, Real.sq_sqrt (show 0 ≤ 16 * k.Cchange + 1 by positivity),
      Real.sq_sqrt hT.le] at h
  exact add_le_add (mul_le_mul_of_nonneg_left (hsub.trans hAll) (by norm_num)) le_rfl

/-- Internal (#98; TeX L14857–14868). The original preparation and continuation
restrict to a shorter incoming slab, with the loss estimate at the shorter scale. -/
theorem nearYM_incomingCapPreparation_mono_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ : ℝ} (hC₀ : 0 ≤ C₀) (hWeight : roughDataWeightOf ϰ ≤ 1)
    (hα : 0 ≤ deltaLossOf ϰ) {m T : ℝ≥0} (hm : 0 < m) (hmT : m ≤ T)
    {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (h : IsCapPreparation S C₀ ϰ T z d Bext) : IsCapPreparation S C₀ ϰ m z d Bext := by
  have hm' : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm
  have hle : (m : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hmT
  have hi : Icc (0 : ℝ) m ⊆ Icc 0 T := Icc_subset_Icc_right hle
  have hj : Ioc (0 : ℝ) m ⊆ Ioc 0 T := Ioc_subset_Ioc_right hle
  obtain ⟨hp, hEq, hExt, hLoss⟩ := h
  obtain ⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB, hg, hg', hgCont, hSol, hC, hΦ,
    hq, hp', hp⟩ := hp
  refine ⟨⟨A, H, hA, hH, hBs, hgA, hgH, hgR, hB.mono_horizon hm' hle,
    fun s hs => hg s (hi hs), fun s hs => hg' s (hj hs),
    fun s hs => (hgCont s (hi hs)).mono_left (nhdsWithin_mono s hi),
    Proofs.isDeterministicSystemSol_mono_horizon hSol hm' hle,
    (Proofs.deterministicContinuityNorm_mono_horizon _ _ _ _ hle).trans_lt hC,
    (Proofs.deterministicContinuityNorm_mono_horizon _ _ _ _ hle).trans_lt hΦ,
    IsCovHeatKernelCurv.mono_horizon S S.bracket hle hq,
    IsFundamentalSolOn.mono_horizon hle hp', IsFundamentalSolOn.mono_horizon hle hp⟩,
    hEq.mono hj, hExt.mono_horizon (by positivity) (by gcongr), ?_⟩
  exact ((lossFactor_mono_time S hC₀ hWeight d.B hle).trans hLoss).trans
    (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hm' hle hα))

/-- Internal (#98; TeX L14857–14868). The same rough witness restricts to a
shorter slab with exponent `2 * a`, which absorbs the original smooth loss. -/
theorem nearYM_iterationWitness_restrict_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a Krough T m : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hR : 0 ≤ Krough)
    (hT : T ≤ 1) (hm : 0 < m) (hmT : m ≤ T) {z : Split 𝔤 V} {d : Prepared S}
    (hGr : gronwallPertLoss S C₀ T d.Bplus 100 ≤ ENNReal.ofReal (T ^ (-a)))
    (hW : HasIterationWitness S C₀ ϰ a Krough T z d) :
    HasIterationWitness S C₀ ϰ (2 * a) Krough m z d := by
  let K := T ^ (-2 * a)
  let J := m ^ (-2 * (2 * a))
  let G := T ^ (-a)
  have hT₀ := hm.trans_le hmT
  have hK : 0 ≤ K := Real.rpow_nonneg hT₀.le _
  have hJ : 0 ≤ J := Real.rpow_nonneg hm.le _
  have hG : 1 ≤ G := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT₀ hT (neg_nonpos.mpr ha)
  have hKG : K * G ≤ J := by
    dsimp only [K, G, J]
    rw [← Real.rpow_add hT₀]
    exact (Real.rpow_le_rpow_of_exponent_ge hT₀ hT
      (show -2 * (2 * a) ≤ -2 * a + -a by linarith only [ha])).trans
      (by simpa only [neg_mul] using
        AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hm hmT (show 0 ≤ 2 * (2 * a) by positivity))
  have hKJ : K ≤ J := (le_mul_of_one_le_right hK hG).trans hKG
  have hOne (k : ℕ) : 1 ≤ gronwallPertLoss S C₀ m d.Bplus k :=
    one_le_mul (one_le_gronwallFactor hC₀ _ _ _) (one_le_pow₀ le_self_add)
  have hBound (k p : ℕ) (hk : k ≤ 100) (hp : p ≠ 0) :
      ENNReal.ofReal (K ^ p) * gronwallPertLoss S C₀ T d.Bplus k ≤
        ENNReal.ofReal (J ^ p) * gronwallPertLoss S C₀ m d.Bplus k := by
    calc
      _ ≤ ENNReal.ofReal (K ^ p) * ENNReal.ofReal G :=
        mul_le_mul' le_rfl ((gronwallPertLoss_mono_k S C₀ T d.Bplus hk).trans hGr)
      _ ≤ ENNReal.ofReal ((K * G) ^ p) := by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hK _)]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_self_pow₀ hG hp))
      _ ≤ ENNReal.ofReal (J ^ p) := ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity [hG]) hKG p)
      _ ≤ _ := le_mul_of_one_le_right' (hOne k)
  have hi : Icc (0 : ℝ) m ⊆ Icc 0 T := Icc_subset_Icc_right hmT
  have hj : Ioc (0 : ℝ) m ⊆ Ioc 0 T := Ioc_subset_Ioc_right hmT
  obtain ⟨U, L, hW, hSame⟩ := hW
  obtain ⟨hg₀, hg, hgLim, hgSmooth, hODE, hFlow, hU, hGauge, hL, hRem, hCurv, hEnergy⟩ := hW
  refine ⟨U, L, ⟨hg₀, fun t ht => hg t (hi ht),
    fun t ht => (hgLim t (hi ht)).mono_left (nhdsWithin_mono t hi),
    hgSmooth.mono (prod_mono_left hj), fun t ht x => (hODE t (hj ht) x).mono hj, ?_,
    hU.mono (prod_mono_left hj), fun t ht => hGauge t (hj ht),
    isPropagationFrom_of_horizon_le hmT hL, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A₀s, A₀, hA₀s, hGA, hA₀⟩ := hFlow
    exact ⟨A₀s, A₀, hA₀s, hGA, isYMFlowFrom_mono_horizon S hm hmT hA₀⟩
  · intro t ht
    refine (hRem t (hj ht)).trans ?_
    change ENNReal.ofReal (Krough * K ^ 2 * t ^ ((1 - kappaOf ϰ) / 2)) *
      gronwallPertLoss S C₀ T d.Bplus 2 ≤
      ENNReal.ofReal (Krough * J ^ 2 * t ^ ((1 - kappaOf ϰ) / 2)) *
        gronwallPertLoss S C₀ m d.Bplus 2
    simp only [ENNReal.ofReal_mul (mul_nonneg hR (sq_nonneg K)),
      ENNReal.ofReal_mul (mul_nonneg hR (sq_nonneg J)), ENNReal.ofReal_mul hR]
    calc
      _ = (ENNReal.ofReal (K ^ 2) * gronwallPertLoss S C₀ T d.Bplus 2) *
          (ENNReal.ofReal Krough * ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2))) := by ac_rfl
      _ ≤ (ENNReal.ofReal (J ^ 2) * gronwallPertLoss S C₀ m d.Bplus 2) *
          (ENNReal.ofReal Krough * ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2))) :=
        mul_le_mul' (hBound 2 2 (by decide) (by decide)) le_rfl
      _ = _ := by ac_rfl
  · intro t ht p hp
    have ht₀ := ht.1
    obtain ⟨hF, hD⟩ := hCurv t (hj ht) p hp
    exact ⟨hF.trans (by gcongr), hD.trans (by gcongr)⟩
  · intro t ht
    refine (hEnergy t (hj ht)).trans ?_
    simp only [mul_add, ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hT₀.le (-2 * a)) _),
      ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hm.le (-2 * (2 * a))) _)]
    have hcomp (p : ℕ) (hp : p ≠ 0) (X : ℝ≥0∞) :
        ENNReal.ofReal Krough * gronwallPertLoss S C₀ T d.Bplus 3 * (ENNReal.ofReal (K ^ p) * X) ≤
        ENNReal.ofReal Krough * gronwallPertLoss S C₀ m d.Bplus 3 * (ENNReal.ofReal (J ^ p) * X) :=
      calc
        _ = (ENNReal.ofReal (K ^ p) * gronwallPertLoss S C₀ T d.Bplus 3) *
            (ENNReal.ofReal Krough * X) := by ac_rfl
        _ ≤ (ENNReal.ofReal (J ^ p) * gronwallPertLoss S C₀ m d.Bplus 3) *
            (ENNReal.ofReal Krough * X) := mul_le_mul' (hBound 3 p (by decide) hp) le_rfl
        _ = _ := by ac_rfl
    simp only [mul_assoc] at hcomp ⊢
    exact add_le_add (add_le_add (hcomp 2 (by decide) _) (hcomp 3 (by decide) _))
      (hcomp 3 (by decide) _)
  · intro t ht β hβ p hp
    obtain ⟨hH, hA, hC⟩ := hSame t (hj ht) β hβ p hp
    have hZ : ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2) * K) ≤
        ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2) * J) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKJ (Real.rpow_nonneg ht.1.le _))
    have hZG : gronwallPertLoss S C₀ T d.Bplus 1 *
        ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2) * K) ≤ gronwallPertLoss S C₀ m d.Bplus 1 *
          ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2) * J) := by
      simp only [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      simpa only [pow_one, mul_left_comm, mul_comm, mul_assoc] using
        mul_le_mul_right (hBound 1 1 (by decide) (by decide))
          (ENNReal.ofReal (t ^ ((1 - kappaOf ϰ) / 2)))
    refine ⟨?_, ?_, ?_⟩
    · intro v₀ w₀ v w hAct hv hw
      obtain ⟨h₁, h₂⟩ := hH v₀ w₀ v w hAct hv hw
      exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩
    · intro v₀ w₀ v w hAct hv hw
      obtain ⟨h₁, h₂⟩ := hA v₀ w₀ v w hAct hv hw
      exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩
    · intro v₀ w₀ v w hAct hv hw
      refine (hC v₀ w₀ v w hAct hv hw).trans ?_
      have hGZ := mul_le_mul' (le_rfl (a := ENNReal.ofReal Krough)) hZG
      rw [← mul_assoc, ← mul_assoc] at hGZ
      exact mul_le_mul' hGZ le_rfl


end YangMillsGlobal.Modified

end
