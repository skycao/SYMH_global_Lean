/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
public import YangMillsGlobal.Stochastic.NoiseProjectionWick

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import YangMillsGlobal.Deterministic.RestartJetComparison
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.OrdinaryRestartContinuation
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalLollipopCovariantNorm
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopPairingContinuity
import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffLimitIdentification
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.HiggsDerivativeClosedRows
import YangMillsGlobal.Stochastic.CylindricalPathIntegral
import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundScalarHeatBounds
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Linear responses at a rough ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; H6). The uniform normalized norm moments on a rough restart. -/
@[expose] def normalized_rough_restart_moments_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ M > (0 : ℝ),
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      IsCylindricalWiener 𝓕 P W →
      ∀ {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → Conn},
        (cap : ℝ) ∈ Ioc 0 T₀ → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
        IsPrepared S ϰ cap z d → EqOn Bext d.B (Ioc 0 (cap : ℝ)) →
        IsInitialClassFlow S (kappaOf ϰ) (2 * cap) d.A₀ Bext →
        lossFactor S C₀ ϰ (2 * cap) Bext ≤
          ENNReal.ofReal (2 * ((2 * (cap : ℝ)) ^ (-(kappaOf ϰ / 20)))) →
        ∃ (U : Ω → ℝ → TestDual Conn) (Z : Ω → ℝ → TestDual V),
          Filter.Eventually
            (fun sample => IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) (U sample) (Z sample))
            (MeasureTheory.ae P) ∧
          ∀ t ∈ Ioc (0 : ℝ) cap,
            let X := fun sample => linearConnTest S ϰ cap t Bext (U sample)
            let Y := fun sample => linearHiggsTest S ϰ cap t Bext (Z sample)
            AEMeasurable X P ∧ AEMeasurable Y P ∧
            ∀ p ≥ (2 : ℝ), max
              (eLpNorm (fun sample => ENNReal.ofReal ((cap : ℝ) ^ (-(kappaOf ϰ / 5))) * X sample)
                (ENNReal.ofReal p) P)
              (eLpNorm (fun sample => ENNReal.ofReal ((cap : ℝ) ^ (-(kappaOf ϰ / 5))) * Y sample)
                (ENNReal.ofReal p) P) ≤ ENNReal.ofReal (M * Real.sqrt p)

/-- Internal (#100; H6). Kernelhood on a positive slab depends on the operator there. -/
private theorem roughRestart_fundamentalSolOn_congr_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L L' : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ} {p : Kernel E}
    (hL : EqOn L L' (Ioc 0 T)) (hp : IsFundamentalSolOn L T p) :
    IsFundamentalSolOn L' T p := by
  refine ⟨hp.1, fun s hs φs hφs => ?_⟩
  obtain ⟨φ, hφ, hValue, hRep⟩ := hp.2 s hs φs hφs
  refine ⟨φ, ⟨hφ.1, fun t ht x => ?_⟩, hValue, hRep⟩
  have ht' := interior_subset ht
  have htPos : t ∈ Ioc (0 : ℝ) T := ⟨hs.1.trans_le ht'.1, ht'.2⟩
  simpa only [hL htPos] using hφ.2 t ht x

/-- Internal (#100; H6). The two incoming kernels of the prepared data are also kernels of
the particular continuation on the incoming slab. -/
theorem IsPrepared.incoming_kernels_on_rough_restart_internal {S : YMHSetting n 𝔤 V}
    {ϰ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hd : IsPrepared S ϰ cap z d) (hAgree : EqOn Bext d.B (Ioc 0 (cap : ℝ))) :
    IsCovHeatKernelCurv S S.bracket cap Bext d.q ∧
      IsCovHeatKernel (higgsAct S) cap Bext d.p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := hd
  exact ⟨roughRestart_fundamentalSolOn_congr_internal
      (fun _ ht => congrArg (covLapCurv S S.bracket) (hAgree ht).symm) hq,
    roughRestart_fundamentalSolOn_congr_internal
      (fun _ ht => congrArg (covLap (higgsAct S)) (hAgree ht).symm) hp⟩

/-- Internal (#100; H6). Extend the two prepared kernels on the given continuation. -/
theorem IsPrepared.exists_rough_restart_kernels_internal {S : YMHSetting n 𝔤 V}
    {ϰ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hd : IsPrepared S ϰ cap z d) (hAgree : EqOn Bext d.B (Ioc 0 (cap : ℝ)))
    (hB : IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext) :
    ∃ (q : Kernel Conn) (p : Kernel V),
      IsCovHeatKernelCurv S S.bracket (2 * (cap : ℝ)) Bext q ∧
      IsCovHeatKernel (higgsAct S) (2 * (cap : ℝ)) Bext p ∧
      IsCovHeatKernelCurv S S.bracket cap Bext q ∧
      IsCovHeatKernel (higgsAct S) cap Bext p ∧
      (∀ s y t x, 0 < s → s < t → t ≤ (cap : ℝ) → q s y t x = d.q s y t x) ∧
      (∀ s y t x, 0 < s → s < t → t ≤ (cap : ℝ) → p s y t x = d.p s y t x) := by
  have hc : 0 < (cap : ℝ) := by linarith only [hB.1.1]
  have hle : (cap : ℝ) ≤ 2 * (cap : ℝ) := by linarith only [hc]
  have hFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hB.1.2.1
  have hBshort := hFlow.mono (Ioc_subset_Ioc_right hle)
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hB.1.1 hB.1.2.1).1
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hB.1.1 hB.1.2.1).1
  have hqs := IsCovHeatKernelCurv.mono_horizon S S.bracket hle hq
  have hps := IsFundamentalSolOn.mono_horizon hle hp
  obtain ⟨hqd, hpd⟩ := hd.incoming_kernels_on_rough_restart_internal hAgree
  exact ⟨q, p, hq, hp, hqs, hps,
    (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hc hBshort).2 q d.q hqs hqd,
    (existsUnique_isCovHeatKernel_of_liftedEvolution S hc hBshort).2 p d.p hps hpd⟩

/-- Internal (#100; H6). The factor two is absorbed with strict slack to the lollipop exponent. -/
theorem rough_restart_loss_slack_internal {κ : ℝ} (hκ : 0 < κ) :
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {T : ℝ}, T ∈ Ioc 0 T₀ → 2 * ((2 * T) ^ (-(κ / 20))) ≤ (2 * T) ^ (-(κ / 16)) := by
  let r : ℝ := (1 / 2 : ℝ) ^ (80 / κ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (r / 2) (1 / 128), ⟨lt_min (half_pos hr) (by norm_num), min_le_right _ _⟩, ?_⟩
  intro T hT
  have hpos : 0 < 2 * T := mul_pos (by norm_num) hT.1
  have hle : 2 * T ≤ r := by linarith only [hT.2.trans (min_le_left _ _)]
  have hp : (2 * T) ^ (κ / 80) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow hpos.le hle (by positivity)).trans_eq ?_
    dsimp only [r]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show 80 / κ * (κ / 80) = 1 by field_simp, Real.rpow_one]
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (κ / 16)))
  rw [mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  rw [show -(κ / 16) + κ / 16 = 0 by ring, Real.rpow_zero,
    show -(κ / 20) + κ / 16 = κ / 80 by ring]
  linarith only [hp]

/-- Internal (#100; H6). On a uniformly shorter cap, the fixed multiplier from
continuation is absorbed by the gap from its loss exponent to `κ / 20`. -/
theorem eventually_rough_restart_continuation_loss_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {C₀ cap : ℝ} {B Bext : ℝ → Torus2 → Conn}, 0 ≤ C₀ → cap ∈ Ioc 0 T₀ →
        IsYMFlowOn S (Ioc 0 (2 * cap)) Bext → EqOn Bext B (Ioc 0 cap) →
        lossFactor S C₀ ϰ cap B ≤ ENNReal.ofReal (cap ^ (-deltaLossOf ϰ)) →
        lossFactor S C₀ ϰ (2 * cap) Bext ≤
          ENNReal.ofReal (2 * ((2 * cap) ^ (-(kappaOf ϰ / 20)))) := by
  obtain ⟨A, _, K, hK, hBound⟩ := exists_lossFactor_bound_of_restart_continuation S
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_mul_deltaLossOf_lt_mul_kappaOf A (by norm_num : (0 : ℝ) < 1 / 20)] with ϰ hϰ hGap
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hw : roughDataWeightOf ϰ ≤ 1 := by unfold roughDataWeightOf; linarith only [hκ]
  have hδ : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.1.le _
  have hδ₁ : deltaLossOf ϰ ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have hK₀ := zero_lt_one.trans_le hK
  let g := kappaOf ϰ / 20 - (A : ℝ) * deltaLossOf ϰ
  have hg : 0 < g := by dsimp only [g]; linarith only [hGap]
  let r := (K⁻¹) ^ g⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hK₀) _
  refine ⟨min (r / 2) (1 / 128), ⟨lt_min (half_pos hr) (by norm_num), min_le_right _ _⟩, ?_⟩
  intro C₀ cap B Bext hC₀ hc hBext hAgree hLoss
  have hU : 0 < 2 * cap := mul_pos (by norm_num) hc.1
  have hcr : 2 * cap ≤ r := by linarith only [hc.2.trans (min_le_left _ _)]
  have hc₁ : 2 * cap ≤ 1 := by linarith only [hc.2.trans (min_le_right _ _)]
  have hpow : (2 * cap) ^ g ≤ K⁻¹ := by
    refine (Real.rpow_le_rpow hU.le hcr hg.le).trans_eq ?_
    dsimp only [r]
    rw [← Real.rpow_mul (inv_nonneg.mpr hK₀.le), inv_mul_cancel₀ hg.ne', Real.rpow_one]
  have hSmall : K * (2 * cap) ^ (-((A : ℝ) * deltaLossOf ϰ)) ≤
      (2 * cap) ^ (-(kappaOf ϰ / 20)) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hU (kappaOf ϰ / 20))
    rw [mul_assoc, ← Real.rpow_add hU, ← Real.rpow_add hU,
      show -((A : ℝ) * deltaLossOf ϰ) + kappaOf ϰ / 20 = g by dsimp only [g]; ring,
      neg_add_cancel, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_left hpow hK₀.le).trans_eq (mul_inv_cancel₀ hK₀.ne')
  have hcc : cap ≤ 2 * cap := by linarith only [hc.1]
  refine (hBound hC₀ hw hδ hδ₁ hc.1 hcc le_rfl hc₁ hBext hAgree hLoss).trans ?_
  exact ENNReal.ofReal_le_ofReal (hSmall.trans
    (le_mul_of_one_le_left (Real.rpow_nonneg hU.le _) (by norm_num)))

/-- Internal (#100; H6). The same loss bound controls the perturbation and integrability
inputs to the positive-time box estimates. -/
theorem rough_restart_gronwall_controls_internal (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ}
    {B : ℝ → Torus2 → Conn} (hC₀ : 0 ≤ C₀) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hLoss : lossFactor S C₀ ϰ T B ≤ L) :
    gronwallPertLoss S C₀ T B 2 ≤ L ∧
      twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤ := by
  let F := fun r => curvature S (B r)
  have hM : gronwallPertLoss S C₀ T B 2 ≤ L :=
    (gronwallPertLoss_mono_k S C₀ T B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss)
  have hCurv : curvNorm S B F 0 T 2 ≤ gronwallPertLoss S C₀ T B 2 := by
    have hOne : 1 ≤ 1 + curvNorm S B F 0 T 2 := le_self_add
    calc
      _ ≤ 1 + curvNorm S B F 0 T 2 := le_add_self
      _ ≤ (1 + curvNorm S B F 0 T 2) ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right zero_le hOne
      _ ≤ _ := le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ F 0 T)
  exact ⟨hM, ne_top_of_le_ne_top hL
    ((twoFormL1LinfNorm_le_curvNorm S B F 0 T 2).trans (hCurv.trans hM))⟩

/-- Internal (#100; H6). The prepared incoming cutoffs have a common rough-start limit. -/
theorem IsPrepared.exists_ae_rough_restart_linear_limit_internal {S : YMHSetting n 𝔤 V}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {χ ρ : ℝ → ℝ}
    (hd : IsPrepared S ϰ cap z d) (hcap : (cap : ℝ) ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) :
    ∃ (U : Ω → ℝ → TestDual Conn) (Z : Ω → ℝ → TestDual V),
      ∀ᵐ sample ∂P, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) (U sample) (Z sample) := by
  obtain ⟨_, _, _, _, _, hGauge, _, _, hB, _, _, _, _, _, _, hq, _, hp⟩ := hd
  have hκ : 0 < kappaOf ϰ := by linarith only [hGauge.1.2.1]
  have hκ₁ : kappaOf ϰ < 1 := by linarith only [hGauge.1.1]
  have hEx : ∀ᵐ sample ∂P, ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) U Z := by
    filter_upwards [Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκ₁ hB.1.1 hcap
      hB hq hp hχ hρ] with sample h
    obtain ⟨a, b, A, H, hab, hRep, hA, hA₀, hH, hH₀, ha, hb⟩ := h
    exact ⟨A, H, hA, hA₀, hH, hH₀, a, b, (fun m =>
      ⟨(hab m).2.1, (hab m).2.2.2, (hab m).1, (hab m).2.2.1, hRep m⟩), ha, hb⟩
  classical
  let G (sample : Ω) := ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) U Z
  let fields (sample : Ω) : (ℝ → TestDual Conn) × (ℝ → TestDual V) :=
    if h : G sample then (h.choose, h.choose_spec.choose) else (0, 0)
  refine ⟨fun sample => (fields sample).1, fun sample => (fields sample).2, ?_⟩
  filter_upwards [hEx] with sample h
  have hG : G sample := h
  simpa only [fields, dite_eq_left hG] using h.choose_spec.choose_spec

/-- Internal (#100; H6). The incoming tested row uses only the positive kernel triangle. -/
private theorem roughRestart_covariantSpatialTestedRow_congr_internal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q q' : Kernel E} {T b : ℝ} (hbT : b ≤ T)
    (hEq : ∀ s y t x, 0 < s → s < t → t ≤ T → q s y t x = q' s y t x)
    (φ : Torus2 → E) : covariantSpatialTestedRow q b φ = covariantSpatialTestedRow q' b φ := by
  funext z
  by_cases hz : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)
  · simp only [covariantSpatialTestedRow, indicator_of_mem hz,
      hEq z.1 z.2 b _ hz.1.1 hz.1.2 hbT]
  · simp only [covariantSpatialTestedRow, indicator_of_notMem hz]

/-- Internal (#100; H6). Uniform cutoff limits agree at positive times when their
approximants represent the same fields there. -/
private theorem roughRestart_eqOn_of_represented_limits_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {F G : ℕ → ℝ → TestDual E}
    {u v : ℝ → TestDual E} (hF : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) F u atTop)
    (hG : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) G v atTop)
    (hEq : ∀ m, EqOn (F m) (G m) (Ioc 0 T)) : EqOn u v (Ioc 0 T) := by
  intro t ht
  apply LinearMap.ext
  intro φ
  have ht' := Ioc_subset_Icc_self ht
  exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hF φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hG φ).congr
      fun m => congrArg (fun a : TestDual E => a φ) (hEq m ht).symm)

/-- Internal (#100; H6). The prepared cutoff limit is the uncut tested response of
the prolonged kernels on the original noise space. The curvature lollipop uses the
terminal row on the original window, and Higgs tests include its zero endpoint. -/
theorem IsPrepared.exists_ae_rough_restart_tested_limits_internal {S : YMHSetting n 𝔤 V}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {χ ρ : ℝ → ℝ}
    {Bext : ℝ → Torus2 → Conn} (hd : IsPrepared S ϰ cap z d) (hcap : (cap : ℝ) ≤ 1 / 128)
    (hAgree : EqOn Bext d.B (Ioc 0 (cap : ℝ)))
    (hB : IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) :
    ∃ (q : Kernel Conn) (p : Kernel V) (U : Ω → ℝ → TestDual Conn) (Z : Ω → ℝ → TestDual V),
      IsCovHeatKernelCurv S S.bracket (2 * (cap : ℝ)) Bext q ∧
      IsCovHeatKernel (higgsAct S) (2 * (cap : ℝ)) Bext p ∧
      (∀ᵐ sample ∂P, IsLinearLimit ϰ cap χ ρ d.q d.p (W sample) (U sample) (Z sample)) ∧
      (∀ b ∈ Ioc (0 : ℝ) cap, ∀ τ, b < τ → τ ≤ 2 * (cap : ℝ) → ∀ x,
        ∀ F : Fin (Module.finrank ℝ Conn) → cylindricalIntervalClosure Conn,
          (∀ j, (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (fun s y => q s y τ x) j 0 b) →
          (fun ω => pairKernel (U ω b) (fun y => q b y τ x)) =ᵐ[P]
            hW.noiseConn.cylindricalVectorIntegral F) ∧
      (∀ b ∈ Icc (0 : ℝ) cap, ∀ (φ : testFunctions) (v : V),
        ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow p b ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (Z ω b φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) := by
  classical
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨q, p, hq, hp, _, _, hqEq, hpEq⟩ := hd.exists_rough_restart_kernels_internal hAgree hB
  obtain ⟨U, Z, hLimit⟩ := hd.exists_ae_rough_restart_linear_limit_internal hW hcap hχ hρ
  obtain ⟨_, _, _, _, _, hGauge, _, _, hI, _, _, _, _, _, _, hqd, _, hpd⟩ := hd
  have hκ : 0 < kappaOf ϰ := by linarith only [hGauge.1.2.1]
  have hκ₁ : kappaOf ϰ < 1 := by linarith only [hGauge.1.1]
  have hκ₂ : kappaOf ϰ ≤ 2 := by linarith only [hκ₁]
  have hT := hI.1.1
  have hT₁ := hcap.trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  have hFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hB.1.2.1
  obtain ⟨A, u, hAc, _, hAPath, hUL, hUTest⟩ :=
    hI.exists_continuousCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT hT₁ hqd hρ hχ hW.noiseConn
  obtain ⟨H, v, hHc, _, hHPath, hVL, hVTest⟩ :=
    hI.exists_higgsCutoffLimit_with_continuousOutgoingPairing hκ hκ₁ hT hT₁
      (le_rfl (a := (0 : ℝ))) (by simpa only [add_zero] using hpd) hρ hχ hW
  let I := Icc (0 : ℝ) (cap : ℝ)
  let Q := Ioc (0 : ℝ) (cap : ℝ) × Torus2
  let embed (z : Q) : I × Torus2 := (⟨z.1, Ioc_subset_Icc_self z.1.2⟩, z.2)
  have hEmbed : Continuous embed :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Q
  have hDense (m : ℕ) := (ae_ball_iff hDc).2 fun z (_ : z ∈ D) =>
    (hAPath m (embed z) z.1.2.1).and (hHPath m (embed z) z.1.2.1)
  have hResponse := Proofs.ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT hcap hI
    hqd hpd hχ hρ
  have hClassical := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hI hqd hpd
    hχ hρ hT hcap
  have hIdent : ∀ᵐ ω ∂P, EqOn (U ω) (u ω) (Ioc 0 (cap : ℝ)) ∧ EqOn (Z ω) (v ω) I := by
    filter_upwards [hLimit, hUL, hVL, ae_all_iff.2 hDense, hResponse, hClassical] with
      ω hLim hUL hVL hDense hResponse hClassical
    let L := cutoffLinearSum (cap : ℝ) χ ρ d.q d.p (W ω)
    have hEq (m : ℕ) (z : Q) :
        A m (embed z, ω) = (L m z.1 z.2).fst ∧ H m (embed z, ω) = (L m z.1 z.2).snd := by
      obtain ⟨_, _, _, _, hLA, hLH, _, _⟩ := hClassical m
      have hTime : Continuous (fun z : Q => ((z.1 : ℝ), z.2)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      have hMap (z : Q) : ((z.1 : ℝ), z.2) ∈ Ioc 0 (cap : ℝ) ×ˢ (univ : Set Torus2) :=
        ⟨z.1.2, mem_univ _⟩
      have hCA := continuousOn_torus_slab_of_lift
        (f := fun z : ℝ × Torus2 => (L m z.1 z.2).fst) hLA.1.continuousOn
      have hCH := continuousOn_torus_slab_of_lift
        (f := fun z : ℝ × Torus2 => (L m z.1 z.2).snd) hLH.1.continuousOn
      have hOn (z : Q) (hz : z ∈ D) :
          A m (embed z, ω) = (L m z.1 z.2).fst ∧ H m (embed z, ω) = (L m z.1 z.2).snd := by
        have heps : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
        obtain ⟨hA, hH⟩ := hDense m z hz
        obtain ⟨hRA, hRH⟩ := hResponse m z.1 z.1.2 z.2
        constructor
        · refine (Eq.trans hRA ?_).symm
          simpa only [pathwiseResponse, ite_eq_left z.1.2.1, embed, heps] using hA.limUnder_eq
        · refine (Eq.trans hRH ?_).symm
          simpa only [pathwiseResponse, ite_eq_left z.1.2.1, embed, heps] using hH.limUnder_eq
      exact ⟨congrFun (Continuous.ext_on hDd ((hAc m ω).comp hEmbed)
        (hCA.comp_continuous hTime hMap) (fun p hp => (hOn p hp).1)) z,
        congrFun (Continuous.ext_on hDd ((hHc m ω).comp hEmbed)
          (hCH.comp_continuous hTime hMap) (fun p hp => (hOn p hp).2)) z⟩
    obtain ⟨_, _, _, hZ₀, a, b, hRep, ha, hb⟩ := hLim
    refine ⟨roughRestart_eqOn_of_represented_limits_internal hκ hκ₂ ha hUL.2.2 ?_, ?_⟩
    · intro m t ht
      have ht' : t ∈ I := Ioc_subset_Icc_self ht
      dsimp only
      rw [dite_eq_left (show t ∈ Icc (0 : ℝ) cap from ht')]
      apply (hRep m).2.2.2.2 t ht |>.1.testDual_eq
      convert isRepresentedBy_torusContinuousTestDual
        (⟨fun x => A m ((⟨t, ht'⟩, x), ω),
          (hAc m ω).comp (continuous_const.prodMk continuous_id)⟩ : C(Torus2, Conn)) using 1
      exact funext fun x => ((hEq m (⟨t, ht⟩, x)).1).symm
    · have he := roughRestart_eqOn_of_represented_limits_internal hκ hκ₂ hb hVL.2.2.1
          (fun m t ht => by
            have ht' : t ∈ I := Ioc_subset_Icc_self ht
            simp only [dite_eq_left (show t ∈ Icc (0 : ℝ) cap from ht')]
            apply (hRep m).2.2.2.2 t ht |>.2.testDual_eq
            convert isRepresentedBy_torusContinuousTestDual
              (⟨fun x => H m ((⟨t, ht'⟩, x), ω),
                (hHc m ω).comp (continuous_const.prodMk continuous_id)⟩ : C(Torus2, V)) using 1
            exact funext fun x => ((hEq m (⟨t, ht⟩, x)).2).symm)
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht₀
      · exact hZ₀.trans hVL.1.symm
      · exact he ⟨ht₀, ht.2⟩
  refine ⟨q, p, U, Z, hq, hp, hLimit, ?_, ?_⟩
  · intro b hb τ hbτ hτ x F hF
    obtain ⟨_, Λ₀, _, _, _, _, hΛ₀, _, _, _, hTests, _⟩ :=
      hUTest (⟨b, hb.1.le⟩ : ℝ≥0) (NNReal.coe_pos.1 hb.1) hb.2
    let G (y : Torus2) := q b y τ x
    have hG : ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      rw [← contDiffOn_univ]
      exact hq.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk contDiff_const))).contDiffOn (fun _ _ => ⟨hb.1, hbτ, hτ⟩)
    have hRows (j : Fin (Module.finrank ℝ Conn)) :
        (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          spatialTestedRow d.q b (fun y => (G y).adjoint (stdOrthonormalBasis ℝ Conn j)) := by
      change _ =ᵐ[volume] covariantSpatialTestedRow d.q b _
      rw [← roughRestart_covariantSpatialTestedRow_congr_internal hb.2 hqEq]
      exact (hF j).trans (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S hFlow hq
        hbτ hτ x j).symm
    have hPair := hW.noiseConn.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hG
      hΛ₀ hTests F hRows
    filter_upwards [hPair, hIdent] with ω hPair hId
    rw [hId.1 hb]
    exact hPair
  · intro b hb φ v₀
    obtain ⟨J, hJ, hTest⟩ := hVTest b hb φ v₀
    refine ⟨J, ?_, ?_⟩
    · rwa [roughRestart_covariantSpatialTestedRow_congr_internal hb.2 hpEq]
    · filter_upwards [hIdent, hTest] with ω hId hTest
      exact (congrArg (fun a : TestDual V => inner ℝ v₀ (a φ)) (hId.2 hb)).trans hTest

/-- Internal (#100; H6). Fixing the lag and position in a continuous box gives a
continuous function of the base time. -/
private theorem roughRestart_continuousOn_box_slice_internal {E : Type*} [TopologicalSpace E]
    {a b R : ℝ} (hR : 0 < R) (x : Torus2) {f : ℝ → ℝ → Torus2 → E}
    (hf : Continuous fun p : (Icc a b × Icc R (2 * R)) × Torus2 => f p.1.1 p.1.2 p.2) :
    ContinuousOn (fun t => f t (2 * R) x) (Icc a b) := by
  let r : Icc R (2 * R) := ⟨2 * R, by constructor <;> linarith⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.comp ((continuous_id.prodMk (continuous_const (y := r))).prodMk
    (continuous_const (y := x)))

/-- Internal (#100; H6). The positive-time integral formula passes to the initial
trace through a smooth source slice that stays away from the diagonal. -/
private theorem roughRestart_eq_pairKernel_of_integrals_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {κ b r cap T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hb : 0 < b)
    (hr : 0 < r) (hrcap : r ≤ cap) (hbT : b + r ≤ T)
    {K : Proofs.OperatorKernel E} (hK : Proofs.IsPositiveGapSmooth K T)
    {W : ℝ → TestDual E} (hW : IsContNegHolderOn (-κ) (Icc 0 cap) W)
    {v : ℝ → Torus2 → E} {x : Torus2} {z : E}
    (hRep : ∀ s ∈ Ioc 0 cap, IsRepresentedBy (W s) (v s))
    (hv : ∀ s ∈ Ioc 0 cap, Continuous (v s))
    (hEq : ∀ s ∈ Ioo 0 r, z = ∫ y, K (b + s) y (b + r) x (v s y)) :
    z = pairKernel (W 0) (fun y => K b y (b + r) x) := by
  let δ := min b r / 2
  have hδ : 0 < δ := half_pos (lt_min hb hr)
  have hδr : δ < r := (half_lt_self (lt_min hb hr)).trans_le (min_le_right _ _)
  have hδb : δ < b := (half_lt_self (lt_min hb hr)).trans_le (min_le_left _ _)
  let e (s : ℝ) := δ * (1 - s)
  let W' (s : ℝ) := W (e s)
  let K' (s : ℝ) (y : Torus2) (_ : ℝ) (x : Torus2) := K (b + e s) y (b + r) x
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have hMaps : MapsTo e (Icc 0 1) (Icc 0 cap) := by
    intro s hs
    have h0 : 0 ≤ e s := mul_nonneg hδ.le (sub_nonneg.mpr hs.2)
    have h1 : e s ≤ δ := by dsimp only [e]; nlinarith [hs.1]
    exact ⟨h0, h1.trans (hδr.le.trans hrcap)⟩
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) W' :=
    ⟨fun s hs => hW.1 _ (hMaps hs), fun s hs =>
      (hW.2 _ (hMaps hs)).comp (hec.continuousWithinAt.tendsto_nhdsWithin hMaps)⟩
  have hK' : Proofs.IsPositiveGapSmooth K' (1 + 1) := by
    let Q := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)
    let L (p : Q) : Q := (b + e p.1, p.2.1, b + r, p.2.2.2)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
      (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    refine hK.comp hL.contDiffOn ?_
    intro p hp
    rcases hp with ⟨h0, h1, h2⟩
    have hp₂ : p.1 < 2 := by linarith only [h1, h2]
    change 0 < b + e p.1 ∧ b + e p.1 < b + r ∧ b + r ≤ T
    refine ⟨?_, ?_, hbT⟩
    · dsimp only [e]; nlinarith [mul_lt_mul_of_pos_left hp₂ hδ]
    · dsimp only [e]; nlinarith [mul_pos hδ h0]
  let f (s : ℝ) := pairKernel (W' s) (fun y => K' s y (s + 1) x)
  have hf : ContinuousOn f (Icc (1 / 2) 1) := by
    have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    have hhalf₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hLag : 2 * (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ'
      hhalf hhalf₁ hhalf hLag hK' hW'
    simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num] using
      roughRestart_continuousOn_box_slice_internal hhalf x
        (f := fun s t x => pairKernel (W' s) (fun y => K' s y (s + t) x)) hBox
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim := (hf 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
  have hEnd : f 1 = pairKernel (W 0) (fun y => K b y (b + r) x) := by simp [f, K', W', e]
  rw [hEnd] at hlim
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
  have hs' : e s ∈ Ioo 0 r := by
    refine ⟨mul_pos hδ (sub_pos.mpr hs.2), ?_⟩
    dsimp only [e]
    nlinarith [mul_pos hδ ((by norm_num : (0 : ℝ) < 1 / 2).trans hs.1)]
  have hsc : e s ∈ Ioc 0 cap := ⟨hs'.1, hs'.2.le.trans hrcap⟩
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSlice : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => K (b + e s) (torusProj y) (b + r) (torusProj ξ)) :=
    hK.comp_contDiff (contDiff_const.prodMk
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨add_pos hb hs'.1, add_lt_add_of_le_of_lt le_rfl hs'.2, hbT⟩)
  exact (hEq _ hs').trans (pairKernel_eq_integral_of_isRepresentedBy
    (K := fun y => K (b + e s) y (b + r) (torusProj ξ)) (hRep _ hsc) (hv _ hsc) hSlice).symm

/-- Internal (#100; H6). The outgoing Higgs propagation and its derivatives are
computed with the prolonged kernel at the positive restart time. -/
theorem rough_restart_higgs_propagation_internal (S : YMHSetting n 𝔤 V)
    {κ b cap T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hb : 0 < b)
    (hc : 0 < cap) (hc₁ : cap ≤ 1) (hbT : b + cap ≤ T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u : TestDual V} (hu : u ∈ negHolderSpace (-κ)) :
    let B' (s : ℝ) := B (b + s)
    let D (s : ℝ) (i : Fin 2) := covD (higgsAct S) (B' s) i
    let v (s : ℝ) (x : Torus2) := pairKernel u (fun y => p b y (b + s) x)
    ∃ w, IsCovHeatPropagation (higgsAct S) κ cap B' u w ∧ EqOn w v (Ioc 0 cap) ∧
      covHolderNorm (higgsAct S) κ (-κ) cap B' u = covHolderNormOf D (-κ) cap v ∧
      ∀ s ∈ Ioc 0 cap, ∀ i x,
        D s i (v s) x =
          pairKernel u (fun y => higgsTerminalGradientKernel S B p i b y (b + s) x) := by
  intro B' D v
  have hB' : IsYMFlowOn S (Icc 0 cap) B' :=
    (hB.comp_const_add b).mono fun s hs =>
      ⟨add_pos_of_pos_of_nonneg hb hs.1, (add_le_add le_rfl hs.2).trans hbT⟩
  obtain ⟨A₀, _, hI⟩ := hB'.exists_isInitialClassFlow_of_Icc hκ hc hc₁
  obtain ⟨A, hA, _, hRepA⟩ := hI.1.2.2
  obtain ⟨⟨w, hw⟩, hUnique⟩ := existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ'
    hc hI.1.2.1 ⟨A, hA, hRepA⟩ hI.2.1 hI.2.2 hu
  have hp' : IsCovHeatKernel (higgsAct S) cap B' (fun s y r x => p (b + s) y (b + r) x) :=
    IsFundamentalSolOn.mono_horizon (show cap ≤ T - b by linarith)
      (IsFundamentalSolOn.comp_const_add hb.le hp)
  obtain ⟨W, hW, hW₀, hRep⟩ := hw.2.1
  have hwc (s : ℝ) (hs : s ∈ Ioc 0 cap) : Continuous (w s) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hw.1.1 hs).continuous
  have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
  have hEq : EqOn w v (Ioc 0 cap) := by
    intro s hs
    funext x
    have heq := roughRestart_eq_pairKernel_of_integrals_internal hκ hκ₁ hb hs.1 hs.2
      ((add_le_add le_rfl hs.2).trans hbT) hp.1 hW hRep hwc
      (fun r hr => (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hI.1.2.1
        hw hp' hr.1 hr.2 hs.2 x).symm)
    simpa only [hW₀, v] using heq
  refine ⟨w, hw, hEq, ?_, ?_⟩
  · have hNorm : covHolderNorm (higgsAct S) κ (-κ) cap B' u =
        covHolderNormOf D (-κ) cap w := by
      unfold covHolderNorm
      exact le_antisymm (iInf_le_of_le w (iInf_le _ hw))
        (le_iInf fun w' => le_iInf fun hw' =>
          (covHolderNormOf_congr_Ioc _ _ _ (hUnique w w' hw hw')).le)
    exact hNorm.trans (covHolderNormOf_congr_Ioc _ _ _ hEq)
  · intro s hs i x
    rw [← hEq hs]
    have hSmooth := contDiffOn_higgsTerminalGradientKernel S
      (hb.trans_le (show b ≤ T by linarith)) hB hp i
    have heq := roughRestart_eq_pairKernel_of_integrals_internal hκ hκ₁ hb hs.1 hs.2
      ((add_le_add le_rfl hs.2).trans hbT) hSmooth hW hRep hwc
      (fun r hr => covariantDerivativeWord_isCovHeatPropagation_eq_integral S hI.1.2.1
        hw hp' hr.1 hr.2 hs.2 [i] x)
    change covD (higgsAct S) (B' s) i (w s) x = _
    simpa only [hW₀, covariantDerivativeWord] using heq

/-- Internal (#100; H6). A continuous random field has a measurable supremum over
a second-countable parameter space when each of its fixed evaluations is measurable. -/
theorem roughRestart_aemeasurable_iSup_internal
    {Ω A : Type*} [MeasurableSpace Ω] [TopologicalSpace A] [SecondCountableTopology A]
    {P : Measure Ω} {F : A → Ω → ℝ≥0∞} (hm : ∀ a, AEMeasurable (F a) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun a => F a ω)) : AEMeasurable (fun ω => ⨆ a, F a ω) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have : Countable D := hDc.to_subtype
  refine (AEMeasurable.iSup (fun d : D => hm d)).congr ?_
  filter_upwards [hc] with ω hω
  apply le_antisymm
  · exact iSup_le fun d : D => le_iSup (fun a => F a ω) d
  · apply iSup_le
    have hClosed : IsClosed {a : A | F a ω ≤ ⨆ d : D, F d ω} := isClosed_le hω continuous_const
    have hSub : D ⊆ {a : A | F a ω ≤ ⨆ d : D, F d ω} :=
      fun a ha => le_iSup (fun d : D => F d ω) ⟨a, ha⟩
    have hAll := closure_minimal hSub hClosed
    rw [hDd.closure_eq] at hAll
    exact fun a => hAll (mem_univ a)

/-- Internal (#100; H6). Positive-start boxes exhaust the two time parameters. -/
private theorem roughRestart_aemeasurable_boxSup_internal
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [SecondCountableTopology X]
    {P : Measure Ω} {T H : ℝ} (hT : 0 < T) (hH : 0 < H)
    {F : ℝ → ℝ → X → Ω → ℝ≥0∞}
    (hm : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, AEMeasurable (F b s x) P)
    (hc : ∀ i j : ℕ, ∀ᵐ ω ∂P,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × X =>
        F p.1.1 p.1.2 p.2 ω)) :
    AEMeasurable (fun ω => ⨆ b ∈ Ioc 0 T, ⨆ s ∈ Ioc 0 H, ⨆ x, F b s x ω) P := by
  let A (i : ℕ) := Icc (cylindricalDyadicRadius T i) T
  let B (j : ℕ) := Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)
  have ha (i : ℕ) : A i ⊆ Ioc 0 T :=
    fun _ hb => ⟨(cylindricalDyadicRadius_pos hT i).trans_le hb.1, hb.2⟩
  have hb (j : ℕ) : B j ⊆ Ioc 0 H :=
    fun _ hs => ⟨(cylindricalDyadicRadius_pos hH j).trans_le hs.1,
      hs.2.trans (two_mul_cylindricalDyadicRadius_le hH j)⟩
  have hcover {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : u ∈ Ioc 0 R) :
      ∃ i, u ∈ Icc (cylindricalDyadicRadius R i) (2 * cylindricalDyadicRadius R i) := by
    have hpair : (u, u) ∈ ⋃ i, cylindricalDyadicBand R R i := by
      rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hR R]
      exact ⟨hu, Ioc_subset_Icc_self hu⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpair
    exact ⟨i, hi.1⟩
  have hBand (i j : ℕ) : AEMeasurable (fun ω => ⨆ p : (A i × B j) × X, F p.1.1 p.1.2 p.2 ω) P :=
    roughRestart_aemeasurable_iSup_internal
      (fun p => hm p.1.1 (ha i p.1.1.2) p.1.2 (hb j p.1.2.2) p.2) (hc i j)
  refine (AEMeasurable.iSup fun i => AEMeasurable.iSup fun j => hBand i j).congr ?_
  filter_upwards with ω
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun p : (A i × B j) × X => ?_
    exact le_iSup₂_of_le (p.1.1 : ℝ) (ha i p.1.1.2)
      (le_iSup₂_of_le (p.1.2 : ℝ) (hb j p.1.2.2) (le_iSup (fun x => F p.1.1 p.1.2 x ω) p.2))
  · refine iSup₂_le fun b hb => iSup₂_le fun s hs => iSup_le fun x => ?_
    obtain ⟨i, hi⟩ := hcover hT hb
    obtain ⟨j, hj⟩ := hcover hH hs
    let p : (A i × B j) × X := ((⟨b, hi.1, hb.2⟩, ⟨s, hj⟩), x)
    exact le_iSup₂_of_le i j (le_iSup (fun p : (A i × B j) × X => F p.1.1 p.1.2 p.2 ω) p)

/-- Internal (#100; H6). Point measurability and continuity on positive-start boxes
give measurability of the full running covariant norm. -/
private theorem roughRestart_aemeasurable_normOf_internal
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {T H κ : ℝ} (hT : 0 < T) (hH : 0 < H) (hκ : 0 < κ)
    {v : Ω → ℝ → ℝ → Torus2 → E}
    (D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E)
    (hv : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, AEMeasurable (fun ω => v ω b s x) P)
    (hD : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ i x,
      AEMeasurable (fun ω => D b s i (v ω b s) x) P)
    (hvCont : ∀ i j : ℕ, ∀ᵐ ω ∂P,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        v ω p.1.1 p.1.2 p.2))
    (hDCont : ∀ i j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin 2,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        D p.1.1 p.1.2 k (v ω p.1.1 p.1.2) p.2)) :
    AEMeasurable (fun ω => ⨆ b ∈ Ioc 0 T, covHolderNormOf (D b) (-κ) H (v ω b)) P := by
  let w (a s : ℝ) := min (s ^ a) 1
  have hwPos (a s : ℝ) (hs : s ∈ Ioc 0 H) : 0 ≤ w a s :=
    le_min (Real.rpow_nonneg hs.1.le _) zero_le_one
  have hwCont (a : ℝ) (ha : 0 ≤ a) : Continuous (w a) :=
    (Real.continuous_rpow_const ha).min continuous_const
  let F₀ (b s : ℝ) (x : Torus2) (ω : Ω) := ENNReal.ofReal (w (κ / 2) s * ‖v ω b s x‖)
  let F₁ (b s : ℝ) (x : Torus2 × Torus2) (ω : Ω) :=
    ENNReal.ofReal (w ((κ + 1) / 2) s * (‖D b s 0 (v ω b s) x.1‖ + ‖D b s 1 (v ω b s) x.2‖))
  have h₀ := roughRestart_aemeasurable_boxSup_internal hT hH (F := F₀)
    (fun b hb s hs x => (aemeasurable_const.mul (hv b hb s hs x).norm).ennreal_ofReal)
    (fun i j => (hvCont i j).mono fun ω hω =>
      ENNReal.continuous_ofReal.comp (((hwCont _ (by positivity)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul hω.norm))
  have h₁ := roughRestart_aemeasurable_boxSup_internal hT hH (F := F₁)
    (fun b hb s hs x => (aemeasurable_const.mul
      ((hD b hb s hs 0 x.1).norm.add (hD b hb s hs 1 x.2).norm)).ennreal_ofReal)
    (fun i j => (hDCont i j).mono fun ω hω => by
      let L := Icc (cylindricalDyadicRadius T i) T ×
        Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)
      have hπ₁ : Continuous (fun p : L × (Torus2 × Torus2) => (p.1, p.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hπ₂ : Continuous (fun p : L × (Torus2 × Torus2) => (p.1, p.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hLeft := ((hω 0).comp hπ₁).norm
      have hRight := ((hω 1).comp hπ₂).norm
      exact ENNReal.continuous_ofReal.comp (((hwCont _ (by positivity)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
          (hLeft.add hRight)))
  refine (h₀.sup h₁).congr ?_
  filter_upwards with ω
  unfold covHolderNormOf
  simp only [neg_neg, iSup_sup_eq]
  apply congrArg₂ (· ⊔ ·)
  · refine iSup_congr fun b => iSup_congr fun hb => iSup_congr fun s => iSup_congr fun hs => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    dsimp only [F₀]
    rw [ENNReal.ofReal_mul (hwPos _ _ hs), ofReal_norm]
  · refine iSup_congr fun b => iSup_congr fun hb => iSup_congr fun s => iSup_congr fun hs => ?_
    rw [Fin.sum_univ_two, ENNReal.iSup_add, iSup_prod, ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    rw [ENNReal.add_iSup, ENNReal.mul_iSup]
    refine iSup_congr fun y => ?_
    dsimp only [F₁]
    rw [ENNReal.ofReal_mul (hwPos _ _ hs), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm, ofReal_norm]

/-- Internal (#100; H6). The frozen pairing is a finite sum of measurable evaluations. -/
theorem roughRestart_aemeasurable_pairKernel_internal {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {u : Ω → TestDual E}
    (hu : ∀ (φ : testFunctions) (v : E), AEMeasurable (fun ω => inner ℝ v (u ω φ)) P)
    (K : Torus2 → E →L[ℝ] E) : AEMeasurable (fun ω => pairKernel (u ω) K) P := by
  classical
  simp only [pairKernel]
  refine Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => ?_
  by_cases h : (fun y => inner ℝ (stdOrthonormalBasis ℝ E j)
      (K y (stdOrthonormalBasis ℝ E i))) ∈ testFunctions
  · simp only [dite_eq_left h]
    have hm := (hu ⟨_, h⟩ (stdOrthonormalBasis ℝ E i)).smul_const (stdOrthonormalBasis ℝ E j)
    exact hm.congr (Eventually.of_forall fun ω =>
      congrArg (fun c : ℝ => c • stdOrthonormalBasis ℝ E j) (real_inner_comm _ _))
  · simp only [dite_eq_right h, zero_smul]
    exact aemeasurable_const

/-- Internal (#100; H6). The running Higgs norm is almost everywhere measurable
for the actual rough-start tested response, including its first covariant derivative. -/
theorem rough_restart_higgs_test_aemeasurable_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϰ cap t : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (ht : t ∈ Ioc 0 cap) (hcap : cap ≤ 1) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Ioc 0 (2 * cap)) B) {p : Kernel V}
    (hp : IsCovHeatKernel (higgsAct S) (2 * cap) B p) {Z : Ω → ℝ → TestDual V}
    (hZ : ∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) (Z ω))
    (hTest : ∀ b ∈ Ioc 0 cap, ∀ (φ : testFunctions) (v : V),
      AEMeasurable (fun ω => inner ℝ v (Z ω b φ)) P) :
    AEMeasurable (fun ω => linearHiggsTest S ϰ cap t B (Z ω)) P := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hc : 0 < cap := ht.1.trans_le ht.2
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hU : t + cap ≤ 2 * cap := by linarith only [ht.2]
  have hFlow := hB.mono (Ioc_subset_Ioc_right hU)
  have hp' := IsFundamentalSolOn.mono_horizon hU hp
  let v (ω : Ω) (b s : ℝ) (x : Torus2) := pairKernel (Z ω b) (fun y => p b y (b + s) x)
  let D (b s : ℝ) (i : Fin 2) := covD (higgsAct S) (B (b + s)) i
  let g (ω : Ω) (b s : ℝ) (i : Fin 2) (x : Torus2) :=
    pairKernel (Z ω b) (fun y => higgsTerminalGradientKernel S B p i b y (b + s) x)
  have hZ' : ∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 t) (Z ω) := by
    filter_upwards [hZ] with ω hω
    have hs : Icc (0 : ℝ) t ⊆ Icc 0 cap := Icc_subset_Icc_right ht.2
    exact ⟨fun b hb => hω.1 b (hs hb), fun b hb =>
      (hω.2 b (hs hb)).mono_left (nhdsWithin_mono _ hs)⟩
  have hIdent : ∀ᵐ ω ∂P, ∀ b ∈ Ioc 0 t,
      covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) cap (fun s => B (b + s)) (Z ω b) =
        covHolderNormOf (D b) (-kappaOf ϰ) cap (v ω b) ∧
      ∀ s ∈ Ioc 0 cap, ∀ i x, D b s i (v ω b s) x = g ω b s i x := by
    filter_upwards [hZ] with ω hω b hb
    obtain ⟨_, _, _, hNorm, hGrad⟩ := rough_restart_higgs_propagation_internal S hκ hκ'
      hb.1 hc hcap ((add_le_add hb.2 le_rfl).trans hU) hB hp
      (hω.1 b (Ioc_subset_Icc_self (Ioc_subset_Ioc_right ht.2 hb)))
    exact ⟨hNorm, hGrad⟩
  have hVal (b : ℝ) (hb : b ∈ Ioc 0 t) (s : ℝ) (_hs : s ∈ Ioc 0 cap) (x : Torus2) :
      AEMeasurable (fun ω => v ω b s x) P :=
    roughRestart_aemeasurable_pairKernel_internal (hTest b (Ioc_subset_Ioc_right ht.2 hb)) _
  have hGrad (b : ℝ) (hb : b ∈ Ioc 0 t) (s : ℝ) (hs : s ∈ Ioc 0 cap) (i : Fin 2) (x : Torus2) :
      AEMeasurable (fun ω => D b s i (v ω b s) x) P := by
    have hg : AEMeasurable (fun ω => g ω b s i x) P :=
      roughRestart_aemeasurable_pairKernel_internal (hTest b (Ioc_subset_Ioc_right ht.2 hb)) _
    exact hg.congr (hIdent.mono fun ω hω => ((hω b hb).2 s hs i x).symm)
  have ha (i : ℕ) : cylindricalDyadicRadius t i ≤ t := by
    linarith only [cylindricalDyadicRadius_pos ht.1 i, two_mul_cylindricalDyadicRadius_le ht.1 i]
  have hm := roughRestart_aemeasurable_normOf_internal ht.1 hc hκ D hVal hGrad
    (fun i j => hZ'.mono fun ω hω => continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁
      (cylindricalDyadicRadius_pos ht.1 i) (ha i) (cylindricalDyadicRadius_pos hc j)
      (two_mul_cylindricalDyadicRadius_le hc j) hp'.1 hω) ?_
  · refine hm.congr ?_
    filter_upwards [hIdent] with ω hω
    exact iSup_congr fun b => iSup_congr fun hb => (hω b hb).1.symm
  · intro i j
    filter_upwards [hZ', hIdent] with ω hω hId k
    have hGradSmooth := contDiffOn_higgsTerminalGradientKernel S (add_pos ht.1 hc) hFlow hp' k
    have hCont := continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁
      (cylindricalDyadicRadius_pos ht.1 i) (ha i) (cylindricalDyadicRadius_pos hc j)
      (two_mul_cylindricalDyadicRadius_le hc j) hGradSmooth hω
    refine hCont.congr fun z => ?_
    exact ((hId z.1.1 ⟨(cylindricalDyadicRadius_pos ht.1 i).trans_le z.1.1.2.1, z.1.1.2.2⟩).2
      z.1.2 ⟨(cylindricalDyadicRadius_pos hc j).trans_le z.1.2.2.1,
        z.1.2.2.2.trans (two_mul_cylindricalDyadicRadius_le hc j)⟩ k z.2).symm

/-- Internal (#100; H6). The covariant derivative at a fixed point is a limit
of measurable spatial difference quotients on the torus. -/
private theorem roughRestart_aemeasurable_covDOneForm_internal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → Torus2 → Conn}
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace Conn] [BorelSpace Conn]
    (hm : ∀ x, AEMeasurable (fun ω => v ω x) P)
    (hs : ∀ᵐ ω ∂P, ContDiff ℝ 1 (v ω ∘ torusProj))
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → Conn) (i : Fin 2) (x : Torus2) :
    AEMeasurable (fun ω => covDOneForm act A i (v ω) x) P := by
  let proj (j : Fin 2) : Conn →L[ℝ] 𝔤 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hm' (j : Fin 2) (z : Torus2) : AEMeasurable (fun ω => v ω z j) P :=
    (proj j).continuous.measurable.comp_aemeasurable (hm z)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let y (a : ℝ) := torusProj (ξ + a • Pi.single i (1 : ℝ))
  have hy₀ : y 0 = torusProj ξ := by simp [y]
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show 0 < r k by dsimp [r]; positivity⟩
  unfold covDOneForm
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).measurable.comp_aemeasurable
  apply AEMeasurable.of_eval
  intro j
  have hPartial : AEMeasurable (fun ω => torusPartial i (fun z => v ω z j) (torusProj ξ)) P := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun k ω =>
      (r k)⁻¹ • (v ω (y (r k)) j - v ω (torusProj ξ) j))
      (fun k => aemeasurable_const.smul ((hm' j (y (r k))).sub (hm' j (torusProj ξ)))) ?_
    filter_upwards [hs] with ω hω
    have hSmooth : ContDiff ℝ 1 ((fun z => v ω z j) ∘ torusProj) := (proj j).contDiff.comp hω
    have hDiff := hSmooth.differentiable (by simp) ξ
    have hLine : HasDerivAt (fun a : ℝ => ξ + a • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa only [id, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add ξ
    have hDeriv : HasFDerivAt ((fun z => v ω z j) ∘ torusProj)
        (fderiv ℝ ((fun z => v ω z j) ∘ torusProj) ξ) (ξ + (0 : ℝ) • Pi.single i 1) := by
      simpa only [zero_smul, add_zero] using hDiff.hasFDerivAt
    have h := hDeriv.comp_hasDerivAt 0 hLine
    have hLim := h.tendsto_slope_zero_right.comp hr
    rw [torusPartial_torusProj hDiff]
    simpa only [y, slope, Function.comp_def, vsub_eq_sub, sub_zero, zero_smul, add_zero,
      zero_add] using hLim
  exact hPartial.add ((act (A (torusProj ξ) i)).toContinuousLinearMap.continuous.measurable
    |>.comp_aemeasurable (hm' j (torusProj ξ)))

/-- Internal (#100; H6). A positive base-time box can be shifted to a background
which is smooth at its new time zero. -/
private theorem roughRestart_continuous_conn_gradient_internal (S : YMHSetting n 𝔤 V)
    {κ H T a R : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hH : 0 < H) (hH₁ : H ≤ 1)
    (ha : 0 < a) (haT : a ≤ T) (hR : 0 < R) (h2R : 2 * R ≤ H)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 (T + H)) B)
    {q : Kernel Conn} (hq : IsCovHeatKernelCurv S S.bracket (T + H) B q)
    {u : ℝ → TestDual Conn} (hu : IsContNegHolderOn (-κ) (Icc 0 T) u) (i : Fin 2) :
    Continuous fun p : (Icc a T × Icc R (2 * R)) × Torus2 =>
      covDOneForm S.bracket (B (p.1.1 + p.1.2)) i
        (fun x => pairKernel (u p.1.1) (fun y => q p.1.1 y (p.1.1 + p.1.2) x)) p.2 := by
  let e := a / 2
  have he : 0 < e := half_pos ha
  have he' : 0 < a - e := sub_pos.mpr (half_lt_self ha)
  have hLen : T - e + H = T + H - e := by ring
  let B' (s : ℝ) := B (e + s)
  let q' (s : ℝ) (y : Torus2) (r : ℝ) (x : Torus2) := q (e + s) y (e + r) x
  have hB' : IsYMFlowOn S (Icc 0 (T - e + H)) B' := by
    apply (hB.comp_const_add e).mono
    exact fun s hs => ⟨add_pos_of_pos_of_nonneg he hs.1, by linarith only [hs.2]⟩
  have hq' : IsCovHeatKernelCurv S S.bracket (T - e + H) B' q' := by
    rw [hLen]
    exact IsCovHeatKernelCurv.comp_const_add S S.bracket he.le hq
  have hs : MapsTo (fun s : ℝ => e + s) (Icc 0 (T - e)) (Icc 0 T) :=
    fun _ hs => ⟨add_nonneg he.le hs.1, by linarith only [hs.2]⟩
  have hu' : IsContNegHolderOn (-κ) (Icc 0 (T - e)) (fun s => u (e + s)) :=
    ⟨fun s hs' => hu.1 _ (hs hs'), fun s hs' => (hu.2 _ (hs hs')).comp
      ((continuous_const.add continuous_id).continuousWithinAt.tendsto_nhdsWithin hs)⟩
  have hCont := continuous_covDOneForm_pairKernel_lollipopOutgoing hκ hκ' hH hH₁
    he' (sub_le_sub_right haT e) hR h2R hB' hq' hu' i
  let f (p : (Icc a T × Icc R (2 * R)) × Torus2) :
      (Icc (a - e) (T - e) × Icc R (2 * R)) × Torus2 :=
    ((⟨p.1.1 - e, sub_le_sub_right p.1.1.2.1 e, sub_le_sub_right p.1.1.2.2 e⟩, p.1.2), p.2)
  have hf : Continuous f := by
    apply Continuous.prodMk _ continuous_snd
    have hf₁ : Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 => (p.1.1 : ℝ) - e) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const
    exact (hf₁.subtype_mk _).prodMk (continuous_snd.comp continuous_fst)
  refine (hCont.comp hf).congr fun p => ?_
  have heq (s : ℝ) : e + (s - e) = s := by ring
  have heq' (s r : ℝ) : e + (s - e + r) = s + r := by ring
  simp only [Function.comp_def, f, B', q', heq, heq']

/-- Internal (#100; H6). The running connection norm is almost everywhere measurable
on the rough continuation, by the value and derivative on each positive-start box. -/
theorem rough_restart_conn_test_aemeasurable_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϰ cap t : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (ht : t ∈ Ioc 0 cap) (hcap : cap ≤ 1) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Ioc 0 (2 * cap)) B) {q : Kernel Conn}
    (hq : IsCovHeatKernelCurv S S.bracket (2 * cap) B q) {U : Ω → ℝ → TestDual Conn}
    (hU : ∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) (U ω))
    (hPair : ∀ b ∈ Ioc 0 cap, ∀ s ∈ Ioc 0 cap, ∀ x : Torus2,
      letI : MeasurableSpace Conn := borel Conn
      AEMeasurable (fun ω => pairKernel (U ω b) (fun y => q b y (b + s) x)) P) :
    AEMeasurable (fun ω => linearConnTest S ϰ cap t B (U ω)) P := by
  let : MeasurableSpace 𝔤 := borel 𝔤
  let : BorelSpace 𝔤 := ⟨rfl⟩
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  have hc : 0 < cap := ht.1.trans_le ht.2
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hLe : t + cap ≤ 2 * cap := by linarith only [ht.2]
  have hFlow := hB.mono (Ioc_subset_Ioc_right hLe)
  have hq' := IsCovHeatKernelCurv.mono_horizon S S.bracket hLe hq
  let v (ω : Ω) (b s : ℝ) (x : Torus2) := pairKernel (U ω b) (fun y => q b y (b + s) x)
  let D (b s : ℝ) (i : Fin 2) := covDOneForm S.bracket (B (b + s)) i
  have hU' : ∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 t) (U ω) := by
    filter_upwards [hU] with ω hω
    have hs : Icc (0 : ℝ) t ⊆ Icc 0 cap := Icc_subset_Icc_right ht.2
    exact ⟨fun b hb => hω.1 b (hs hb), fun b hb =>
      (hω.2 b (hs hb)).mono_left (nhdsWithin_mono _ hs)⟩
  have hShift (b : ℝ) (hb : b ∈ Ioc 0 t) : IsYMFlowOn S (Icc 0 cap) (fun s => B (b + s)) :=
    (hFlow.comp_const_add b).mono fun s hs => ⟨add_pos_of_pos_of_nonneg hb.1 hs.1,
      add_le_add hb.2 hs.2⟩
  have hGrad (b : ℝ) (hb : b ∈ Ioc 0 t) (s : ℝ) (hs : s ∈ Ioc 0 cap) (i : Fin 2) (x : Torus2) :
      AEMeasurable (fun ω => D b s i (v ω b s) x) P := by
    apply roughRestart_aemeasurable_covDOneForm_internal
      (hPair b (Ioc_subset_Ioc_right ht.2 hb) s hs)
    filter_upwards [hU'] with ω hω
    obtain ⟨w, hw⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hc hcap
      (hShift b hb) (hω.1 b (Ioc_subset_Icc_self hb))).1
    have hEq : w s = v ω b s := funext (lollipop_propagation_eq_pairKernel (hShift b hb) hq'
      hb.1 (add_le_add hb.2 le_rfl) hκ (hκ₁.le.trans (by norm_num)) hw hs)
    change ContDiff ℝ 1 (v ω b s ∘ torusProj)
    rw [← hEq]
    exact (contDiff_torusLift_slice hw.1.1 hs).of_le (by simp)
  have ha (i : ℕ) : cylindricalDyadicRadius t i ≤ t := by
    linarith only [cylindricalDyadicRadius_pos ht.1 i, two_mul_cylindricalDyadicRadius_le ht.1 i]
  have hm := roughRestart_aemeasurable_normOf_internal ht.1 hc hκ D
    (fun b hb => hPair b (Ioc_subset_Ioc_right ht.2 hb)) hGrad
    (fun i j => hU'.mono fun ω hω => continuousOn_pairKernel_lollipopOutgoing hκ hκ₁
      (cylindricalDyadicRadius_pos ht.1 i) (ha i) (cylindricalDyadicRadius_pos hc j)
      (two_mul_cylindricalDyadicRadius_le hc j) hq' hω)
    (fun i j => hU'.mono fun ω hω k => roughRestart_continuous_conn_gradient_internal S hκ hκ'
      hc hcap (cylindricalDyadicRadius_pos ht.1 i) (ha i) (cylindricalDyadicRadius_pos hc j)
      (two_mul_cylindricalDyadicRadius_le hc j) hFlow hq' hω k)
  refine hm.congr ?_
  filter_upwards [hU'] with ω hω
  exact iSup_congr fun b => iSup_congr fun hb => (covHolderNormCurv_eq_of_lollipop_pairKernel
    (hShift b hb) hq' hb.1 (add_le_add hb.2 le_rfl) hκ hκ' hc hcap
    (hω.1 b (Ioc_subset_Icc_self hb))).symm

/-- Internal (#100; H6). The scalar derivative coefficient on a translated slab
is bounded by the square root of the full-horizon perturbation loss. -/
private theorem roughRestart_scalar_derivative_coefficient_internal (S : YMHSetting n 𝔤 V)
    {C₀ b cap T : ℝ} (hC₀ : 0 ≤ C₀) (hb : 0 ≤ b) (hc : 0 < cap) (hbT : b + cap ≤ T)
    (B : ℝ → Torus2 → Conn) (hL : gronwallPertLoss S C₀ T B 2 ≠ ⊤) :
    let B' (s : ℝ) := B (b + s)
    let N := curvNorm S B' (fun s => curvature S (B' s)) 0 cap 0
    N ≠ ⊤ ∧ 1 + N.toReal ≤ Real.sqrt (gronwallPertLoss S C₀ T B 2).toReal := by
  intro B' N
  let F (s : ℝ) := curvature S (B' s)
  have hN : (1 + N) ^ 2 ≤ gronwallPertLoss S C₀ T B 2 := by
    calc
      _ ≤ (1 + curvNorm S B' F 0 cap 2) ^ 2 :=
        pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B' F 0 cap (Nat.zero_le 2))) 2
      _ ≤ gronwallPertLoss S C₀ cap B' 2 :=
        le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ F 0 cap)
      _ ≤ _ := Proofs.gronwallPertLoss_restart_le S hC₀ hb hc hbT B 2
  have hNfin : N ≠ ⊤ := by
    intro h
    apply hL
    apply top_le_iff.1
    calc
      ⊤ = (1 + N) ^ 2 := by simp [h]
      _ ≤ _ := hN
  refine ⟨hNfin, Real.le_sqrt_of_sq_le ?_⟩
  have h := ENNReal.toReal_mono hL hN
  rwa [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hNfin, ENNReal.toReal_one] at h

/-- Internal (#100; H6). A weighted outgoing value estimate controls the full
connection and Higgs norms with a square-root perturbation loss. -/
theorem eventually_rough_restart_norms_le_of_weighted_values_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {ϰ : ℝ}, 0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 →
      ∃ K > (0 : ℝ), ∀ {cap : ℝ}, 0 < cap → cap ≤ 1 →
      ∀ {B : ℝ → Torus2 → Conn}, IsYMFlowOn S (Ioc 0 (2 * cap)) B →
      let L := gronwallPertLoss S C₀ (2 * cap) B 2
      L ≠ ⊤ → ∀ {q : Kernel Conn} {p : Kernel V},
      IsCovHeatKernelCurv S S.bracket (2 * cap) B q → IsCovHeatKernel (higgsAct S) (2 * cap) B p →
      ∀ {U : ℝ → TestDual Conn} {Z : ℝ → TestDual V},
        IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) U →
        IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) Z →
        ∀ {t A C : ℝ}, t ∈ Ioc 0 cap → 0 ≤ A → 0 ≤ C →
        (∀ b ∈ Ioc 0 t, ∀ s ∈ Ioc 0 cap, ∀ x,
          s ^ (kappaOf ϰ / 2) * ‖pairKernel (U b) (fun y => q b y (b + s) x)‖ ≤ A) →
        (∀ b ∈ Ioc 0 t, ∀ s ∈ Ioc 0 cap, ∀ x,
          s ^ (kappaOf ϰ / 2) * ‖pairKernel (Z b) (fun y => p b y (b + s) x)‖ ≤ C) →
        linearConnTest S ϰ cap t B U ≤ ENNReal.ofReal (K * Real.sqrt L.toReal * A) ∧
          linearHiggsTest S ϰ cap t B Z ≤ ENNReal.ofReal (K * Real.sqrt L.toReal * C) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_exists_covHolderNormCurv_le_of_lollipop_value_bound S] with C₀ hC₀ hCurv
  obtain ⟨D, hD, hCurv⟩ := hCurv
  intro ϰ hκ hκ'
  obtain ⟨E, hE, hScalar⟩ := Proofs.exists_covHolderNormOf_le_of_scalarHeat_weighted_value S
    (show kappaOf ϰ ≤ 1 by linarith only [hκ'])
  let K := 1 + 2 * (D * (2 : ℝ) ^ (kappaOf ϰ / 2)) + E
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro cap hc hc₁ B hB L hL q p hq hp U Z hU hZ t A C ht hA hC hValQ hValP
  have hOne (B' : ℝ → Torus2 → Conn) (T : ℝ) : 1 ≤ gronwallPertLoss S C₀ T B' 2 :=
    (one_le_gronwallFactor hC₀ _ _ _).trans (gronwallFactor_le_gronwallPertLoss S C₀ T B' 2)
  have hSqrt : 1 ≤ Real.sqrt L.toReal := by
    have h := ENNReal.toReal_mono hL (hOne B (2 * cap))
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simpa only [ENNReal.toReal_one] using h)
  have hQ : 0 ≤ 2 * (D * (2 : ℝ) ^ (kappaOf ϰ / 2)) := by positivity
  have hK₁ : 1 ≤ K := by dsimp only [K]; linarith only [hE, hQ]
  have hKQ : 2 * (D * (2 : ℝ) ^ (kappaOf ϰ / 2)) ≤ K := by
    dsimp only [K]
    linarith only [hE]
  have hKP : E ≤ K := le_add_of_nonneg_left (by positivity)
  constructor
  · apply iSup₂_le
    intro b hb
    have hbT : b + cap ≤ 2 * cap := by linarith only [hb.2, ht.2]
    have hShift : IsYMFlowOn S (Icc 0 cap) (fun s => B (b + s)) :=
      (hB.comp_const_add b).mono fun s hs => ⟨add_pos_of_pos_of_nonneg hb.1 hs.1,
        (add_le_add le_rfl hs.2).trans hbT⟩
    obtain ⟨w, hw⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hc hc₁
      hShift (hU.1 b ⟨hb.1.le, hb.2.trans ht.2⟩)).1
    have hwVal (s : ℝ) (hs : s ∈ Ioc 0 cap) (x : Torus2) :
        s ^ (kappaOf ϰ / 2) * ‖w s x‖ ≤ A := by
      rw [lollipop_propagation_eq_pairKernel hShift hq hb.1 hbT hκ (by linarith only [hκ']) hw hs x]
      exact hValQ b hb s hs x
    refine (hCurv hB hq hL hb.1.le hbT hc₁ hA hw hwVal).trans (max_le ?_ ?_)
    · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hA
        (one_le_mul_of_one_le_of_one_le hK₁ hSqrt))
    · apply ENNReal.ofReal_le_ofReal
      calc
        _ = (2 * (D * (2 : ℝ) ^ (kappaOf ϰ / 2))) * Real.sqrt L.toReal * A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKQ (Real.sqrt_nonneg _)) hA
  · apply iSup₂_le
    intro b hb
    have hbT : b + cap ≤ 2 * cap := by linarith only [hb.2, ht.2]
    let B' (s : ℝ) := B (b + s)
    have hShift : IsYMFlowOn S (Ioc 0 cap) B' :=
      (hB.comp_const_add b).mono fun s hs => ⟨add_pos hb.1 hs.1, (add_le_add le_rfl hs.2).trans hbT⟩
    have hp' : IsCovHeatKernel (higgsAct S) cap B' (fun s y r x => p (b + s) y (b + r) x) :=
      IsFundamentalSolOn.mono_horizon (show cap ≤ 2 * cap - b by linarith only [hbT])
        (IsFundamentalSolOn.comp_const_add hb.1.le hp)
    obtain ⟨w, hw, hEq, _, _⟩ := rough_restart_higgs_propagation_internal S hκ hκ' hb.1 hc hc₁
      hbT hB hp (hZ.1 b ⟨hb.1.le, hb.2.trans ht.2⟩)
    have hwVal (s : ℝ) (hs : s ∈ Ioc 0 cap) (x : Torus2) :
        s ^ (kappaOf ϰ / 2) * ‖w s x‖ ≤ C := by
      rw [hEq hs]
      exact hValP b hb s hs x
    let F := fun s => curvature S (B' s)
    let N := curvNorm S B' F 0 cap 0
    obtain ⟨hNfin, hNR⟩ :=
      roughRestart_scalar_derivative_coefficient_internal S hC₀ hb.1.le hc hbT B hL
    calc
      _ ≤ covHolderNormOf (fun s i => covD (higgsAct S) (B' s) i) (-kappaOf ϰ) cap w :=
        iInf_le_of_le w (iInf_le _ hw)
      _ ≤ ENNReal.ofReal (E * (1 + N.toReal) * C) := hScalar hShift hp' hc₁ hNfin hC hw.1 hwVal
      _ ≤ _ := ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_right (mul_le_mul hKP hNR (by positivity) (zero_le_one.trans hK₁)) hC

/-- Internal (#100; H6). Approaching time zero costs no moment factor, since the
positive-start box suprema increase monotonically. -/
private theorem roughRestart_eLpNorm_iSup_nat_internal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) P)
    (hm : Monotone f) {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) P ≤ B) :
    eLpNorm (fun ω => ⨆ i, f i ω) (ENNReal.ofReal p) P ≤ B := by
  have hLp {g : Ω → ℝ≥0∞} (hg : AEMeasurable g P) :
      eLpNorm g (ENNReal.ofReal p) P = (∫⁻ ω, (g ω) ^ p ∂P) ^ p⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
    simp only [enorm_eq_self]
  have hSup (ω : Ω) : (⨆ i, f i ω) ^ p = ⨆ i, f i ω ^ p := ENNReal.iSup_rpow_of_pos hp _
  rw [hLp (AEMeasurable.iSup hf)]
  simp only [hSup]
  rw [lintegral_iSup' (fun i => (hf i).pow_const p) (ae_of_all _ fun ω i j hij =>
    ENNReal.rpow_le_rpow (hm hij ω) hp.le), ENNReal.iSup_rpow_of_pos (inv_pos.mpr hp)]
  refine iSup_le fun i => ?_
  simpa only [hLp (hf i)] using hb i

/-- Internal (#100; H6). Sum the decaying lag-box estimates after exhausting
the positive start times. The geometric factor depends only on the lag exponent. -/
theorem rough_restart_eLpNorm_of_weighted_boxes_internal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c α β : ℝ} (hc : 0 < c) (hα : 0 < α)
    {F : ℝ → ℝ → Torus2 → Ω → ℝ≥0∞} {A : ℝ} (hA : 0 < A) :
    let R := cylindricalDyadicRadius c
    let box (i j : ℕ) (ω : Ω) := ⨆ z : (Icc (R i) c × Icc (R j) (2 * R j)) × Torus2,
      F z.1.1 z.1.2 z.2 ω
    (∀ i j, AEMeasurable (box i j) P) →
    (∀ i j r, 2 ≤ r → eLpNorm (box i j) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (A * Real.sqrt r * c ^ β) * ENNReal.ofReal (R j) ^ α) →
    let G := (2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹
    ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ b ∈ Ioc 0 c, ∀ s ∈ Ioc 0 c, ∀ x, F b s x ω ≤ Y ω) ∧
      ∀ r ≥ (2 : ℝ), eLpNorm Y (ENNReal.ofReal r) P ≤
        ENNReal.ofReal ((A * (G.toReal + 1)) * Real.sqrt r * c ^ (β + α)) := by
  intro R box hm hb G
  let lag (j : ℕ) (ω : Ω) := ⨆ i, box i j ω
  have hLag (j : ℕ) : AEMeasurable (lag j) P := AEMeasurable.iSup fun i => hm i j
  let v (j : ℕ) := (hLag j).mk (lag j)
  have hv (j : ℕ) : Measurable (v j) := (hLag j).measurable_mk
  let Y (ω : Ω) := ∑' j, v j ω
  refine ⟨Y, Measurable.tsum hv, ?_, ?_⟩
  · have hAE := ae_all_iff.2 fun j => (hLag j).ae_eq_mk
    filter_upwards [hAE] with ω hω b hb s hs x
    have hCover (u : ℝ) (hu : u ∈ Ioc 0 c) : ∃ j, u ∈ Icc (R j) (2 * R j) := by
      have hh : (u, u) ∈ ⋃ j, cylindricalDyadicBand c c j := by
        rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hc c]
        exact ⟨hu, Ioc_subset_Icc_self hu⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      exact ⟨j, hj.1⟩
    obtain ⟨i, hi⟩ := hCover b hb
    obtain ⟨j, hj⟩ := hCover s hs
    let z : (Icc (R i) c × Icc (R j) (2 * R j)) × Torus2 := ((⟨b, hi.1, hb.2⟩, ⟨s, hj⟩), x)
    calc
      _ ≤ box i j ω := le_iSup (fun w : (Icc (R i) c × Icc (R j) (2 * R j)) × Torus2 =>
        F w.1.1 w.1.2 w.2 ω) z
      _ ≤ lag j ω := le_iSup (fun n => box n j ω) i
      _ = v j ω := hω j
      _ ≤ Y ω := le_tsum (fun j => v j ω) j
  · intro r hr
    let D := ENNReal.ofReal (A * Real.sqrt r * c ^ β)
    have hAnti : Antitone R := by
      intro i j hij
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num) (Nat.succ_le_succ hij)) hc.le
    have hMono (j : ℕ) : Monotone (fun i => box i j) := by
      intro i k hik ω
      refine iSup_le fun z => ?_
      let z' : (Icc (R k) c × Icc (R j) (2 * R j)) × Torus2 :=
        ((⟨z.1.1, (hAnti hik).trans z.1.1.2.1, z.1.1.2.2⟩, z.1.2), z.2)
      exact le_iSup (fun w : (Icc (R k) c × Icc (R j) (2 * R j)) × Torus2 =>
        F w.1.1 w.1.2 w.2 ω) z'
    have hB (j : ℕ) : eLpNorm (v j) (ENNReal.ofReal r) P ≤ D * ENNReal.ofReal (R j) ^ α := by
      rw [eLpNorm_congr_ae (hLag j).ae_eq_mk.symm]
      exact roughRestart_eLpNorm_iSup_nat_internal (fun i => hm i j) (hMono j)
        (zero_lt_two.trans_le hr) (fun i => hb i j r hr)
    have hSum := eLpNorm_tsum_weighted_iSup_ennreal_le (P := P) (ι := fun _ => Unit)
      (D := fun j _ => v j) (fun j _ => hv j) (one_le_two.trans hr) (fun _ => 1)
      (fun j => D * ENNReal.ofReal (R j) ^ α) (fun _ => ENNReal.one_ne_top) (fun j _ => hB j)
    have hSum' : eLpNorm Y (ENNReal.ofReal r) P ≤ ∑' j, D * ENNReal.ofReal (R j) ^ α := by
      simpa only [Y, iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow]
        using hSum
    have hq : (2 : ℝ≥0∞) ^ (-α) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
    have hG : G ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hq.le)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')
    have hG' : G ≤ ENNReal.ofReal (G.toReal + 1) :=
      (ENNReal.ofReal_toReal hG).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))
    calc
      _ ≤ D * ENNReal.ofReal c ^ α * G := hSum'.trans_eq (tsum_cylindricalDyadicRadius_rpow hα D)
      _ ≤ D * ENNReal.ofReal c ^ α * ENNReal.ofReal (G.toReal + 1) := mul_le_mul_right hG' _
      _ = _ := by
        dsimp only [D]
        have hd : 0 ≤ A * Real.sqrt r * c ^ β := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg hc.le hα.le, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_mul (mul_nonneg hd (Real.rpow_nonneg hc.le _))]
        congr 1
        rw [Real.rpow_add hc]
        ring

/-- Internal (#100; H6). The remaining stochastic estimate gives uniform moments
of the weighted outgoing values on each positive-start, positive-lag box. -/
@[expose] def rough_restart_weighted_box_moments_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ K > (0 : ℝ),
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
      ∀ hW : IsCylindricalWiener 𝓕 P W,
      ∀ {cap : ℝ} {B : ℝ → Torus2 → Conn} {q : Kernel Conn} {p : Kernel V}
        {U : Ω → ℝ → TestDual Conn} {Z : Ω → ℝ → TestDual V},
        cap ∈ Ioc 0 (1 / 128) → IsYMFlowOn S (Ioc 0 (2 * cap)) B →
        gronwallPertLoss S C₀ (2 * cap) B 2 ≤ ENNReal.ofReal (cap ^ (-(kappaOf ϰ / 16))) →
        twoFormL1LinfNorm (fun r => curvature S (B r)) 0 (2 * cap) ≠ ⊤ →
        IsCovHeatKernelCurv S S.bracket (2 * cap) B q →
        IsCovHeatKernel (higgsAct S) (2 * cap) B p →
        (∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) (U ω) ∧
          IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) (Z ω)) →
        (∀ b ∈ Ioc 0 cap, ∀ τ, b < τ → τ ≤ 2 * cap → ∀ x,
          ∀ F : Fin (Module.finrank ℝ Conn) → cylindricalIntervalClosure Conn,
            (∀ j, (F j : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalKernelRowOn (fun s y => q s y τ x) j 0 b) →
            (fun ω => pairKernel (U ω b) (fun y => q b y τ x)) =ᵐ[P]
              hW.noiseConn.cylindricalVectorIntegral F) →
        (∀ b ∈ Icc 0 cap, ∀ (φ : testFunctions) (v : V),
          ∃ J : cylindricalIntervalClosure V,
            (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              covariantSpatialTestedRow p b ⇑(testComponentEmbedding v φ) ∧
            (fun ω => inner ℝ v (Z ω b φ)) =ᵐ[P]
              (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
        ∀ i j : ℕ,
          let R := cylindricalDyadicRadius cap
          let box (ω : Ω) := ⨆ z : (Icc (R i) cap × Icc (R j) (2 * R j)) × Torus2,
            let b : ℝ := z.1.1
            let s : ℝ := z.1.2
            max (ENNReal.ofReal (s ^ (kappaOf ϰ / 2) *
              ‖pairKernel (U ω b) (fun y => q b y (b + s) z.2)‖))
              (ENNReal.ofReal (s ^ (kappaOf ϰ / 2) *
                ‖pairKernel (Z ω b) (fun y => p b y (b + s) z.2)‖))
          ∀ r ≥ (2 : ℝ), eLpNorm box (ENNReal.ofReal r) P ≤
            ENNReal.ofReal (K * Real.sqrt r * cap ^ (kappaOf ϰ / 4)) *
              ENNReal.ofReal (R j) ^ (kappaOf ϰ / 100)

/-- Internal (#100; H6). The short-lag gain absorbs the normalization and the
square-root perturbation loss with a strictly positive exponent to spare. -/
private theorem roughRestart_eLpNorm_normalize_internal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : Measurable Y)
    {κ cap K A r : ℝ} (hκ : 0 < κ) (hc : 0 < cap) (hc₁ : cap ≤ 1)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hDom : ∀ᵐ ω ∂P, X ω ≤ ENNReal.ofReal (K * cap ^ (-(κ / 32))) * Y ω)
    (hMoment : eLpNorm Y (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (A * Real.sqrt r * cap ^ (κ / 4 + κ / 100))) :
    eLpNorm (fun ω => ENNReal.ofReal (cap ^ (-(κ / 5))) * X ω) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (K * A * Real.sqrt r) := by
  let c := cap ^ (-(κ / 5))
  let d := K * cap ^ (-(κ / 32))
  have hc₀ : 0 ≤ c := Real.rpow_nonneg hc.le _
  have hd₀ : 0 ≤ d := mul_nonneg hK (Real.rpow_nonneg hc.le _)
  rw [eLpNorm_const_mul_ennreal hX.aestronglyMeasurable]
  have hXY : eLpNorm X (ENNReal.ofReal r) P ≤
      ENNReal.ofReal d * eLpNorm Y (ENNReal.ofReal r) P := by
    rw [← eLpNorm_const_mul_ennreal hY.aemeasurable.aestronglyMeasurable]
    exact eLpNorm_mono_enorm_ae hX.aestronglyMeasurable
      (hDom.mono fun _ h => by simpa only [enorm_eq_self] using h)
  refine (mul_le_mul_right (hXY.trans (mul_le_mul_right hMoment _)) _).trans ?_
  rw [← ENNReal.ofReal_mul hd₀, ← ENNReal.ofReal_mul hc₀]
  apply ENNReal.ofReal_le_ofReal
  let e := κ / 4 + κ / 100 - κ / 5 - κ / 32
  have hPow : c * cap ^ (-(κ / 32)) * cap ^ (κ / 4 + κ / 100) = cap ^ e := by
    dsimp only [c, e]
    rw [← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1
    ring
  calc
    _ = (K * A * Real.sqrt r) * (c * cap ^ (-(κ / 32)) * cap ^ (κ / 4 + κ / 100)) := by
      dsimp only [d]
      ring
    _ ≤ _ := by
      rw [hPow]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hc.le hc₁ (by dsimp only [e]; linarith only [hκ]))

/-- Internal (#100; H6). Conditional assembly from uniform weighted outgoing value
moments, using the original cutoff limit and the actual full covariant norms. -/
theorem normalized_rough_restart_moments_of_weighted_boxes_internal (S : YMHSetting n 𝔤 V)
    (hWeighted : rough_restart_weighted_box_moments_internal.{_, _, u} S) :
    normalized_rough_restart_moments_internal.{_, _, u} S := by
  filter_upwards [hWeighted, eventually_ge_atTop (0 : ℝ),
    eventually_rough_restart_norms_le_of_weighted_values_internal S] with C₀ hWeighted hC₀ hNorm
  filter_upwards [hWeighted, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hWeighted hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  obtain ⟨T₀, hT₀, hSlack⟩ := rough_restart_loss_slack_internal hκ
  obtain ⟨K, hK, hNorm⟩ := hNorm hκ hκ'
  obtain ⟨A, hA, hWeighted⟩ := hWeighted
  let α := kappaOf ϰ / 100
  let G := (2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹
  let A' := A * (G.toReal + 1)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  refine ⟨T₀, hT₀, K * A', mul_pos hK hA', ?_⟩
  intro Ω mΩ P _ 𝓕 W hW cap χ ρ z d B hcap hχ hρ hd hAgree hB hLoss
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let c : ℝ := cap
  have hc : c ∈ Ioc 0 (1 / 128) := ⟨hcap.1, hcap.2.trans hT₀.2⟩
  have hc₁ : c ≤ 1 := hc.2.trans (by norm_num)
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hFlow : IsYMFlowOn S (Ioc 0 (2 * c)) B := hB.1.2.1
  have hLoss' : lossFactor S C₀ ϰ (2 * c) B ≤ ENNReal.ofReal (c ^ (-(kappaOf ϰ / 16))) :=
    hLoss.trans (ENNReal.ofReal_le_ofReal ((hSlack hcap).trans
      (Real.rpow_le_rpow_of_nonpos hc.1 (by linarith only [hc.1]) (by linarith only [hκ]))))
  obtain ⟨hL, hInt⟩ := rough_restart_gronwall_controls_internal S hC₀ ENNReal.ofReal_ne_top hLoss'
  have hLfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL
  obtain ⟨q, p, U, Z, hq, hp, hLimit, hConn, hHiggs⟩ :=
    hd.exists_ae_rough_restart_tested_limits_internal hW hc.2 hAgree hB hχ hρ
  have hCont : ∀ᵐ ω ∂P, IsContNegHolderOn (-kappaOf ϰ) (Icc 0 c) (U ω) ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 c) (Z ω) := hLimit.mono fun _ h => ⟨h.1, h.2.2.1⟩
  have hPointConn (b : ℝ) (hb : b ∈ Ioc 0 c) (s : ℝ) (hs : s ∈ Ioc 0 c) (x : Torus2) :
      AEMeasurable (fun ω => pairKernel (U ω b) (fun y => q b y (b + s) x)) P := by
    have hτ : b + s ≤ 2 * c := by linarith only [hb.2, hs.2]
    have hτ₂ : b + s ≤ 2 := hτ.trans (by linarith only [hc₁])
    have hbs : b < b + s := lt_add_of_pos_right b hs.1
    obtain ⟨F, hF⟩ := hB.exists_cylindricalIntervalClosure_lollipop_base hκ₁ hq hb.1 hbs hτ hτ₂ x
    exact (hW.noiseConn.stronglyMeasurable_cylindricalVectorIntegral F).aemeasurable.congr
      (hConn b hb (b + s) hbs hτ x F hF).symm
  have hPointHiggs (b : ℝ) (hb : b ∈ Ioc 0 c) (φ : testFunctions) (v : V) :
      AEMeasurable (fun ω => inner ℝ v (Z ω b φ)) P := by
    obtain ⟨J, _, hJ⟩ := hHiggs b (Ioc_subset_Icc_self hb) φ v
    exact (Lp.stronglyMeasurable _).aemeasurable.congr hJ.symm
  let value (b s : ℝ) (x : Torus2) (ω : Ω) :=
    max (ENNReal.ofReal (s ^ (kappaOf ϰ / 2) * ‖pairKernel (U ω b) (fun y => q b y (b + s) x)‖))
      (ENNReal.ofReal (s ^ (kappaOf ϰ / 2) * ‖pairKernel (Z ω b) (fun y => p b y (b + s) x)‖))
  let R := cylindricalDyadicRadius c
  let Q (i j : ℕ) := (Icc (R i) c × Icc (R j) (2 * R j)) × Torus2
  have hR (j : ℕ) : 0 < R j := cylindricalDyadicRadius_pos hc.1 j
  have hR₂ (j : ℕ) : 2 * R j ≤ c := two_mul_cylindricalDyadicRadius_le hc.1 j
  have hRle (i : ℕ) : R i ≤ c := by linarith only [hR i, hR₂ i]
  have hq' : IsCovHeatKernelCurv S S.bracket (c + c) B q := by simpa only [two_mul] using hq
  have hp' : IsCovHeatKernel (higgsAct S) (c + c) B p := by simpa only [two_mul] using hp
  have hBoxMeas (i j : ℕ) : AEMeasurable (fun ω => ⨆ x : Q i j, value x.1.1 x.1.2 x.2 ω) P := by
    refine roughRestart_aemeasurable_iSup_internal (fun x => ?_) ?_
    · have hb : (x.1.1 : ℝ) ∈ Ioc 0 c := ⟨(hR i).trans_le x.1.1.2.1, x.1.1.2.2⟩
      have hs : (x.1.2 : ℝ) ∈ Ioc 0 c := ⟨(hR j).trans_le x.1.2.2.1, x.1.2.2.2.trans (hR₂ j)⟩
      have hpMeas := roughRestart_aemeasurable_pairKernel_internal (hPointHiggs _ hb)
        (fun y => p x.1.1 y (x.1.1 + x.1.2) x.2)
      exact ((aemeasurable_const.mul (hPointConn _ hb _ hs x.2).norm).ennreal_ofReal).sup
        ((aemeasurable_const.mul hpMeas.norm).ennreal_ofReal)
    · filter_upwards [hCont] with ω hω
      have hQ := continuousOn_pairKernel_lollipopOutgoing hκ hκ₁
        (hR i) (hRle i) (hR j) (hR₂ j) hq' hω.1
      have hP := continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁
        (hR i) (hRle i) (hR j) (hR₂ j) hp'.1 hω.2
      have hWeight : Continuous (fun x : Q i j => (x.1.2 : ℝ) ^ (kappaOf ϰ / 2)) :=
        (Real.continuous_rpow_const (by positivity)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      exact (ENNReal.continuous_ofReal.comp (hWeight.mul hQ.norm)).sup
        (ENNReal.continuous_ofReal.comp (hWeight.mul hP.norm))
  have hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨Y, hYm, hDom, hY⟩ := rough_restart_eLpNorm_of_weighted_boxes_internal
    (F := value) hc.1 hα (β := kappaOf ϰ / 4) hA hBoxMeas
    (hWeighted hW hc hFlow hL hInt hq hp hCont hConn hHiggs)
  have hRoot : Real.sqrt (gronwallPertLoss S C₀ (2 * c) B 2).toReal ≤ c ^ (-(kappaOf ϰ / 32)) := by
    apply (Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL)).trans_eq
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hc.1.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hc.1.le]
    congr 1
    ring
  refine ⟨U, Z, hLimit, ?_⟩
  intro t ht
  have hXm := rough_restart_conn_test_aemeasurable_internal S hκ hκ' ht hc₁ hFlow hq
    (hCont.mono fun _ h => h.1) hPointConn
  have hZm := rough_restart_higgs_test_aemeasurable_internal S hκ hκ' ht hc₁ hFlow hp
    (hCont.mono fun _ h => h.2) hPointHiggs
  have hLe : ∀ᵐ ω ∂P, max (linearConnTest S ϰ c t B (U ω)) (linearHiggsTest S ϰ c t B (Z ω)) ≤
      ENNReal.ofReal (K * c ^ (-(kappaOf ϰ / 32))) * Y ω := by
    filter_upwards [hCont, hDom] with ω hCont hDom
    by_cases hYfin : Y ω = ⊤
    · rw [hYfin, ENNReal.mul_top (ENNReal.ofReal_pos.2
        (mul_pos hK (Real.rpow_pos_of_pos hc.1 _))).ne']
      exact le_top
    have hBoth (b : ℝ) (hb : b ∈ Ioc 0 t) (s : ℝ) (hs : s ∈ Ioc 0 c) (x : Torus2) :=
      max_le_iff.1 (hDom b (Ioc_subset_Ioc_right ht.2 hb) s hs x)
    have hTests := hNorm hc.1 hc₁ hFlow hLfin hq hp hCont.1 hCont.2 ht ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg
      (fun b hb s hs x => (ENNReal.ofReal_le_iff_le_toReal hYfin).1 (hBoth b hb s hs x).1)
      (fun b hb s hs x => (ENNReal.ofReal_le_iff_le_toReal hYfin).1 (hBoth b hb s hs x).2)
    refine (max_le hTests.1 hTests.2).trans ?_
    conv_rhs => rw [← ENNReal.ofReal_toReal hYfin, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hK.le) ENNReal.toReal_nonneg)
  refine ⟨hXm, hZm, fun r hr => max_le ?_ ?_⟩
  · exact roughRestart_eLpNorm_normalize_internal hXm hYm hκ hc.1 hc₁ hK.le hA'.le
      (hLe.mono fun _ h => (le_max_left _ _).trans h) (hY r hr)
  · exact roughRestart_eLpNorm_normalize_internal hZm hYm hκ hc.1 hc₁ hK.le hA'.le
      (hLe.mono fun _ h => (le_max_right _ _).trans h) (hY r hr)

end YangMillsGlobal

end
