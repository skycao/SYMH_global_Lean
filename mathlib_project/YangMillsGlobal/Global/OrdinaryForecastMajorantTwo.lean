/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJumpSeven
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.Uniqueness
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalSmoothKernel
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.RefinedUhSingularStart
import YangMillsGlobal.Stochastic.RefinedUhWeighted
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabTestDensity
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Thresholds for fixed-history rough-jump estimates -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). The incoming bracket estimate at a specified Grönwall parameter. -/
private def forecastRoughBracketSquareAt_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ a γ₀ : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∃ C > (0 : ℝ),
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

/-- Internal (#100; C7). The glued kernel square estimate at a specified Grönwall parameter. -/
@[expose] def forecastGluedCurlSquareAt_internal (S : YMHSetting n 𝔤 V)
    (C₀ ϰ a γ₀ : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
      ∀ (T t s : ℝ) (z : Split 𝔤 V) (L Lnext : ℕ) (d : Prepared S)
        (A : Torus2 → Conn) (Hnext : Torus2 → V) (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δcap (rOf ϰ) γ₀ A Hnext Lnext : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z →
      IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsSmoothYMFlowFrom S A Bp →
      ∀ (qp : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn),
      IsCovHeatKernelCurv S S.bracket (s + 2 - T) Bp qp →
      ∀ (Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn),
      (∀ b ∈ Ioc T (s + 2), ∀ x y,
        Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y))) →
      let Q r y x := ∫ w, (Kp (T + t) x w).comp (d.q r y T w)
      let drop := fun (B : ℝ → Torus2 → Conn) (h : ℝ) =>
        ∫ r in (0 : ℝ)..h, ∫ y, ‖covDivCurvature S (B r) y‖ ^ 2
      let jump := ⨆ y, ‖A y - d.B T y‖
      (∫ x, ∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
        ‖covariantCurl S (Bp t) (fun x' => Q ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
        C * (t⁻¹ + T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * drop d.Bplus T +
          T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * drop Bp t +
          T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * jump ^ 2 +
          T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
            ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a)))

/-- Internal (#100; C7). Joint continuity of the heat-weighted energy density on the open slab. -/
private theorem roughJump_continuousOn_heat_dissipation_internal {a b t : ℝ} (hbt : b ≤ t)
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

/-- Internal (#100; C7). Product integrability of the heat-weighted energy density. -/
private theorem roughJump_integrable_heat_dissipation_prod_internal {a b t : ℝ} (hbt : b ≤ t)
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
    exact (roughJump_continuousOn_heat_dissipation_internal hbt hd).aestronglyMeasurable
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
/-- Internal (#100; C7). Heat mass one removes the terminal spatial weight. -/
private theorem roughJump_integrable_and_integral_heat_dissipation_internal {a b t : ℝ}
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
    roughJump_integrable_heat_dissipation_prod_internal hbt hd hd₀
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
/-- Internal (#100; C7). The square of an eight-term sum costs at most eight
times the sum of the squares. -/
private theorem roughJump_sum_eight_sq_internal (f : Fin 8 → 𝔤) :
    ‖∑ i, f i‖ ^ 2 ≤ 8 * ∑ i, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖))

/-- Internal (#100; C7). The energy density controls each derivative of curvature. -/
private theorem roughJump_norm_curvatureDerivative_le_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (i : Fin 2) (z : ℝ × Torus2) :
    ‖roughJump_curvatureDerivative_internal S B i z‖ ≤ ‖covDivCurvature S (B z.1) z.2‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_covDivCurvature_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Internal (#100; C7). Continuity of the norm of the divergence on a closed smooth slab. -/
private theorem roughJump_dissipation_cont_internal (S : YMHSetting n 𝔤 V) {u v : ℝ}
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

/-- Internal (#100; C7). The adjoint transform of the smooth derivative is
continuous in the interior of the incoming slab. -/
private theorem roughJump_transported_derivative_cont_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#100; C7). Continuous bounded profiles give integrable
heat-weighted spatial slices at every terminal point. -/
private theorem roughJump_heatEnergy_intervalIntegrable_internal {u v t : ℝ}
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

/-- Internal (#100; C7). Monotonicity of heat energy for nonnegative profiles. -/
private theorem roughJump_heatEnergy_mono_internal {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t)
    (x : Torus2) {D E : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc u v ×ˢ univ)) (hE : ContinuousOn E (Icc u v ×ˢ univ))
    (h : ∀ z, 0 ≤ D z ∧ D z ≤ E z) :
    roughJump_heatEnergy_internal u v t x D ≤ roughJump_heatEnergy_internal u v t x E := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo huv
    (roughJump_heatEnergy_intervalIntegrable_internal huv hvt x hD)
    (roughJump_heatEnergy_intervalIntegrable_internal huv hvt x hE)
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

/-- Internal (#100; C7). A smooth scalar kernel has a right source trace at positive lag. -/
private theorem roughJump_scalar_source_trace_internal (S : YMHSetting n 𝔤 V) {b : ℝ}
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

/-- Internal (#100; C7). The same rough comparison witness retains the indexed size of the
incoming data in its weighted value and first derivative. -/
private theorem forecastWitnessJets_uniform_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a : ℝ} (hϰ : 0 < ϰ) (hκ' : kappaOf ϰ < 1 / 8)
    (ha : 0 < a) (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ε δcap γ₀ T : ℝ} {z : Split 𝔤 V} {L : ℕ} {d : Prepared S},
      ε ∈ Ioc 0 ε₀ → T ∈ Ioc 0 1 →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z → IsSmoothYMFlowFrom S z.Aplus d.Bplus →
      ∀ {U v : ℝ → Torus2 → Conn},
        RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
          d.Bplus z.Aminus d.B U v d.g (d.g 0) →
        ∀ r ∈ Ioc 0 T, ∀ x,
          r ^ (kappaOf ϰ / 2) * ‖U r x‖ ≤ C * (L : ℝ) ^ a * T ^ (-(deltaLossOf ϰ / 4)) ∧
          ∀ i j : Fin 2, r ^ ((1 + kappaOf ϰ) / 2) *
            ‖covD S.bracket (d.Bplus r) i (fun y => U r y j) x‖ ≤
              C * (L : ℝ) ^ a * T ^ (-(deltaLossOf ϰ / 4)) := by
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  let M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  have hκ : 0 < κ := pow_pos hϰ _
  have hα : 0 < α := pow_pos hϰ _
  obtain ⟨J, hJ, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨ε₁, hε₁, hGrow⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon
      S (show 0 ≤ C₀ from (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀)
      (show 0 < α / 4 by positivity)
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), ?_⟩
  intro Krough hKrough
  refine ⟨J * M ^ 2 + Krough, by positivity, ?_⟩
  intro ε δcap γ₀ T z L d hε hT hCap hAdm hBs U v hw
  have hTH : T ≤ (min (min (timeScale1 S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hCap
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hAdm.1
  have hL₀ := zero_lt_one.trans_le hL
  have hLp : (L : ℝ≥0∞) ^ a = ENNReal.ofReal ((L : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_rpow_of_pos (p := a) hL₀
  have hNorm := hAdm.2.2.2.1.trans_eq hLp
  have hMem := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm)
  have hG := hGrow hBs hε.1 (hε.2.trans (min_le_left _ _))
    (hε.2.trans (min_le_right _ _)) hT.1 hTH
  have hClosed : IsYMFlowOn S (Icc 0 T) d.Bplus :=
    ⟨hBs.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun r hr => hBs.1.2 r (interior_mono Icc_subset_Ici_self hr)⟩
  have hFin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT.1 hClosed
  have hTH₀ := hTH.trans (restartHorizon_toReal_le_timeScale_zero
    S ε δcap (rOf ϰ) γ₀ (L : ℝ) z.Aplus z.Hplus)
  obtain ⟨_, _, _, _, _, _, hUsmooth, _, hv, hError, _⟩ := hw
  have hV : covariantHeatJetOrderTwoNormOf S (-κ) T d.Bplus v ≤
      ENNReal.ofReal (J * M ^ 2 * (L : ℝ) ^ a * T ^ (-(α / 4))) := by
    rw [← covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
      S hκ (by linarith [hκ']) hT.1 hT.2 hClosed hMem hv]
    refine (hJet S hκ (by linarith [hκ']) (hε.2.trans ((min_le_right _ _).trans (by norm_num)))
      hT.1 hTH₀ hBs hMem hC₀).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hG
      (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hL₀.le _) hNorm)
      ENNReal.toReal_nonneg (by positivity [hT.1])) (show 0 ≤ J * M ^ 2 by positivity)
    convert h using 1 <;> dsimp only [M, κ] <;> ring
  have hR : covariantHeatJetOrderTwoNormOf S (-κ) T d.Bplus (U - v) ≤
      ENNReal.ofReal Krough := by
    refine (hError T ⟨hT.1, le_rfl⟩).trans ?_
    rw [← ENNReal.ofReal_toReal hFin, ← ENNReal.ofReal_mul (by positivity [hT.1])]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hG
      (by positivity [hT.1])).trans ?_)
    rw [mul_assoc Krough, mul_assoc Krough, ← Real.rpow_mul_natCast hT.1.le,
      ← Real.rpow_add hT.1, ← Real.rpow_add hT.1]
    have he : 0 ≤ -2 * a * (2 : ℕ) + (1 - κ) / 2 + -(α / 4) := by
      push_cast
      dsimp only [κ, α]
      linarith
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.1.le hT.2 he) hKrough.le
  have hVjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (by positivity [hT.1]) hV
  have hRjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    hKrough.le hR
  have hKle : Krough ≤ Krough * (L : ℝ) ^ a * T ^ (-(α / 4)) := by
    exact (le_mul_of_one_le_right hKrough.le (Real.one_le_rpow hL ha.le)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1 hT.2 (by linarith)))
  intro r hr x
  have hbound {E : Type _} [NormedAddCommGroup E] (f g : E) {w : ℝ} (hw₀ : 0 ≤ w)
      (h₁ : w * ‖g‖ ≤ J * M ^ 2 * (L : ℝ) ^ a * T ^ (-(α / 4)))
      (h₂ : w * ‖f - g‖ ≤ Krough) :
      w * ‖f‖ ≤ (J * M ^ 2 + Krough) * (L : ℝ) ^ a * T ^ (-(α / 4)) := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le (f - g) g) hw₀
    rw [sub_add_cancel, mul_add] at h
    rw [add_mul, add_mul]
    exact h.trans ((add_le_add h₂ h₁).trans (by rw [add_comm]; exact add_le_add_right hKle _))
  refine ⟨hbound (U r x) (v r x) (w := r ^ (κ / 2)) (by positivity [hr.1]) (hVjets r hr x).1
    (by simpa only [Pi.sub_apply] using (hRjets r hr x).1), ?_⟩
  intro i j
  let act := S.bracket
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hSub : covD act (d.Bplus r) i (fun y => (U - v) r y j) x =
      covD act (d.Bplus r) i (fun y => U r y j) x -
        covD act (d.Bplus r) i (fun y => v r y j) x := by
    have hU := contDiff_torusLift_slice hUsmooth hr
    have hV := contDiff_torusLift_slice hv.1.1 hr
    exact congrFun (covD_sub_of_contDiff act (d.Bplus r)
      (proj.contDiff.comp (hU.of_le (by simp))) (proj.contDiff.comp (hV.of_le (by simp))) i) x
  have hProj (f : ℝ → Torus2 → Conn) :
      ‖covD act (d.Bplus r) i (fun y => f r y j) x‖ ≤
        ‖covariantGradientOneForm act (d.Bplus r) (f r) x‖ :=
    (PiLp.norm_apply_le (covariantGradientOneForm act (d.Bplus r) (f r) x j) i).trans
      (PiLp.norm_apply_le (covariantGradientOneForm act (d.Bplus r) (f r) x) j)
  have hp := Real.rpow_nonneg hr.1.le ((1 + κ) / 2)
  apply hbound _ _ hp ((mul_le_mul_of_nonneg_left (hProj v) hp).trans (hVjets r hr x).2.1)
  rw [← hSub]
  exact (mul_le_mul_of_nonneg_left (hProj (U - v)) hp).trans (hRjets r hr x).2.1

/-- Internal (#100; C7). The L-dependent incoming rough bracket bound at the forecast lag. -/
private theorem forecastRoughBracketSquare_at_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) :
    forecastRoughBracketSquareAt_internal S C₀ ϰ a γ₀ := by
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
  obtain ⟨εU, hεU, hJets⟩ := forecastWitnessJets_uniform_internal S hϰ hκ ha hGap hC₀
  refine ⟨min εU (min εJ (1 / 2)), lt_min hεU (lt_min hεJ (by norm_num)), ?_⟩
  intro Krough hKR
  obtain ⟨Cw, hCw, hJets⟩ := hJets Krough hKR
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
  refine ⟨3 * (1 + As + Ap + Ag), by positivity, ?_⟩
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

/-- Internal (#100; C7). The incoming rough bracket is the remaining estimate
in the deterministic glued curl-square bound. -/
private theorem forecastGluedCurlSquare_at_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8)
    (hRough : forecastRoughBracketSquareAt_internal S C₀ ϰ a γ₀) :
    forecastGluedCurlSquareAt_internal S C₀ ϰ a γ₀ := by
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hκ₀ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ < 1 := hκ.trans (by norm_num)
  have hα : 0 < α := pow_pos hϰ _
  obtain ⟨Cfor, hCfor, hFor⟩ := roughJump_forcing_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cjmp, hCjmp, hJmp⟩ :=
    roughJump_jump_row_internal (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ₁
  obtain ⟨Cin, hCin, hIn⟩ :=
    roughJump_incoming_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cout, hCout, hOut⟩ :=
    roughJump_outgoing_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨εR, hεR, hR⟩ := hRough
  obtain ⟨εP, hεP, hL⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S
      (show 0 ≤ C₀ from (by positivity : 0 ≤ 5 * N).trans hC₀) hϰ hα
  refine ⟨min εR (min εP (1 / 2)), lt_min hεR (lt_min hεP (by norm_num)), ?_⟩
  intro Krough hK
  obtain ⟨CR, hCR, hR⟩ := hR Krough hK
  let C := Cfor + Cjmp * N ^ 2 + 2 * Cin * N ^ 2 + 2 * Cout * N ^ 2 + 2 * CR
  have hC : 0 < C := by dsimp [C]; positivity
  let D := max 1 (Module.finrank ℝ 𝔤 : ℝ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let m := (volume : Measure Torus2).real univ
  let m' := max 1 m
  have hm' : 0 < m' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨8 * D * C * m', by positivity, ?_⟩
  intro ε hε δcap hδ T b s z L Ln d A Hn Bext Bp hT hb hs hcap hcap'
    hAd hPrep hW hBp qp hqp Kp hKp Q₀ drop jump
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
  have hεR' : ε ∈ Ioc 0 εR := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεP' := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεhalf := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCapP : b ≤ (min (min (timeScale1 S ε δcap (rOf ϰ) γ₀ A Hn)
      (timeScale2 S ε A)) (ENNReal.ofReal ((Ln : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hcap'
  have hLoss' : lossFactor S C₀ ϰ b (fun r => B (T + r)) ≤ ENNReal.ofReal (b ^ (-α)) := by
    rw [hBadd]
    exact hL hBp hε.1 hεP' hεhalf hb.1 hCapP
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
  obtain ⟨Pp, hPp⟩ := roughJump_scalar_source_trace_internal S hb.1 (hbH.trans H) hBb hpp₂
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
    roughJump_transported_derivative_cont_internal S hs.1 hsT hBs' hg i
  have hDm₀ := roughJump_dissipation_cont_internal S hT.1 hBs'
  have hDm : ContinuousOn Dm (Icc s T ×ˢ univ) :=
    hDm₀.mono (prod_mono_left (Icc_subset_Icc_left hs.1))
  have hBTb := hB.mono (Icc_subset_Icc_right ht)
  have hDp : ContinuousOn Dp (Icc T (T + b) ×ˢ univ) :=
    roughJump_dissipation_cont_internal S hTb hBTb
  have hFd (i : Fin 2) (q : ℝ × Torus2) : ‖F i q‖ ≤ Dm q := by
    change ‖S.matrixAdjointOperator (d.g q.1 q.2)
      (roughJump_curvatureDerivative_internal S d.Bplus i q)‖ ≤ Dm q
    rw [S.norm_matrixAdjointOperator_apply]
    exact roughJump_norm_curvatureDerivative_le_internal S d.Bplus i q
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
      hR ε hεR' δcap hδ T b s z L d Bext B hT hb hs hcap hAd hPrep hW hB
        pm pp hpm hpp x (fun y => Pp y x) (hPp x) h hh c e hsc heT hcut i
    obtain ⟨v, hv, hvEq⟩ := roughJump_outgoing_response_cont_internal
      S hBm' hB hqm' hqp' hKp hQ hh hsc heT hcut hsT (hTb.trans_le ht)
    have hG (i : Fin 2) : ‖G i‖ ^ 2 ≤ Cout * N ^ 2 * w₂ * Ep x * E := by
      have hv' := hv.mono (prod_mono_left (Icc_subset_Icc_right ht))
      have hLe := (hOut S hs.1 hsT hb.1 ht hBm hB hqm' hqp' hpp hKp hQ hC₀ hLoss hLoss'
        hhc.continuousOn x i hv' (fun r hr y => hvEq r ⟨hr.1, hr.2.le.trans ht⟩ y)).2
      have hcont := (roughJump_curvatureDerivative_cont_internal S hTb hBTb i).norm
      have hmono := roughJump_heatEnergy_mono_internal hTb.le le_rfl x hcont hDp (fun q =>
        ⟨norm_nonneg _, roughJump_norm_curvatureDerivative_le_internal S B i q⟩)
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
    refine (roughJump_sum_eight_sq_internal g).trans ?_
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
    roughJump_integrable_and_integral_heat_dissipation_internal hsT.le hTb.le
      (d := fun r y => Dm (r, y) ^ 2) hDmC
      (fun _ _ => sq_nonneg _)
  obtain ⟨hEpent, hEpMass⟩ :=
    roughJump_integrable_and_integral_heat_dissipation_internal hTb.le le_rfl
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

/-- Internal (#100; C7). The deterministic glued square estimate at the common bracket threshold. -/
theorem forecastGluedCurlSquare_at_internal_thm (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2) :
    forecastGluedCurlSquareAt_internal S C₀ ϰ a γ₀ := by
  have hN := norm_nonneg S.bracket.toContinuousBilinearMap
  have hC₀' : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ := by linarith
  exact forecastGluedCurlSquare_at_internal S hC₀' hϰ hκ
    (forecastRoughBracketSquare_at_internal S hC₀ hϰ hκ ha hGap)

end YangMillsGlobal

end
