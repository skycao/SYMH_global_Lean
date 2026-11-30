/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Global.ModifiedRemainder
import YangMillsGlobal.Global.ModifiedTransferExpansion

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryAdjacentBasic
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Incoming basic bounds on adjacent modified slabs -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/- The pathwise estimates adapt the private ordinary adjacent-slab lemmas.
The endpoint transfer enters through the curvature bound in the run estimates. -/

/-- Internal (#98; J7). Small exponents for the scalar power comparisons. -/
private theorem adjacent_parameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 2 < γ₀ ∧ γ₀ < 3 ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ ≤ a ∧
      0 < rOf ϰ ∧ 0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ ∧
      2 / rOf ϰ ≤ kappaOf ϰ ∧
      kappaOf ϰ / 2 + 2 * a ≤ γ₀⁻¹ + (rOf ϰ)⁻¹ ∧
      100 * a ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ - 10 * deltaLossOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ
  have hγpos : 0 < γ₀ := by linarith [hγ.1]
  have hγinv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ.1
  let gap := 1 / 2 - γ₀⁻¹
  have hgap : 0 < gap := sub_pos.mpr hγinv
  have hA : 0 < min (γ₀⁻¹ / 8) (gap / 200) := by positivity
  refine ⟨hγ.1, hγ.2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hA] with a ha
  have haγ := ha.2.trans_le (min_le_left _ _)
  have hag := ha.2.trans_le (min_le_right _ _)
  refine ⟨ha.1, by linarith, ?_⟩
  have hsmall : 0 < min a (min (1 / 4) (gap / 40)) :=
    lt_min ha.1 (lt_min (by norm_num) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hsmall] with ϰ hϰ
  have hϰa := hϰ.2.trans_le (min_le_left _ _)
  have hϰ₁ := hϰ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hϰg := hϰ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hm
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκle : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hδ : 0 < deltaLossOf ϰ := pow_pos hϰ.1 _
  have hδle : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hLambda : lambdaOf ϰ ≤ ϰ := hpow 4 (by decide)
  have hr : 0 < rOf ϰ := zpow_pos hϰ.1 _
  have hrInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hrle : (rOf ϰ)⁻¹ ≤ ϰ := hrInv.le.trans (hpow 128 (by decide))
  have hpowhalf : ϰ ^ (64 : ℕ) ≤ 1 / 2 := (hpow 64 (by decide)).trans (by linarith)
  refine ⟨hκ, by linarith, hδ, hδle.trans hϰa.le, hr, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gap] at hϰg
    linarith
  · dsimp only [gap] at hϰg
    linarith
  · rw [div_eq_mul_inv, hrInv, show (128 : ℕ) = 64 + 64 by decide, pow_add]
    change 2 * (ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ)) ≤ ϰ ^ (64 : ℕ)
    nlinarith only [mul_nonneg (pow_nonneg hϰ.1.le 64) (sub_nonneg.mpr hpowhalf)]
  · linarith [inv_pos.mpr hr]
  · change 100 * a ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - ϰ - 10 * deltaLossOf ϰ
    dsimp only [gap] at hag hϰg
    linarith

/-- Internal (#98; J7). Absorb the logarithm into a negative power on a short slab. -/
private theorem adjacent_log_le_internal {t b : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hb : 0 < b) :
    |Real.log t| ≤ b⁻¹ * t ^ (-b) := by
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht₁), mul_comm, ← div_eq_mul_inv, le_div_iff₀ hb]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-b))
  rw [Real.log_rpow ht] at h
  nlinarith only [h]

/-- Internal (#98; J7). Extract the order-zero curvature loss from the Gronwall factor. -/
private theorem adjacent_curvNorm_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) {j k : ℕ}
    (hj : j ≤ 2) (hk : k ≤ 10) :
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T j) ^ k ≤
      gronwallPertLoss S C₀ T B 10 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  exact (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S B F 0 T hj) 1) k).trans
    ((pow_le_pow_right₀ hQ hk).trans (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)))

/-- Internal (#98; J7). Curvature is pointwise controlled by the order-zero loss. -/
private theorem adjacent_pointwise_internal (S : YMHSetting n 𝔤 V)
    {T b : ℝ} (hb : 0 ≤ b) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hLoss : curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ ENNReal.ofReal (T ^ (-b)))
    {s : ℝ} (hs : s ∈ Ioc 0 T) (x : Torus2) :
    twoFormNorm (curvature S (B s) x) ≤ s ^ (-1 - b) := by
  have hPow := AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hs.1 hs.2 hb
  apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hs.1.le _)).mp
  calc
    _ ≤ ⨆ y, ENNReal.ofReal (twoFormNorm (curvature S (B s) y)) := le_iSup _ x
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (T ^ (-b)) :=
      (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB hs).trans (mul_le_mul' le_rfl hLoss)
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s ^ (-b)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPow)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.1.le), ← Real.rpow_neg_one s,
        ← Real.rpow_add hs.1, sub_eq_add_neg]

/-- Internal (#98; J7). A smooth slab's dissipated energy as a real integral. -/
private theorem adjacent_dissipation_internal (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 := by
  let d (s : ℝ) (x : Torus2) := ‖covDivCurvature S (B s) x‖ ^ 2
  refine (ofReal_intervalIntegral_le_lintegral hT.le
    (fun s _ => integral_nonneg fun x => sq_nonneg _)).trans ?_
  apply lintegral_mono
  intro s
  change ENNReal.ofReal (∫ x, d s x) ≤ _
  by_cases hi : Integrable (d s)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [d, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, le_rfl]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Internal (#98; J7). Initial curvature and both bounds for its dissipation. -/
private theorem adjacent_smooth_bounds_internal (S : YMHSetting n 𝔤 V)
    {a b ε δ r γ₀ T H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hT : 0 < T) (hTH : T ≤ H) (hH₁ : H ≤ 1)
    {A : Torus2 → Conn} {Φ : Torus2 → V} {B : ℝ → Torus2 → Conn}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) (hB : IsSmoothYMFlowFrom S A B)
    (hH₁₂ : H ≤ (timeScale1 S ε δ r γ₀ A Φ).toReal)
    (hH₂ : H ≤ (timeScale2 S ε A).toReal) :
    (∀ s ∈ Icc (0 : ℝ) T, curvatureL2 S (B s) ≤ (2 / a) * H ^ (-1 - a)) ∧
    Real.sqrt (∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) ≤
      max 1 (Real.sqrt ((2 * b)⁻¹)) *
        min (H ^ (-1 / 2 - b)) (curvatureL2 S A) := by
  let I := ∫ s in (0 : ℝ)..T, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  have hFn : F ≠ ⊤ := (eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))).ne
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hH := hT.trans_le hTH
  have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
  have hcurv := mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ r γ₀ hε hεhalf hH hH₁₂
  have hInitial : F.toReal ≤ (2 / a) * H ^ (-1 - a) := by
    change H * F.toReal ≤ 2 * ε * |Real.log H| at hcurv
    apply (le_of_mul_le_mul_left · hH)
    calc
      H * F.toReal ≤ 2 * ε * |Real.log H| := hcurv
      _ ≤ 2 * (a⁻¹ * H ^ (-a)) :=
        mul_le_mul (by linarith) (adjacent_log_le_internal hH hH₁ ha)
          (abs_nonneg _) (by norm_num)
      _ = H * ((2 / a) * H ^ (-1 - a)) := by
        rw [mul_left_comm H, div_eq_mul_inv,
          show H * H ^ (-1 - a) = H ^ (-a) by
            conv_lhs => lhs; rw [← Real.rpow_one H]
            rw [← Real.rpow_add hH, show 1 + (-1 - a) = -a by ring]]
        ring
  constructor
  · intro s hs
    have hE := hB.energy_identity S hs.1
    apply le_trans _ hInitial
    apply ENNReal.toReal_mono hFn
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simpa only [ENNReal.rpow_two] using le_self_add.trans_eq hE
  have hD := adjacent_dissipation_internal S (B := B) hT
  have hDle : 2 * ENNReal.ofReal I ≤ F ^ 2 := by
    exact (mul_le_mul' le_rfl hD).trans (le_add_self.trans_eq (hB.energy_identity S hT.le))
  have hDF := ENNReal.toReal_mono (ENNReal.pow_ne_top hFn) hDle
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hI] at hDF
  norm_num at hDF
  have hSqrtF : Real.sqrt I ≤ F.toReal :=
    Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, by linarith⟩
  have hCross := hB.two_mul_dissipation_le_abs_log_of_le_timeScale2 S hε.le hH hH₂
  have hDL : 2 * ENNReal.ofReal I ≤ ENNReal.ofReal (ε * H⁻¹ * |Real.log H|) := by
    exact (mul_le_mul' le_rfl
      (hD.trans (lintegral_mono_set (Icc_subset_Icc_right hTH)))).trans hCross
  have hDR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
    ENNReal.toReal_ofReal (by positivity)] at hDR
  norm_num at hDR
  have hLog := adjacent_log_le_internal hH hH₁ (show 0 < 2 * b by positivity)
  have hIS : I ≤ (2 * b)⁻¹ * H ^ (-1 - 2 * b) := by
    calc
      I ≤ ε * H⁻¹ * |Real.log H| := by linarith
      _ ≤ H⁻¹ * ((2 * b)⁻¹ * H ^ (-(2 * b))) :=
        mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hε₁ (inv_nonneg.mpr hH.le))
          hLog (abs_nonneg _) (inv_nonneg.mpr hH.le)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_neg_one H, ← Real.rpow_add hH, sub_eq_add_neg]
  have hSqrtH : Real.sqrt I ≤ Real.sqrt ((2 * b)⁻¹) * H ^ (-1 / 2 - b) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    simpa only [Nat.cast_ofNat, show (-1 / 2 - b) * (2 : ℝ) = -1 - 2 * b by ring] using hIS
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (hSqrtH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (hSqrtF.trans (by
      simpa only [curvatureL2, F, one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (Real.sqrt ((2 * b)⁻¹))) (ENNReal.toReal_nonneg (a := F))))

/-- Internal (#98; J7). Convert initial-class bounds to the deterministic background. -/
private theorem adjacent_background_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsInitialClassFlow S κ T A₀ B) : IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := N))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#98; J7). Bounds from the two deterministic continuity estimates. -/
private theorem adjacent_continuity_bounds_internal (S : YMHSetting n 𝔤 V)
    {ϰ γ₀ a t K : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hK : 0 < K)
    (hr : 2 / rOf ϰ ≤ kappaOf ϰ)
    (hConn : 0 ≤ 1 - kappaOf ϰ - deltaLossOf ϰ - 2 * γ₀⁻¹)
    (hHiggs : kappaOf ϰ / 2 + 2 * a ≤ γ₀⁻¹ + (rOf ϰ)⁻¹)
    {B C : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V}
    {A R : ℝ≥0∞}
    (hA : A ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)))
    (hR : R ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)))
    (hR' : R ≤ ENNReal.ofReal (t ^ (-2 * a)))
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal K * ENNReal.ofReal (t ^ (-deltaLossOf ϰ)) *
        (ENNReal.ofReal (t ^ (1 / 2 - 2 / rOf ϰ)) * A ^ 2 +
          ENNReal.ofReal (t ^ (1 / 2 - kappaOf ϰ)) * R ^ 2))
    (hH : deterministicContinuityNorm (higgsAct S) B t (kappaOf ϰ) H ≤
      ENNReal.ofReal K * ENNReal.ofReal (t ^ (-deltaLossOf ϰ)) *
        (ENNReal.ofReal (t ^ (kappaOf ϰ / 2 - (rOf ϰ)⁻¹)) * A + R)) :
    deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal ((2 * K) * t ^ (-(1 / 2 : ℝ))) ∧
    deterministicContinuityNorm (higgsAct S) B t (kappaOf ϰ) H ≤
      ENNReal.ofReal ((2 * K) * t ^ (kappaOf ϰ / 2 -
        (γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ))) := by
  let κ := kappaOf ϰ
  let d := deltaLossOf ϰ
  let r := rOf ϰ
  have hMul (p q : ℝ) :
      ENNReal.ofReal (t ^ p) * ENNReal.ofReal (t ^ q) = ENNReal.ofReal (t ^ (p + q)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
  have hSq : ENNReal.ofReal (t ^ (-γ₀⁻¹)) ^ (2 : ℕ) = ENNReal.ofReal (t ^ (-2 * γ₀⁻¹)) := by
    rw [pow_two, hMul]
    congr 2
    ring
  have hReg : ENNReal.ofReal (t ^ (1 / 2 - 2 / r)) ≤ ENNReal.ofReal (t ^ (1 / 2 - κ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith))
  have hHrough : ENNReal.ofReal (t ^ (-2 * a)) ≤
      ENNReal.ofReal (t ^ ((κ / 2 - r⁻¹) + -γ₀⁻¹)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith))
  constructor
  · refine hC.trans ((mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' hReg ((pow_le_pow_left' hA 2).trans_eq hSq))
      (mul_le_mul' le_rfl ((pow_le_pow_left' hR 2).trans_eq hSq)))).trans ?_)
    rw [hMul, ← two_mul, show ∀ x y z : ℝ≥0∞, x * y * (2 * z) = (2 * x) * (y * z) by
      intros; ac_rfl, hMul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) (by positivity))
  · refine hH.trans ((mul_le_mul' le_rfl (add_le_add
      ((mul_le_mul' le_rfl hA).trans_eq (hMul _ _)) (hR'.trans hHrough))).trans ?_)
    rw [← two_mul, show ∀ x y z : ℝ≥0∞, x * y * (2 * z) = (2 * x) * (y * z) by
      intros; ac_rfl, hMul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#98; J7). The one-form covariant gradient acts componentwise. -/
private theorem adjacent_covD_component_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → Conn)
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j i : Fin 2) (x : Torus2) :
    covD (oneFormAct act) B j u x i = covD act B j (fun y => u y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hu' := hu.differentiable one_ne_zero y
  have hp := P.hasFDerivAt.comp y hu'.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at hp
  change torusPartial j u (torusProj y) i + _ =
    torusPartial j (fun z => u z i) (torusProj y) + _
  rw [torusPartial_torusProj hu', torusPartial_torusProj hp.differentiableAt, hp.fderiv]
  rfl

/-- Internal (#98; J7). Read a word at a positive endpoint from its continuity norm. -/
private theorem adjacent_word_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t a M p : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {B : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hN : deterministicContinuityNorm act B t a u ≤ ENNReal.ofReal (M * t ^ p))
    (w : List (Fin 2)) (hw : w.length ≤ 2) (x : Torus2) :
    ‖covariantDerivativeWord act (B t) (u t) w x‖ ≤
      M * t ^ (p - ((w.length : ℝ) + a) / 2) := by
  let j : Fin 3 := ⟨w.length, by omega⟩
  have hJet := shortTime_weightedForceJet_le_of_continuityNorm act ht hB hu
    (hN.trans_lt ENNReal.ofReal_lt_top) t ⟨ht, le_rfl⟩ x j
  have hWord : ‖covariantDerivativeWord act (B t) (u t) w x‖ ≤
      deterministicForceJetSize act (B t) (u t) x w.length := by
    unfold deterministicForceJetSize
    refine List.single_le_sum ?_ _
      (List.mem_map.mpr ⟨w, mem_covariantDerivativeWords_iff.mpr rfl, rfl⟩)
    rintro _ hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact norm_nonneg _
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_ofReal (mul_nonneg hM (Real.rpow_nonneg ht.le _))] at hReal
  rw [Real.rpow_sub ht, ← mul_div_assoc]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hWord (Real.rpow_nonneg ht.le _)).trans (hJet.trans hReal)

/-- Internal (#98; J7). Curvature and Higgs pointwise bounds at the accepted endpoint. -/
private theorem adjacent_endpoint_fields_internal (S : YMHSetting n 𝔤 V)
    {κ p t K b : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hK : 0 < K) (hb : b ≤ 1)
    {B C : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 t) B) (hSol : IsDeterministicSystemSol S t B C H H₀)
    (hF : ∀ x, twoFormNorm (curvature S (B t) x) ≤ t ^ (-1 - b))
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal ((2 * K) * t ^ (-(1 / 2 : ℝ))))
    (hH : deterministicContinuityNorm (higgsAct S) B t κ H ≤
      ENNReal.ofReal ((2 * K) * t ^ (κ / 2 - p))) :
    (∀ x, twoFormNorm (curvature S ((B + C) t) x) ≤
      (1 + 4 * K + ‖S.bracket.toContinuousBilinearMap‖ * (2 * K) ^ 2) * t ^ (-2 : ℝ)) ∧
    (∀ x, ‖H t x‖ ≤ (2 * K) * t ^ (-p)) := by
  have hCJet := adjacent_word_internal (oneFormAct S.bracket) ht
    (mul_nonneg zero_le_two hK.le) hB.1 hSol.2.1.1 hC
  have hBs := contDiff_torusLift_slice hB.1 (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)
  have hCs := contDiff_torusLift_slice hSol.2.1.1 (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)
  have hcd {A : Torus2 → Conn} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => A (torusProj y) j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).differentiable (by simp)
  refine ⟨?_, ?_⟩
  · intro x
    have hValue : ‖C t x‖ ≤ (2 * K) * t ^ (-(1 / 2 : ℝ)) := by
      simpa only [List.length_nil, Nat.cast_zero, add_zero, zero_div, sub_zero,
        covariantDerivativeWord] using hCJet [] (by decide) x
    have hGrad (i j : Fin 2) : ‖covD S.bracket (B t) i (fun y => C t y j) x‖ ≤
        (2 * K) * t ^ (-1 : ℝ) := by
      rw [← adjacent_covD_component_internal S.bracket (B t) (hCs.of_le (by simp))]
      refine (PiLp.norm_apply_le _ _).trans ?_
      have hj := hCJet [i] (by simp) x
      norm_num [covariantDerivativeWord] at hj
      exact hj
    refine (twoFormNorm_curvature_add_le S (hcd hBs) (hcd hCs) hValue hGrad).trans ?_
    have hF₂ : twoFormNorm (curvature S (B t) x) ≤ t ^ (-2 : ℝ) :=
      (hF x).trans (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith))
    have hp₁ : t ^ (-1 : ℝ) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num]
    calc
      _ ≤ t ^ (-2 : ℝ) + 2 * ((2 * K) * t ^ (-2 : ℝ)) +
          ‖S.bracket.toContinuousBilinearMap‖ * ((2 * K) ^ 2 * t ^ (-2 : ℝ)) :=
        add_le_add (add_le_add hF₂ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp₁ (by positivity)) (by norm_num)))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₁ (sq_nonneg _))
              (norm_nonneg S.bracket.toContinuousBilinearMap))
      _ = _ := by ring
  · intro x
    have h := adjacent_word_internal (higgsAct S) ht (mul_nonneg zero_le_two hK.le)
      hB.1 hSol.2.2.1.1 hH [] (by decide) x
    simpa only [covariantDerivativeWord, List.length_nil, Nat.cast_zero, zero_add,
      sub_sub_cancel_left] using h

/-- Internal (#98; J7). A pointwise bound controls every spatial norm of exponent ≥ 1. -/
private theorem adjacent_eLpNorm_internal {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    eLpNorm f q volume ≤
      ENNReal.ofReal (max 1 ((volume : Measure Torus2) univ).toReal * M) := by
  let v : ℝ≥0∞ := (volume : Measure Torus2) univ
  have hv : v ≠ ⊤ := measure_ne_top _ _
  have hqInv : q.toReal⁻¹ ≤ 1 := by
    by_cases h : q = ⊤
    · simp [h]
    · apply inv_le_one_of_one_le₀
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono h hq
  have hVol : v ^ q.toReal⁻¹ ≤ max 1 v := by
    refine (ENNReal.rpow_le_rpow (le_max_right 1 v) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans ?_
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 v) hqInv
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable (.of_forall hM)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hv]
  exact mul_le_mul' hVol le_rfl

/-- Internal (#98; J7). Invert the endpoint bound with its correct exponent. -/
private theorem adjacent_inverse_internal {X : ℝ≥0∞} {t M p : ℝ}
    (ht : 0 < t) (hM : 0 < M) (hp : 0 < p)
    (hX : X ≤ ENNReal.ofReal (M * t ^ (-p))) :
    ENNReal.ofReal t ≤ ENNReal.ofReal (M ^ p⁻¹) * X ^ (-p⁻¹) := by
  have h₀ : 0 < M * t ^ (-p) := mul_pos hM (Real.rpow_pos_of_pos ht _)
  have hInv : (ENNReal.ofReal (M * t ^ (-p))) ^ (-p⁻¹) ≤ X ^ (-p⁻¹) := by
    simp only [ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hX (inv_nonneg.mpr hp.le))
  refine le_trans ?_ (mul_le_mul' le_rfl hInv)
  rw [ENNReal.ofReal_rpow_of_pos h₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow hM.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show -p * -p⁻¹ = 1 by rw [neg_mul_neg, mul_inv_cancel₀ hp.ne'],
    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Internal (#98; J7). The prepared slab controls both background curvatures. -/
private theorem adjacent_prepared_curvatures_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hd : 0 ≤ deltaLossOf ϰ)
    {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    (hP : IsPrepared S ϰ T z d) (hSlab : PreparedSlabBounds S C₀ ϰ a γ₀ T z d) :
    ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x,
      twoFormNorm (curvature S (d.Bplus s) x) ≤ s ^ (-1 - a) ∧
      twoFormNorm (curvature S (d.B s) x) ≤ s ^ (-1 - deltaLossOf ϰ) := by
  obtain ⟨_, _, _, _, hSmooth, _, _, _, hB, _⟩ := hP
  obtain ⟨_, hLoss, _, _, hGr, _⟩ := hSlab
  have hBs : IsYMFlowOn S (Ioc (0 : ℝ) (T : ℝ)) d.Bplus := by
    have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici 0 := fun _ hs => hs.1.le
    exact ⟨hSmooth.1.1.mono (prod_mono hsub Subset.rfl),
      fun s hs => hSmooth.1.2 s (interior_mono hsub hs)⟩
  have hZero (D : ℝ → Torus2 → Conn) :
      curvNorm S D (fun t => curvature S (D t)) 0 T 0 ≤ gronwallPertLoss S C₀ T D 10 := by
    apply le_add_self.trans
    simpa only [pow_one] using adjacent_curvNorm_le_gronwall_internal S hC₀ D
      (T := (T : ℝ)) (j := 0) (k := 1) (by decide) (by decide)
  intro s hs x
  exact ⟨adjacent_pointwise_internal S ha hBs ((hZero d.Bplus).trans
    ((gronwallPertLoss_mono_k S C₀ T d.Bplus (by decide : 10 ≤ 100)).trans hGr)) hs x,
    adjacent_pointwise_internal S hd hB.1.2.1 ((hZero d.B).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)) hs x⟩

/-- Internal (#98; J7). The prepared deterministic path meets the endpoint bounds. -/
private theorem adjacent_prepared_endpoint_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ {a γ₀ : ℝ}, 0 ≤ a → 0 < γ₀ →
      0 ≤ deltaLossOf ϰ → deltaLossOf ϰ ≤ 1 →
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ →
      2 / rOf ϰ ≤ kappaOf ϰ →
      kappaOf ϰ / 2 + 2 * a ≤ γ₀⁻¹ + (rOf ϰ)⁻¹ →
      ∃ ε₀ > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ {T : ℝ≥0} {t : ℝ} {z : Split 𝔤 V} {d : Prepared S},
      0 < t → t ≤ (T : ℝ) → (T : ℝ) ≤ ε₀ →
      IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      (∀ x, twoFormNorm (curvature S (d.B t + d.C t) x) ≤ M * t ^ (-2 : ℝ)) ∧
      (∀ x, ‖d.H t x‖ ≤ M * t ^ (-(γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ))) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), exists_deterministicSystemSol_with_estimates S]
    with C₀ hC₀ hEx
  filter_upwards [hEx, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hEx hUni
  intro a γ₀ ha hγ₀ hδ hd₁ hSmallA hSmallR hr hRough
  obtain ⟨c, hc, K, hK, hEx⟩ := hEx
  obtain ⟨e, he, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold hc.1 hSmallA hSmallR
  let M := 1 + 4 * K + ‖S.bracket.toContinuousBilinearMap‖ * (2 * K) ^ 2 + 2 * K
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 e, lt_min zero_lt_one he, M, hM, ?_⟩
  intro T t z d ht htT hTε hP hSlab
  have ht₁ : t ≤ 1 := htT.trans (hTε.trans (min_le_left _ _))
  have hCapCurv := adjacent_prepared_curvatures_internal S hC₀ ha hδ hP hSlab
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, hNC, hNH, _⟩ := hP
  obtain ⟨_, hLoss, hSplit, hData, _, _, _, hR, _⟩ := hSlab
  have hLoss10 := (gronwallPertLoss_mono_horizon S hC₀ d.B 10 htT).trans
    ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)
  have hLoss' := hLoss10.trans (ENNReal.ofReal_le_ofReal
    (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT hδ))
  have hA' := ((le_max_left _ _).trans hData).trans (ENNReal.ofReal_le_ofReal
    (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT (inv_nonneg.mpr hγ₀.le)))
  have hMono := covHolderNorm_mono_horizon (higgsAct S) (κ := kappaOf ϰ)
    (α := -kappaOf ϰ) (B := d.B) (v₀ := d.Hrough) ht htT
  have hR' := (hMono.trans ((le_max_right _ _).trans hData)).trans (ENNReal.ofReal_le_ofReal
    (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT (inv_nonneg.mpr hγ₀.le)))
  have hSmallR₂ := AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT
    (show 0 ≤ 2 * a by positivity)
  have hR₂ : covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) t d.B d.Hrough ≤
      ENNReal.ofReal (t ^ (-2 * a)) := (hMono.trans hR).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [neg_mul] using hSmallR₂))
  have hSmall' : deterministicSmallness S C₀ (kappaOf ϰ) (rOf ϰ) t d.B
      (fun x => S.ρ (d.g 0 x) (z.Hplus x)) d.Hrough ≤ ENNReal.ofReal c := by
    simpa only [deterministicSmallness, one_div] using
      hSmall ht (htT.trans (hTε.trans (min_le_right _ _))) hLoss' hA' hR'
  have hBg := isDeterministicBackground_mono_horizon (adjacent_background_internal S hB) ht htT
  obtain ⟨C, H, hSol', _, _, hNC', hNH', _⟩ := hEx ht ht₁ hBg hSplit hSmall'
  have hNC'' := hNC'.trans (mul_le_mul' (mul_le_mul' le_rfl hLoss') le_rfl)
  have hNH'' := hNH'.trans (mul_le_mul' (mul_le_mul' le_rfl
    ((adjacent_curvNorm_le_gronwall_internal S hC₀ d.B
      (T := t) (j := 1) (k := 2) (by decide) (by decide)).trans hLoss')) le_rfl)
  have hBounds := adjacent_continuity_bounds_internal S ht ht₁ hK hr
    (by linarith) hRough hA' hR' hR₂ hNC'' (by simpa only [one_div] using hNH'')
  have heq := hUni ht ht₁ hBg (isDeterministicSystemSol_mono_horizon hSol ht htT) hSol'
    ((deterministicContinuityNorm_mono_horizon _ _ _ _ htT).trans_lt hNC)
    (hBounds.1.trans_lt ENNReal.ofReal_lt_top)
    ((deterministicContinuityNorm_mono_horizon _ _ _ _ htT).trans_lt hNH)
    (hBounds.2.trans_lt ENNReal.ofReal_lt_top) t ⟨ht, le_rfl⟩
  have hFields := adjacent_endpoint_fields_internal S ht ht₁ hK hd₁ hBg.1.2.1 hSol'
    (fun x => (hCapCurv t ⟨ht, htT⟩ x).2) hBounds.1 hBounds.2
  exact ⟨fun x => by
    rw [heq.1]
    exact (hFields.1 x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)),
    fun x => by
      rw [heq.2]
      exact (hFields.2 x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))⟩

/-- Internal (#98; J7). Subtraction is continuous in the little Hölder space. -/
private theorem adjacent_contNegHolder_sub_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  have hsub {ι : Type} {l : Filter ι} {u v : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
      (h₁ : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
      (h₂ : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
    have hSum := h₁.add h₂
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hv] with i hui hvi
    rw [sub_eq_add_neg]
    exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
      (by rw [negHolderNorm_neg])
  have hint {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : Integrable f :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := hint (ha n).1
    have hgb n := hint (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := hsub (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := hsub hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

/-- Internal (#98; J7). Curvature propagations subtract on a smooth background. -/
private theorem adjacent_curvPropagation_sub_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) {B : ℝ → Torus2 → Conn}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    {u₀ v₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ - v₀) (u - v) := by
  obtain ⟨hu, ⟨U, hU, hU₀, hRepU⟩, C, hC⟩ := hu
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, D, hD⟩ := hv
  refine ⟨⟨hu.1.sub hv.1, fun t ht x => ?_⟩,
    ⟨U - V, adjacent_contNegHolder_sub_internal (neg_lt_zero.mpr hκ) hU hV,
      by simp only [Pi.sub_apply, hU₀, hV₀], fun t ht => ?_⟩, C + D, fun t ht x => ?_⟩
  · have ht' := interior_subset ht
    have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket ((hB t ht').of_le (by simp))
      ((contDiff_torusLift_slice hu.1 ht').of_le (by simp))
      ((contDiff_torusLift_slice hv.1 ht').of_le (by simp)) x
    change HasDerivAt (fun r => u r x - v r x)
      (covLapCurv S S.bracket (B t) (fun y => u t y - v t y) x) t
    rw [hLap]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  · have hint {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        Integrable f :=
      integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
    exact (hRepU t ht).sub (hRepV t ht) (hint (contDiff_torusLift_slice hu.1 ht))
      (hint (contDiff_torusLift_slice hv.1 ht))
  · change t ^ (κ / 2) * ‖u t x - v t x‖ ≤ C + D
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)).trans
      (by rw [mul_add]; exact add_le_add (hC t ht x) (hD t ht x))

/-- Internal (#98; J7). Evaluate the frozen scalar norm on the prepared smooth flow. -/
private theorem adjacent_global_higgs_eq_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A u₀ =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal B u₀ := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B u₀ v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
  unfold covHolderNormOf
  apply le_of_eq
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#98; J7). A negative norm of a difference uses an order-zero remainder. -/
private theorem adjacent_norm_sub_internal {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T : ℝ}
    (hκ : 0 ≤ κ) (hT : T ≤ 1) {v w : ℝ → Torus2 → E}
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s)) :
    covHolderNormOf D (-κ) T (v - w) ≤
      covHolderNormOf D (-κ) T v + covHolderNormOf D 0 T w := by
  have hSup {f g : Torus2 → E} :
      (⨆ x, ‖(f - g) x‖ₑ) ≤ (⨆ x, ‖f x‖ₑ) + (⨆ x, ‖g x‖ₑ) := by
    refine iSup_le fun x => ?_
    have h := ENNReal.ofReal_le_ofReal (norm_sub_le (f x) (g x))
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      ofReal_norm] at h
    exact h.trans (add_le_add (le_iSup (fun x => ‖f x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))
  have hWt {s b : ℝ} (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (min (s ^ ((κ + b) / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (b / 2)) 1) :=
    ENNReal.ofReal_le_ofReal (min_le_min
      (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT) (by linarith)) le_rfl)
  unfold covHolderNormOf
  simp only [neg_neg, neg_zero, zero_add, zero_div]
  refine max_le ?_ ?_
  · refine iSup₂_le fun s hs => ?_
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ (κ / 2)) 1)))
      (hSup (f := v s) (g := w s))
    rw [mul_add] at h
    have hw : ENNReal.ofReal (min (s ^ (κ / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (0 : ℝ)) 1) := by
      simpa only [add_zero, zero_div] using hWt (b := 0) hs
    exact h.trans (add_le_add
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs (mul_le_mul' hw le_rfl)))))
  · refine iSup₂_le fun s hs => ?_
    have hsum : (∑ i : Fin 2, ⨆ x, ‖D s i ((v - w) s) x‖ₑ) ≤
        (∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ) + (∑ i : Fin 2, ⨆ x, ‖D s i (w s) x‖ₑ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hD s hs i]; exact hSup
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1))) hsum
    rw [mul_add] at h
    exact h.trans (add_le_add
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs
        (mul_le_mul' (hWt (b := 1) hs) le_rfl)))))

/-- Internal (#98; J7). Combine the admissible datum and order-zero remainder norms. -/
private theorem adjacent_propagation_pair_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hUnique : ∀ {u₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T u₀ w →
      EqOn v w (Ioc 0 T))
    (hSub : ∀ {u₀ v₀ v w},
      IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T v₀ w →
      IsPropagationFrom L κ T (u₀ - v₀) (v - w) ∧
        ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s))
    {u U : TestDual E} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤) :
    let N := fun α u₀ => ⨅ v, ⨅ _ : IsPropagationFrom L κ T u₀ v, covHolderNormOf D α T v
    N (-κ) u ≤ P → N 0 (u - U) ≤ Q → N (-κ) U + N (-κ) u ≤ P + Q + P := by
  intro N hu hR
  have hEx {α u₀ Bnd} (hFin : Bnd ≠ ⊤) (hN : N α u₀ ≤ Bnd) :
      ∃ v, IsPropagationFrom L κ T u₀ v := by
    by_contra h
    have he : N α u₀ = ⊤ := iInf_eq_top.2 fun v =>
      iInf_eq_top.2 fun hv => (h ⟨v, hv⟩).elim
    exact hFin (top_le_iff.mp (he ▸ hN))
  obtain ⟨v, hv⟩ := hEx hP hu
  obtain ⟨w, hw⟩ := hEx hQ hR
  have hEq {α u₀ v} (hv : IsPropagationFrom L κ T u₀ v) :
      N α u₀ = covHolderNormOf D α T v := by
    change (⨅ v', ⨅ _ : IsPropagationFrom L κ T u₀ v', covHolderNormOf D α T v') = _
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw => (covHolderNormOf_congr_Ioc D α T (hUnique hv hw)).le
  obtain ⟨hS, hD⟩ := hSub hv hw
  rw [sub_sub_cancel] at hS
  have hB := adjacent_norm_sub_internal hκ hT hD
  rw [← hEq hS, ← hEq hv, ← hEq hw] at hB
  exact add_le_add (hB.trans (add_le_add hu hR)) hu

/-- Internal (#98; J7). Both incoming linear fields are controlled by subtraction. -/
private theorem adjacent_rough_pairs_internal (S : YMHSetting n 𝔤 V)
    {κ ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (hκ : 0 < κ) (hκ₂ : κ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    {u U : TestDual Conn} {z Z : TestDual V} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤)
    (hu : globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P)
    (hz : globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P)
    (hU : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ A (u - U) ≤ Q)
    (hZ : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ A (z - Z) ≤ Q) :
    globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A U +
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P + Q + P ∧
    globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A Z +
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P + Q + P := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hSmoothA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torusLift_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hT : 0 < T := ENNReal.toReal_pos
    ((timeScale_pos S r γ₀ hε hδ hSmoothA).ne')
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hT₁ : T ≤ 1 := le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A 0)))
    ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBs (s : ℝ) (hs : s ∈ Ioc 0 T) := contDiff_torusLift_slice hBI.1 (Ioc_subset_Icc_self hs)
  constructor
  · simp only [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB] at hu hU ⊢
    refine adjacent_propagation_pair_internal hκ.le hT₁ (L := fun s => covLapCurv S S.bracket (B s))
      (D := fun s i => covDOneForm S.bracket (B s) i) ?_ ?_ hP hQ hu hU
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₂ hT hT₁ hBI
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨adjacent_curvPropagation_sub_internal S hκ hBs hv hw, ?_⟩
      intro s hs i
      funext x
      apply PiLp.ext
      intro j
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hv' := p.contDiff.comp (contDiff_torusLift_slice hv.1.1 hs)
      have hw' := p.contDiff.comp (contDiff_torusLift_slice hw.1.1 hs)
      change covD S.bracket (B s) i (fun y => v s y j - w s y j) x =
        covD S.bracket (B s) i (fun y => v s y j) x -
          covD S.bracket (B s) i (fun y => w s y j) x
      exact congrFun (covD_sub_of_contDiff S.bracket (B s)
        (hv'.of_le (by simp)) (hw'.of_le (by simp)) i) x
  · simp only [adjacent_global_higgs_eq_internal S hB] at hz hZ ⊢
    obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) hBI.1
    have hInit := restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBI
      (hRep 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨W', hW', _, hRep'⟩ := hInit.1.2.2
    refine adjacent_propagation_pair_internal hκ.le hT₁ (L := fun s => covLap (higgsAct S) (B s))
      (D := fun s i => covD (higgsAct S) (B s) i) ?_ ?_ hP hQ hz hZ
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hInit.1.2.1
        ⟨W', hW', hRep'⟩ hInit.2.1 hInit.2.2
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨IsCovHeatPropagation.sub hκ hBs hv hw, fun s hs i => ?_⟩
      exact covD_sub_of_contDiff (higgsAct S) (B s)
        ((contDiff_torusLift_slice hv.1.1 hs).of_le (by simp))
        ((contDiff_torusLift_slice hw.1.1 hs).of_le (by simp)) i

/-- Internal (#98; J7). The incoming horizon bound absorbs both C4 loss powers. -/
private theorem adjacent_remainder_power_internal {t H D K e b q : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (hH : 0 ≤ H) (hD : 0 < D) (hK : 0 ≤ K) (hb : 0 < b)
    (hScale : t ≤ D * H ^ (1 / 10 : ℝ)) (he : q ≤ e - 10 * b) :
    K * t ^ e * (t ^ (-b) + H ^ (-b)) ≤ K * (1 + D ^ (10 * b)) * t ^ q := by
  have htD := div_pos ht hD
  have hLow : (t / D) ^ (10 : ℝ) ≤ H := by
    apply (Real.le_rpow_inv_iff_of_pos htD.le hH (by norm_num)).mp
    rw [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
    exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hScale)
  have hHinv : H ^ (-b) ≤ D ^ (10 * b) * t ^ (-(10 * b)) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos htD _) hLow (neg_nonpos.mpr hb.le))
      |>.trans_eq ?_
    rw [← Real.rpow_mul htD.le, Real.div_rpow ht.le hD.le, div_eq_mul_inv,
      ← Real.rpow_neg hD.le, mul_neg, neg_neg, mul_comm]
  have he₁ : q ≤ e - b := by linarith
  have hA : t ^ e * t ^ (-b) ≤ t ^ q := by
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ he₁
  have hB : t ^ e * t ^ (-(10 * b)) ≤ t ^ q := by
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ he
  calc
    _ ≤ K * (t ^ e * t ^ (-b) + D ^ (10 * b) * (t ^ e * t ^ (-(10 * b)))) := by
      rw [mul_assoc, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hHinv (by positivity)).trans_eq (by ring))) hK
    _ ≤ K * (t ^ q + D ^ (10 * b) * t ^ q) := mul_le_mul_of_nonneg_left
      (add_le_add hA (mul_le_mul_of_nonneg_left hB (by positivity))) hK
    _ = _ := by ring

/-- Internal (#98; J7). Pointwise endpoint sizes control the smooth energy by a power. -/
private theorem adjacent_endpoint_energy_internal (S : YMHSetting n 𝔤 V)
    {t p M r γ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 0 < M)
    (hp : p ≤ 1 / 2) (hγ : γ ∈ Ioo (4 : ℝ) 5)
    {A : Torus2 → Conn} {Φ : Torus2 → V}
    (hF : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ≤
      ENNReal.ofReal (M * t ^ (-2 : ℝ)))
    (h4 : eLpNorm Φ 4 volume ≤ ENNReal.ofReal (M * t ^ (-p)))
    (hr : eLpNorm Φ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (M * t ^ (-p))) :
    covEnergy S r γ 3 A Φ ≤ ENNReal.ofReal ((M ^ 2 + M ^ γ + M ^ (3 : ℝ) + 10) * t ^ (-4 : ℝ)) := by
  have hPow {X : ℝ≥0∞} {q b : ℝ} (hq : 0 ≤ q) (hb : (-4 : ℝ) ≤ b * q)
      (hX : X ≤ ENNReal.ofReal (M * t ^ b)) :
      X ^ q ≤ ENNReal.ofReal (M ^ q * t ^ (-4 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hX hq).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM (Real.rpow_pos_of_pos ht _)),
      Real.mul_rpow hM.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hb) (by positivity))
  have hF' := hPow (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (-4 : ℝ) ≤ -2 * 2) hF
  have h4' := hPow (by linarith [hγ.1] : 0 ≤ γ)
    (show (-4 : ℝ) ≤ -p * γ by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ γ by linarith [hγ.1]), hγ.2])
    h4
  have hr' := hPow (by norm_num : (0 : ℝ) ≤ 3)
    (show (-4 : ℝ) ≤ -p * 3 by linarith) hr
  have hOne : 1 ≤ t ^ (-4 : ℝ) := by
    nth_rw 1 [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hTen : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * t ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold covEnergy
  rw [← ENNReal.rpow_two, ← Real.rpow_two]
  refine (add_le_add (add_le_add (add_le_add hF' h4') hr') hTen).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

/-- Internal (#98; J7). The cap and smooth horizons satisfy the needed comparisons. -/
private theorem adjacent_cap_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (b : RestartState S ϰ a ε δ γ₀)
    (B : ℝ → Torus2 → Conn) (hB : IsSmoothYMFlowFrom S b.val.1.Aplus B) :
    let T := (stateCap S ϰ a ε δ γ₀ b : ℝ)
    let X := timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus
    let Y := timeScale2 S ε b.val.1.Aplus
    T ≤ X.toReal ∧ T ≤ Y.toReal ∧ T ≤ min δ ε ∧ T ≤ (min X Y).toReal := by
  intro T X Y
  have hX : X ≤ ENNReal.ofReal ε := AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _
  have hXδ : X ≤ ENNReal.ofReal δ := AdmissibleRestart.timeScale1_le_ofReal_delta S _ _ _ _ _ _
  have hY : Y ≤ 1 := timeScale2_le_one_of_isSmoothYMFlowFrom S ε hB
  have hT : T = (min (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).toReal := by
    dsimp only [T, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  rw [hT]
  have hx := (min_le_left (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).trans (min_le_left _ _)
  have hy := (min_le_left (min X Y) (ENNReal.ofReal ((b.val.2 : ℝ)⁻¹))).trans (min_le_right _ _)
  exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX) hx,
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hY) hy,
    le_min ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans hXδ)).trans_eq
      (ENNReal.toReal_ofReal hδ)) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hx.trans hX)).trans_eq (ENNReal.toReal_ofReal hε)),
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((min_le_left _ _).trans hX))
      (min_le_left _ _)⟩

/-! ## Bounds along a modified run -/

/-- Increase the coefficient in the ordinary adjacent-slab rows. -/
private theorem adjacent_basicBounds_mono {S : YMHSetting n 𝔤 V}
    {ϰ a ε δ γ₀ C C' : ℝ} {T τ : ℝ≥0} {L : ℕ} {d : Prepared S} {z : Split 𝔤 V}
    {U : TestDual Conn} {Z : TestDual V} (hC : C ≤ C')
    (h : OrdinaryBasicBounds S ϰ a ε δ γ₀ C T τ L d z U Z) :
    OrdinaryBasicBounds S ϰ a ε δ γ₀ C' T τ L d z U Z := by
  obtain ⟨hCurv, hL2, hDiss, hTime, hScale, hConn, hHiggs, hRemConn, hRemHiggs⟩ := h
  exact ⟨fun s hs => (hCurv s hs).trans hC,
    fun s hs => (hL2 s hs).trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    hDiss.trans (mul_le_mul_of_nonneg_right hC (le_min (by positivity) ENNReal.toReal_nonneg)),
    hTime.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl),
    hScale.trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    hConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hRemConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))),
    hRemHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity)))⟩

/-- Internal (#98; TeX L14449–14484). Prepared-slab estimates and adjacent-slab bounds
for the actual modified endpoint and its selected linear fields. -/
theorem modifiedBasicGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedBasicGoal.{uLaw, _, _} S := by
  unfold modifiedBasicGoal ForModifiedRuns
  intro χ hχ
  have hTransfer := transferExpansionGoal_internal_thm.{uLaw, _, _} S
  have hRemainder := modifiedRemainderGoal_internal_thm.{uLaw, _, _} S
  have hOrdBasic := ordinaryAdjacentBasic_uniform_internal_thm S χ hχ
  have hOrdRem := closedStepRemaindersAtThreshold_internal_thm S χ hχ
  have hScale := ordinary_endpoint_scale_internal_thm S
  unfold transferExpansionGoal ForModifiedRuns at hTransfer
  unfold modifiedRemainderGoal ForModifiedRuns at hRemainder
  unfold ordinary_endpoint_scale_internal at hScale
  specialize hTransfer χ hχ
  specialize hRemainder χ hχ
  filter_upwards [eventually_ge_atTop (0 : ℝ), adjacent_prepared_endpoint_internal S,
    hTransfer, hRemainder, hOrdBasic, hOrdRem] with
    C₀ hC₀ hEndpoint hTransfer hRemainder hOrdBasic hOrdRem
  filter_upwards [adjacent_parameters_internal, hScale, hTransfer, hRemainder,
    hOrdBasic, hOrdRem] with γ₀ hParam hScale hTransfer hRemainder hOrdBasic hOrdRem
  obtain ⟨hγgt, _, hParam⟩ := hParam
  have hγ₀ : 0 < γ₀ := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < 5 by norm_num), hScale,
    hTransfer, hRemainder] with γ₁ hγ hScale hTransfer hRemainder
  filter_upwards [hParam, hTransfer, hRemainder, hOrdBasic, hOrdRem] with
    a hParam hTransfer hRemainder hOrdBasic hOrdRem
  obtain ⟨ha, ha₁, hParam⟩ := hParam
  filter_upwards [hParam, hEndpoint, hScale, hTransfer, hRemainder, hOrdBasic, hOrdRem,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with
    ϰ hp hEndpoint hScale hTransfer hRemainder hOrdBasic hOrdRem hϰ
  obtain ⟨hκ, hκ₂, hd, hda, hr, hSmallA, hSmallR, hrκ, hRough, hExp⟩ := hp
  obtain ⟨e, he, M₀, hM₀, hEndpoint⟩ :=
    hEndpoint ha.le hγ₀ hd.le (hda.trans ha₁.le) hSmallA hSmallR hrκ hRough
  obtain ⟨eOrd, heOrd, hOrdBasic⟩ := hOrdBasic
  obtain ⟨eRem, heRem, Kord, hKord, hOrdRem⟩ := hOrdRem
  obtain ⟨c₄T, cᵣT, hc₄T, hcᵣT, hTransfer⟩ := hTransfer
  obtain ⟨c₄R, cᵣR, hc₄R, hcᵣR, hRemainder⟩ := hRemainder
  refine ⟨min c₄T c₄R, min cᵣT cᵣR, lt_min hc₄T hc₄R, lt_min hcᵣT hcᵣR, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨KT, hKT, hTransfer⟩ := hTransfer c₄
    ⟨hc₄.1, hc₄.2.trans (min_le_left _ _)⟩
    cᵣ ⟨hcᵣ.1, hcᵣ.2.trans (min_le_left _ _)⟩ Krough hKrough
  obtain ⟨KR, hKR, hRemainder⟩ := hRemainder c₄
    ⟨hc₄.1, hc₄.2.trans (min_le_right _ _)⟩
    cᵣ ⟨hcᵣ.1, hcᵣ.2.trans (min_le_right _ _)⟩ Krough hKrough
  refine ⟨max KT KR, hKT.trans_le (le_max_left _ _), ?_⟩
  intro Kmid hKmid
  obtain ⟨eT, heT, hTransfer⟩ := hTransfer Kmid ((le_max_left _ _).trans hKmid)
  obtain ⟨eR, heR, hRemainder⟩ := hRemainder Kmid ((le_max_right _ _).trans hKmid)
  let e₀ := min (min e (1 / 2)) (min (min eT eR) (min eOrd eRem))
  refine ⟨e₀, ⟨lt_min (lt_min he (by norm_num))
    (lt_min (lt_min heT.1 heR.1) (lt_min heOrd heRem)),
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans heT.2⟩, ?_⟩
  intro ε hε
  have hεBounds : (ε ≤ e ∧ ε ≤ 1 / 2) ∧ (ε ≤ eT ∧ ε ≤ eR) ∧ (ε ≤ eOrd ∧ ε ≤ eRem) := by
    simpa only [e₀, le_min_iff] using hε.2
  obtain ⟨⟨hεe, hεhalf⟩, ⟨hεT, hεR⟩, hεOrd, hεRem⟩ := hεBounds
  obtain ⟨changeT, hchangeT, hTransfer⟩ := hTransfer ε ⟨hε.1, hεT⟩
  obtain ⟨changeR, hchangeR, hRemainder⟩ := hRemainder ε ⟨hε.1, hεR⟩
  refine ⟨max changeT changeR, hchangeT.trans_le (le_max_left _ _), ?_⟩
  intro Cchange hChange
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  obtain ⟨δT, hδT, Ctransfer, hTransfer⟩ := hTransfer Cchange ((le_max_left _ _).trans hChange)
  obtain ⟨δR, hδR, Krem, hRemainder⟩ := hRemainder Cchange ((le_max_right _ _).trans hChange)
  refine ⟨min δT δR, lt_min hδT hδR, ?_⟩
  obtain ⟨COrd, hCOrd, hOrdBasic⟩ := hOrdBasic ε ⟨hε.1, hεOrd⟩ γ₁ Krough (min δT δR) Kord
    hγ.1 hKrough (lt_min hδT hδR) hKord
  let κ := kappaOf ϰ
  let b := deltaLossOf ϰ
  let r := rOf ϰ
  let p := γ₀⁻¹ + r⁻¹ + b
  let q := max 1 ((volume : Measure Torus2) univ).toReal * M₀
  let M := max q (Real.sqrt (max 1 Ctransfer))
  let K := M ^ 2 + M ^ γ₁ + M ^ (3 : ℝ) + 10
  let remainderConstant := max 1 (Krem (2 * b))
  have hp : 0 < p := by dsimp [p, r, b]; positivity
  have hp₁ : p ≤ 1 / 2 := by dsimp only [p, r, b]; linarith
  have hM : 0 < M :=
    (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM₀).trans_le (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  have hRemainderPos : 0 < remainderConstant := zero_lt_one.trans_le (le_max_left _ _)
  have hεPos := hε.1
  have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
  obtain ⟨Dscale, hDscale, hScale⟩ := hScale hK hεPos
  let J := remainderConstant * (1 + Dscale ^ (10 * b))
  let C := 2 + 2 / a + max 1 (Real.sqrt ((2 * b)⁻¹)) + M ^ (1 / 2 : ℝ) +
    M₀ ^ p⁻¹ + Dscale + J + 2 + COrd
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCa₀ : 0 ≤ 2 / a := by positivity
  have hCb₀ : 0 ≤ max 1 (Real.sqrt ((2 * b)⁻¹)) := by positivity
  have hCF₀ : 0 ≤ M ^ (1 / 2 : ℝ) := by positivity
  have hCH₀ : 0 ≤ M₀ ^ p⁻¹ := by positivity
  have hCa : 2 / a ≤ C := by dsimp only [C]; linarith
  have hCb : max 1 (Real.sqrt ((2 * b)⁻¹)) ≤ C := by dsimp only [C]; linarith
  have hCF : M ^ (1 / 2 : ℝ) ≤ C := by dsimp only [C]; linarith
  have hCH : M₀ ^ p⁻¹ ≤ C := by dsimp only [C]; linarith
  have hCD : Dscale ≤ C := by dsimp only [C]; linarith
  have hCJ : 2 + J ≤ C := by dsimp only [C]; linarith
  have hC₂ : 2 ≤ C := by dsimp only [C]; linarith
  have hOrdC : COrd ≤ C := by dsimp only [C]; linarith
  have hβ : 2 * b < 1 - lambdaOf ϰ := by
    dsimp only [b]
    linarith [mul_pos (show (0 : ℝ) < 100 by norm_num) ha,
      inv_pos.mpr hγ₀, show 0 < lambda2Of ϰ from hϰ.1]
  refine ⟨C, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW hNull L₀ hL₀ z hz hAneg hHneg R hRun
  have hδPos := hδ.1
  have hTrows := (hTransfer ρ hρ δ ⟨hδPos, hδ.2.trans (min_le_left _ _)⟩ D E hOrd P 𝓕 W
    hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).2
  have hRrows := (hRemainder ρ hρ δ ⟨hδPos, hδ.2.trans (min_le_right _ _)⟩ D E hOrd P 𝓕 W
    hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).2
  obtain ⟨_, _, _, hPrepare, _, _, hEm, hFull, hPath⟩ := hOrd
  refine ⟨hC, fun m => Eventually.of_forall fun x => (hPrepare (R.state m x)).2.1, fun m => ?_⟩
  have hSection (b : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ y ∂(P.map (testedWienerPath W)), (b, y) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW b)
  have hHit : ∀ᵐ x ∂P, R.runInput W m x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae (R.stop m) (clock_ne_top hRun.1 m)
      (hRun.1.2.2.2.1 m).1 hEm (Eventually.of_forall hSection)
  have hWhole := (hRun.2.1 m).2.2.2.2.2.2.2.2.2
  filter_upwards [hRun.1.2.2.2.2 m, hTrows m, hRrows m, hWhole, hHit] with x hx hTx hRx hWhole hmem
  dsimp only
  let i := R.runInput W m x
  let τ := R.τNN D W (m + 1) x
  let t : ℝ := τ
  let b₁ := R.state m x
  let b₂ := R.state (m + 1) x
  let z₂ := b₂.val.1
  let d₁ := D.base.plan b₁
  let d₂ := D.base.plan b₂
  let T₁ := R.TNN (m + 1) x
  let T₂ := R.TNN (m + 1 + 1) x
  let U := endpointLinear D k i
  let Z := (D.base.path i).Z τ
  obtain ⟨hτ, hτT, _, hCert, hClosed, _, _, _, hNext, hSplit, _, _⟩ := hx
  obtain ⟨hP₁, hS₁, hW₁, _, _⟩ := hPrepare b₁
  obtain ⟨hP₂, hS₂, hW₂, _, _⟩ := hPrepare b₂
  have ht : 0 < t := NNReal.coe_pos.mpr hτ
  have htT : t ≤ (T₁ : ℝ) := NNReal.coe_le_coe.mpr hτT
  have hEndpointEq : z₂ = modifiedSplitAt D k i τ :=
    (congrArg (fun b : RestartState S ϰ a ε δ γ₀ => b.val.1) hNext).trans hSplit
  by_cases hActive : plannedHalf D k i.1 ≠ 0 ∧ τ = T₁
  swap
  · let w := shiftNoise W (R.t m) x
    have hw : RegularNoisePath w :=
      ⟨hW.isDistribution_shiftNoise (R.t m) x, hW.continuous_shiftNoise (R.t m) x⟩
    have hFacts := (hPath b₁ w hw hmem).2.2.2.2.1
    obtain ⟨hInitial, hLoss, hHiggsSplit, hHiggsData, _⟩ := hS₁
    have hWeight : roughDataWeightOf ϰ ≤ 1 := by
      change 2 * kappaOf ϰ ≤ 1
      linarith
    have hLossτ := ((lossFactor_mono_time S hC₀ hWeight _ htT).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT hd.le))
    have hHiggsτ := ((max_le_max le_rfl
      (covHolderNorm_le_of_horizon_le (higgsAct S) htT d₁.B d₁.Hrough)).trans hHiggsData).trans
      (ENNReal.ofReal_le_ofReal
        (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htT (inv_nonneg.mpr hγ₀.le)))
    obtain ⟨u, huClosed, huRem⟩ := hOrdRem ε ⟨hεPos, hεRem⟩ δ hδPos ρ hρ b₁.property
      hτ hτT hP₁.1 (hInitial.mono_horizon ht htT) hLossτ hHiggsSplit hHiggsτ hFacts hCert
    obtain ⟨_, _, huU, huZ, huState⟩ := closedRestart_eqOn_internal_thm S hκ hκ₂ hτ hτT
      hP₁.1 hClosed huClosed t ⟨ht, le_rfl⟩
    have hz₂ : z₂ = u.state t := by
      rw [hEndpointEq, modifiedSplitAt, ite_eq_right (fun h => hActive ⟨h.1, h.2.1⟩)]
      exact huState
    have hU : U = u.U t := by
      unfold U endpointLinear
      exact (ite_eq_right hActive).trans huU
    change OrdinaryBasicBounds S ϰ a ε δ γ₀ C T₂ τ b₂.val.2 d₂ z₂ U Z
    rw [hU, show Z = u.Z t from huZ]
    exact adjacent_basicBounds_mono hOrdC (hOrdBasic ρ hρ δ hδ (b₁ := b₁) (b₂ := b₂)
      hτ hτT hP₁ hP₂ (hPrepare b₁).2.1 hS₂ hW₁ hW₂ huClosed hz₂ (huRem (2 * b) le_rfl hβ))
  let H := (min (timeScale1 S ε δ r γ₀ z₂.Aplus z₂.Hplus) (timeScale2 S ε z₂.Aplus)).toReal
  let H₀ := (min (timeScale1 S ε δ r γ₀ z₂.Aplus 0) (timeScale2 S ε z₂.Aplus)).toReal
  obtain ⟨_, _, _, _, hBs₁, _⟩ := hP₁.1
  obtain ⟨_, _, _, _, hBs₂, _, _, _, hB₂, _⟩ := hP₂.1
  have hCap₁ := adjacent_cap_internal S hεPos.le hδPos.le b₁ d₁.Bplus hBs₁
  have hCap₂ := adjacent_cap_internal S hεPos.le hδPos.le b₂ d₂.Bplus hBs₂
  have htMin := htT.trans hCap₁.2.2.1
  have ht₁ : t ≤ 1 := (htMin.trans (min_le_right _ _)).trans hε₁
  have hT₂ : 0 < (T₂ : ℝ) := hB₂.1.1
  have hT₂H : (T₂ : ℝ) ≤ H := hCap₂.2.2.2
  have hH : 0 < H := hT₂.trans_le hT₂H
  have hH₁ : H ≤ 1 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _))).trans ?_
    rwa [ENNReal.toReal_ofReal hεPos.le]
  have hH₀ : H ≤ H₀ := ENNReal.toReal_mono
    (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _)
    (min_le_min (timeScale1_le_timeScale1_zero S _ _ _ _ _ _) le_rfl)
  have hSlabBounds := adjacent_smooth_bounds_internal S ha hd hεPos hεhalf
    hT₂ hT₂H hH₁ b₂.property.2.1 hBs₂
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _)) (min_le_left _ _))
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (timeScale2_le_one_of_isSmoothYMFlowFrom S ε hBs₂)) (min_le_right _ _))
  have hState := hClosed.2.2.2.2.2.2.2 t ⟨ht, le_rfl⟩
  have hΦ₂ : z₂.Hplus = d₁.H t := by
    rw [hEndpointEq, modifiedSplitAt]
    split <;> exact hState.2.1
  obtain ⟨_, hΦ⟩ := hEndpoint ht htT
    ((hCap₁.2.2.1.trans (min_le_right _ _)).trans hεe) hP₁.1 hS₁
  have hΦ' : ∀ x, ‖z₂.Hplus x‖ ≤ M₀ * t ^ (-p) := hΦ₂ ▸ hΦ
  have hFreal : ENNReal.ofReal (curvatureL2 S z₂.Aplus) ≤ ENNReal.ofReal (M * t ^ (-2 : ℝ)) := by
    have hSq := (hTx hActive.1 hActive.2).2
    rw [← (hWhole hActive.2).1] at hSq
    rw [← show t = R.T (m + 1) x from congrArg (fun s : ℝ≥0 => (s : ℝ)) hActive.2] at hSq
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp
    refine hSq.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-2 : ℝ)), ← Real.rpow_mul ht.le]
    norm_num
    have hSqrt : Real.sqrt (max 1 Ctransfer) ≤ M := le_max_right _ _
    have hCtransfer : Ctransfer ≤ M ^ 2 := (le_max_right _ _).trans
      ((Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2))
    exact mul_le_mul_of_nonneg_right hCtransfer (by positivity)
  have hFenn : eLpNorm (fun y => twoFormNorm (curvature S z₂.Aplus y)) 2 volume ≤
      ENNReal.ofReal (M * t ^ (-2 : ℝ)) := by
    have hFinite := (eLpNorm_twoFormNorm_curvature_lt_top S
      (A := z₂.Aplus) (b₂.property.2.1.of_le (by simp))).ne
    simpa only [curvatureL2, ENNReal.ofReal_toReal hFinite] using hFreal
  have hΦc : Continuous z₂.Hplus :=
    continuous_of_continuous_comp_torusProj b₂.property.2.2.1.continuous
  have hΦenn (v : ℝ≥0∞) (hv : 1 ≤ v) :
      eLpNorm z₂.Hplus v volume ≤ ENNReal.ofReal (M * t ^ (-p)) := by
    refine (adjacent_eLpNorm_internal hΦc hv hΦ').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hr₁ : 1 ≤ r := by
    have h := (div_le_iff₀ hr).mp hrκ
    by_contra! hn
    have hh := mul_le_mul hκ₂.le hn.le hr.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have htScale : t ≤ Dscale * H ^ (1 / 10 : ℝ) :=
    hScale hδPos ⟨ht, by simpa only [min_comm] using htMin⟩ b₂.property.2.1 hΦc
      (adjacent_endpoint_energy_internal S ht ht₁ hM hp₁ hγ hFenn
        (hΦenn 4 (by norm_num)) (hΦenn _ (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr₁)))
  have hFinverse := adjacent_inverse_internal ht hM (by norm_num : (0 : ℝ) < 2) hFreal
  have hHenn : (⨆ x, ‖z₂.Hplus x‖ₑ) ≤ ENNReal.ofReal (M₀ * t ^ (-p)) := by
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hΦ' x)
  have hHinverse := adjacent_inverse_internal ht hM₀ hp hHenn
  have hRem := (hRx (2 * b) le_rfl hβ).1
  unfold RemainderAtSplit at hRem
  simp only [b, sub_self] at hRem
  have hRA : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ z₂.Aplus
      (z₂.Aminus - U) ≤ ENNReal.ofReal (J * t ^ (100 * a)) := by
    refine hRem.1.trans (ENNReal.ofReal_le_ofReal ?_)
    change Krem (2 * b) * t ^ _ * (t ^ (-(2 * b) / 2) + H₀ ^ (-(2 * b) / 2)) ≤ _
    rw [show -(2 * b) / 2 = -b by ring]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) (by positivity)).trans ?_
    exact adjacent_remainder_power_internal ht ht₁ ENNReal.toReal_nonneg hDscale hRemainderPos.le hd
      (htScale.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hH.le hH₀ (by norm_num)) hDscale.le)) hExp
  have hRH : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ z₂.Aplus
      (z₂.Hminus - Z) ≤ ENNReal.ofReal (J * t ^ (100 * a)) := by
    refine hRem.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hRJ : Krem (2 * b) ≤ J := (le_max_right 1 _).trans
      (le_mul_of_one_le_right hRemainderPos.le (le_add_of_nonneg_right (by positivity)))
    have hPow : t ^ ((1 - lambdaOf ϰ - 2 * b) / 2 - γ₀⁻¹ - lambda2Of ϰ) ≤
        t ^ (100 * a) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by dsimp only [b]; linarith)
    exact mul_le_mul hRJ hPow (Real.rpow_nonneg ht.le _) hJ.le
  let L : ℝ := b₂.val.2
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact_mod_cast b₂.property.1
  have hLpow : (b₂.val.2 : ℝ≥0∞) ^ a = ENNReal.ofReal (L ^ a) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hL)]
  have hPairs := adjacent_rough_pairs_internal S hBs₂ hκ hκ₂ hεPos hε₁ hδPos
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (b₂.property.2.2.2.1.trans_eq hLpow) (b₂.property.2.2.2.2.trans_eq hLpow) hRA hRH
  have hPairBudget : ENNReal.ofReal (L ^ a) + ENNReal.ofReal (J * t ^ (100 * a)) +
      ENNReal.ofReal (L ^ a) ≤ ENNReal.ofReal (C * L ^ a) := by
    have hL₁ : 1 ≤ L ^ a := Real.one_le_rpow hL ha.le
    have htPow : t ^ (100 * a) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by positivity)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ L ^ a + J * L ^ a + L ^ a := by gcongr; exact htPow.trans hL₁
      _ = (2 + J) * L ^ a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCJ (by positivity)
  have hRemBudget : ENNReal.ofReal (J * t ^ (100 * a)) ≤
      ENNReal.ofReal (C * t ^ (100 * a)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, hPairs.1.trans hPairBudget, hPairs.2.trans hPairBudget,
    hRA.trans hRemBudget, hRH.trans hRemBudget⟩
  · intro s hs
    have h_curv := adjacent_prepared_curvatures_internal S hC₀ ha.le hd.le hP₂.1 hS₂ s hs
    have hs₁ : s ≤ 1 := (hs.2.trans hT₂H).trans hH₁
    have hSup₁ : (⨆ x, twoFormNorm (curvature S (d₂.Bplus s) x)) ≤ s ^ (-1 - a) :=
      ciSup_le fun x => (h_curv x).1
    have hSup₂ : (⨆ x, twoFormNorm (curvature S (d₂.B s) x)) ≤ s ^ (-1 - a) :=
      ciSup_le fun x => (h_curv x).2.trans
        (Real.rpow_le_rpow_of_exponent_ge hs.1 hs₁ (by linarith))
    calc
      _ ≤ s ^ (1 + a) * (s ^ (-1 - a) + s ^ (-1 - a)) :=
        mul_le_mul_of_nonneg_left (add_le_add hSup₁ hSup₂) (Real.rpow_nonneg hs.1.le _)
      _ = 2 := by rw [← two_mul, mul_left_comm, ← Real.rpow_add hs.1,
          show 1 + a + (-1 - a) = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ C := hC₂
  · exact fun s hs => (hSlabBounds.1 s hs).trans (mul_le_mul_of_nonneg_right hCa (by positivity))
  · exact hSlabBounds.2.trans (mul_le_mul_of_nonneg_right hCb
      (le_min (by positivity) ENNReal.toReal_nonneg))
  · rw [mul_min, mul_min]
    refine le_min ?_ (le_min ?_ ?_)
    · exact (ENNReal.ofReal_le_ofReal htMin).trans
        (le_mul_of_one_le_left' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)))
    · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] at hCF
      simpa only [show -(2 : ℝ)⁻¹ = -1 / 2 by norm_num] using
        hFinverse.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCF) le_rfl)
    · exact hHinverse.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCH) le_rfl)
  · exact htScale.trans (mul_le_mul_of_nonneg_right hCD (by positivity))

end YangMillsGlobal.Modified

end
