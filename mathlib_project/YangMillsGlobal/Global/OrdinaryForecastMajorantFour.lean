/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryForecastMajorantThree

import YangMillsGlobal.Global.OrdinaryForecastMajorant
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
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-! # Deterministic controls on the ordinary forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
/-- Internal (#100; C7). Small exponents for the scalar power comparisons. -/
private theorem forecast_parameters_internal :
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


/-- Internal (#100; C7). Extract the order-zero curvature loss from the Gronwall factor. -/
private theorem forecast_curvNorm_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) {j k : ℕ}
    (hj : j ≤ 2) (hk : k ≤ 10) :
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T j) ^ k ≤
      gronwallPertLoss S C₀ T B 10 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  exact (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S B F 0 T hj) 1) k).trans
    ((pow_le_pow_right₀ hQ hk).trans (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)))

/-- Internal (#100; C7). Curvature is pointwise controlled by the order-zero loss. -/
private theorem forecast_pointwise_internal (S : YMHSetting n 𝔤 V)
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


/-- Internal (#100; C7). Convert initial-class bounds to the deterministic background. -/
private theorem forecast_background_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#100; C7). Bounds from the two deterministic continuity estimates. -/
private theorem forecast_continuity_bounds_internal (S : YMHSetting n 𝔤 V)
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
/-- Internal (#100; C7). The one-form covariant gradient acts componentwise. -/
private theorem forecast_covD_component_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#100; C7). Read a word at a positive endpoint from its continuity norm. -/
private theorem forecast_word_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#100; C7). Curvature and Higgs pointwise bounds at the accepted endpoint. -/
private theorem forecast_endpoint_fields_internal (S : YMHSetting n 𝔤 V)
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
  have hCJet := forecast_word_internal (oneFormAct S.bracket) ht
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
      rw [← forecast_covD_component_internal S.bracket (B t) (hCs.of_le (by simp))]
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
    have h := forecast_word_internal (higgsAct S) ht (mul_nonneg zero_le_two hK.le)
      hB.1 hSol.2.2.1.1 hH [] (by decide) x
    simpa only [covariantDerivativeWord, List.length_nil, Nat.cast_zero, zero_add,
      sub_sub_cancel_left] using h

/-- Internal (#100; C7). A pointwise bound controls every spatial norm of exponent ≥ 1. -/
private theorem forecast_eLpNorm_internal {E : Type*} [NormedAddCommGroup E]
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


/-- Internal (#100; C7). The prepared slab controls both background curvatures. -/
private theorem forecast_prepared_curvatures_internal (S : YMHSetting n 𝔤 V)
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
    simpa only [pow_one] using forecast_curvNorm_le_gronwall_internal S hC₀ D
      (T := (T : ℝ)) (j := 0) (k := 1) (by decide) (by decide)
  intro s hs x
  exact ⟨forecast_pointwise_internal S ha hBs ((hZero d.Bplus).trans
    ((gronwallPertLoss_mono_k S C₀ T d.Bplus (by decide : 10 ≤ 100)).trans hGr)) hs x,
    forecast_pointwise_internal S hd hB.1.2.1 ((hZero d.B).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)) hs x⟩

/-- Internal (#100; C7). The prepared deterministic path meets the endpoint bounds. -/
private theorem forecast_prepared_endpoint_internal (S : YMHSetting n 𝔤 V) :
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
  have hCapCurv := forecast_prepared_curvatures_internal S hC₀ ha hδ hP hSlab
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
  have hBg := isDeterministicBackground_mono_horizon (forecast_background_internal S hB) ht htT
  obtain ⟨C, H, hSol', _, _, hNC', hNH', _⟩ := hEx ht ht₁ hBg hSplit hSmall'
  have hNC'' := hNC'.trans (mul_le_mul' (mul_le_mul' le_rfl hLoss') le_rfl)
  have hNH'' := hNH'.trans (mul_le_mul' (mul_le_mul' le_rfl
    ((forecast_curvNorm_le_gronwall_internal S hC₀ d.B
      (T := t) (j := 1) (k := 2) (by decide) (by decide)).trans hLoss')) le_rfl)
  have hBounds := forecast_continuity_bounds_internal S ht ht₁ hK hr
    (by linarith) hRough hA' hR' hR₂ hNC'' (by simpa only [one_div] using hNH'')
  have heq := hUni ht ht₁ hBg (isDeterministicSystemSol_mono_horizon hSol ht htT) hSol'
    ((deterministicContinuityNorm_mono_horizon _ _ _ _ htT).trans_lt hNC)
    (hBounds.1.trans_lt ENNReal.ofReal_lt_top)
    ((deterministicContinuityNorm_mono_horizon _ _ _ _ htT).trans_lt hNH)
    (hBounds.2.trans_lt ENNReal.ofReal_lt_top) t ⟨ht, le_rfl⟩
  have hFields := forecast_endpoint_fields_internal S ht ht₁ hK hd₁ hBg.1.2.1 hSol'
    (fun x => (hCapCurv t ⟨ht, htT⟩ x).2) hBounds.1 hBounds.2
  exact ⟨fun x => by
    rw [heq.1]
    exact (hFields.1 x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)),
    fun x => by
      rw [heq.2]
      exact (hFields.2 x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))⟩


/-- Internal (#100; C7). Pointwise endpoint sizes control the smooth energy by a power. -/
private theorem forecast_endpoint_energy_internal (S : YMHSetting n 𝔤 V)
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
/-- Internal (#100; C7). The planned endpoint has smooth data and a uniform pointwise budget. -/
theorem ordinaryForecastEndpoint_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    let p := γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ
    0 < ϰ ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ ≤ 1 / 128 ∧
      4 ≤ rOf ϰ ∧ p ≤ 1 / 2 ∧ γ₁ ∈ Ioo 4 5 ∧ γ₁ - 2 ≤ γ₀ ∧
      ∃ e > (0 : ℝ), ∃ M > (0 : ℝ),
        ∀ {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S},
          0 < T → (T : ℝ) ≤ e → IsPrepared S ϰ T z d →
          PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
          let zstar := plannedSplit d T
          ContDiff ℝ (⊤ : ℕ∞) (zstar.Aplus ∘ torusProj) ∧
          ContDiff ℝ (⊤ : ℕ∞) (zstar.Hplus ∘ torusProj) ∧
          (∀ x, twoFormNorm (curvature S zstar.Aplus x) ≤ M * (T : ℝ) ^ (-2 : ℝ)) ∧
          (∀ x, ‖zstar.Hplus x‖ ≤ M * (T : ℝ) ^ (-p)) := by
  filter_upwards [forecast_prepared_endpoint_internal S] with C₀ hEndpoint
  filter_upwards [forecast_parameters_internal] with γ₀ hParam
  obtain ⟨hγ, _, hParam⟩ := hParam
  have hγp : 0 < γ₀ := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < min 5 (γ₀ + 2) from
    lt_min (by norm_num) (by linarith))] with γ₁ hγ₁
  filter_upwards [hParam, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 128 by norm_num)]
    with a ha ha'
  obtain ⟨ha₀, ha₁, hParam⟩ := ha
  filter_upwards [hParam, hEndpoint, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ϰ hp hEndpoint hϰ
  obtain ⟨_, hκ, hα, hαa, hr, hA, hR, hrκ, hH, _⟩ := hp
  refine ⟨hϰ.1, hα, hαa.trans ha'.2.le, ?_, by linarith,
    ⟨hγ₁.1, hγ₁.2.trans_le (min_le_left _ _)⟩, ?_, ?_⟩
  · have hh : 2 / rOf ϰ ≤ 1 / 2 := hrκ.trans hκ.le
    have hh' := (div_le_iff₀ hr).1 hh
    linarith
  · have hh := hγ₁.2.trans_le (min_le_right _ _)
    linarith
  · obtain ⟨e, he, M, hM, hEnd⟩ :=
      hEndpoint ha₀.le hγp hα.le (hαa.trans ha₁.le) hA hR hrκ hH
    refine ⟨e, he, M, hM, ?_⟩
    intro T z d hT hTe hPrep hSlab zstar
    have hT₀ : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    obtain ⟨hF, hΦ⟩ := hEnd hT₀ le_rfl hTe hPrep hSlab
    obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, _⟩ := hPrep
    have hAt : (T : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) := ⟨hT₀, le_rfl⟩
    exact ⟨(contDiff_torusLift_slice hB.1.2.1.1 hAt).add
      (contDiff_torusLift_slice hSol.2.1.1 hAt),
      contDiff_torusLift_slice hSol.2.2.1.1 hAt, hF, hΦ⟩

/-- Internal (#100; C7). The real value of a cap is bounded by its first time scale. -/
theorem forecast_cap_timeScale1_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (A : Torus2 → Conn) (Φ : Torus2 → V) (L : ℕ) :
    (capOf S ε δ r γ₀ A Φ L : ℝ) ≤ (timeScale1 S ε δ r γ₀ A Φ).toReal := by
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A Φ))
    ((min_le_left _ _).trans (min_le_left _ _))

/-- Internal (#100; C7). The cap is within both the absolute and the step-size ceilings. -/
theorem forecast_cap_le_min_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (A : Torus2 → Conn)
    (Φ : Torus2 → V) (L : ℕ) :
    (capOf S ε δ r γ₀ A Φ L : ℝ) ≤ min ε δ := by
  exact (forecast_cap_timeScale1_internal S A Φ L).trans (le_min
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A Φ)).trans_eq
      (ENNReal.toReal_ofReal hε))
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_delta S ε δ r γ₀ A Φ)).trans_eq
      (ENNReal.toReal_ofReal hδ)))

/-- Internal (#100; C7). An incoming cap is at most the reciprocal of its positive index. -/
theorem forecast_stateCap_le_inv_index_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ : ℝ} (b : RestartState S ϰ a ε δ γ₀) :
    (stateCap S ϰ a ε δ γ₀ b : ℝ) ≤ (b.val.2 : ℝ)⁻¹ := by
  rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ (Nat.cast_nonneg _)

/-- Internal (#100; C7). The exponential of the integrated curvature is at most the
second-order Grönwall loss. -/
private theorem forecast_exp_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ t : ℝ} (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (ht : 0 ≤ t)
    (B : ℝ → Torus2 → Conn) :
    ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ∫ s in (0 : ℝ)..t, ⨆ x, ‖curvature S (B s) x 0 1‖)) ≤
      gronwallPertLoss S C₀ t B 2 :=
  (ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) ht).trans
    ((gronwallFactor_mono_const hC₀ _ _ _).trans (gronwallFactor_le_gronwallPertLoss S C₀ t B 2))

/-- Internal (#100; C7). Spatial integration preserves continuity of the smooth dissipation. -/
private theorem forecast_dissipation_integrable_internal (S : YMHSetting n 𝔤 V)
    {H : ℝ} (hH : 0 < H) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 H) B) :
    IntervalIntegrable (fun s => ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) volume 0 H := by
  refine ContinuousOn.intervalIntegrable_of_Icc hH.le ?_
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc (0 : ℝ) H => ∫ x, ‖covDivCurvature S (B r) x‖ ^ 2)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (r : Icc (0 : ℝ) H) x => ‖covDivCurvature S (B r) x‖ ^ 2)
    (hB.continuous_energy_densities S hH).2 isCompact_univ

/-- Internal (#100; C7). The outgoing curvature prefactor gains a negative power of the
uncapped horizon by estimating total dissipation over that horizon. -/
private theorem forecast_outgoing_gradient_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ ε δ γ₀ t H α : ℝ} {A : Torus2 → Conn} {Φ : Torus2 → V}
    {B : ℝ → Torus2 → Conn}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hα : 0 < α)
    (hε : ε ∈ Icc 0 1) (ht : 0 < t) (htH : t ≤ H)
    (hCap : H ≤ (capOf S ε δ (rOf ϰ) γ₀ A Φ 1 : ℝ))
    (hB : IsSmoothYMFlowFrom S A B)
    (hLoss : lossFactor S C₀ ϰ t B ≤ ENNReal.ofReal (t ^ (-α))) :
    Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ∫ s in (0 : ℝ)..t, ⨆ x, ‖curvature S (B s) x 0 1‖) *
      Real.sqrt (∫ x, ‖covDivCurvature S (B t) x‖ ^ 2) ≤
        ((1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) *
          Real.sqrt ((2 * (2 * α))⁻¹)) * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α) := by
  let E (s : ℝ) := ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2
  let N := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let X := Real.exp (N * ∫ s in (0 : ℝ)..t, ⨆ x, ‖curvature S (B s) x 0 1‖)
  let R := (curvNorm S B (fun s => curvature S (B s)) 0 t 0).toReal
  let Q := (2 * (2 * α))⁻¹
  have hH := ht.trans_le htH
  have hFlow : IsYMFlowOn S (Icc 0 t) B := IsYMFlowOn.mono hB.1 Icc_subset_Ici_self
  have hWhole : IsYMFlowOn S (Icc 0 H) B := IsYMFlowOn.mono hB.1 Icc_subset_Ici_self
  have hBound : ∀ {j : ℕ}, j ≤ 10 →
      gronwallPertLoss S C₀ t B j ≤ ENNReal.ofReal (t ^ (-α)) := fun hj =>
    (gronwallPertLoss_mono_k S C₀ t B hj).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t B).trans hLoss)
  have hX : X ≤ (gronwallPertLoss S C₀ t B 2).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hBound (by decide)))).1 (forecast_exp_le_gronwall_internal S hC₀ ht.le B)
  have hGrow : X * (1 + N * R) ≤ (1 + N) * t ^ (-α) := calc
    _ ≤ (gronwallPertLoss S C₀ t B 2).toReal * (1 + N * R) :=
      mul_le_mul_of_nonneg_right hX (by dsimp [N, R]; positivity)
    _ ≤ (1 + N) * (gronwallPertLoss S C₀ t B 3).toReal :=
      gronwallPertLoss_two_mul_curvatureGradient_loss_le S ht le_rfl hFlow
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound (by decide))).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _))) (by dsimp [N]; positivity)
  have hGrad : Real.sqrt t * Real.sqrt (E t) ≤
      (1 + N * R) * Real.sqrt (∫ s in (0 : ℝ)..t, E s) := by
    rw [← Real.sqrt_mul ht.le]
    simpa only [E, N, R, ← Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
      using sqrt_time_mul_curvatureGradient_energy_le_curvNorm S ht hFlow
  have hE : (∫ s in (0 : ℝ)..t, E s) ≤ Q * H ^ (-1 - 2 * α) :=
    (intervalIntegral.integral_mono_interval le_rfl ht.le htH
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (forecast_dissipation_integrable_internal S hH hWhole)).trans
      (roughJump_smooth_dissipation_internal S hB hε hH (by positivity) hCap)
  have hRoot : Real.sqrt (∫ s in (0 : ℝ)..t, E s) ≤
      Real.sqrt Q * H ^ (-1 / 2 - α) := by
    refine (Real.sqrt_le_sqrt hE).trans_eq ?_
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    rw [Real.sqrt_mul hQ, Real.sqrt_eq_rpow (H ^ (-1 - 2 * α)), ← Real.rpow_mul hH.le]
    congr 2
    ring
  change X * Real.sqrt (E t) ≤ (1 + N) * Real.sqrt Q * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α)
  have hInv : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le]
  calc
    _ = (Real.sqrt t)⁻¹ * (X * (Real.sqrt t * Real.sqrt (E t))) := by
      rw [show (Real.sqrt t)⁻¹ * (X * (Real.sqrt t * Real.sqrt (E t))) =
        ((Real.sqrt t)⁻¹ * Real.sqrt t) * (X * Real.sqrt (E t)) by ring,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr ht), one_mul]
    _ ≤ (Real.sqrt t)⁻¹ * (((1 + N) * t ^ (-α)) * (Real.sqrt Q * H ^ (-1 / 2 - α))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left hGrad (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hGrow hRoot (Real.sqrt_nonneg _) (by dsimp [N]; positivity)
    _ = _ := by
      rw [hInv, show -1 / 2 - α = -(1 / 2) + (-α) by ring, Real.rpow_add ht]
      ring

/-- Internal (#100; C7). The fixed-history curvature prefactor has a cap-independent
inverse-cap bound. -/
theorem ordinaryForecastCrossControls_internal_thm (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ Ccross > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S) (Bext Bstar : ℝ → Torus2 → Conn),
        let T := stateCap S ϰ a ε δ γ₀ b
        let z := b.val.1
        let zstar := plannedSplit d T
        let t := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
        0 < T → 0 < t →
        IsCapPreparation S C₀ ϰ T z d Bext →
        PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
        IsSmoothYMFlowFrom S zstar.Aplus Bstar →
        let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ x, ‖curvature S (B r) x 0 1‖
        let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in (0 : ℝ)..(T : ℝ), curvSup d.B r) +
            ∫ r in (0 : ℝ)..(t : ℝ), curvSup Bstar r))
        4 * growth * Real.sqrt T * Real.sqrt (∫ x, ‖covDivCurvature S (Bstar t) x‖ ^ 2) ≤
          Ccross * (t : ℝ)⁻¹ := by
  have hScale := ordinary_endpoint_scale_internal_thm S
  unfold ordinary_endpoint_scale_internal at hScale
  let N := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (norm_nonneg S.bracket.toContinuousBilinearMap)
  filter_upwards [ordinaryForecastEndpoint_internal_thm S, eventually_ge_atTop N] with C₀ hEnd hC₀
  filter_upwards [hEnd, hScale] with γ₀ hEnd hScale
  filter_upwards [hEnd, hScale] with γ₁ hEnd hScale
  filter_upwards [hEnd] with a hEnd
  filter_upwards [hEnd, hScale] with ϰ hEnd hScale
  obtain ⟨hϰ, hα, hαsmall, hr, hp, hγ, _, e, he, M₀, hM₀, hEnd⟩ := hEnd
  let α := deltaLossOf ϰ
  let p := γ₀⁻¹ + (rOf ϰ)⁻¹ + α
  let M := max 1 ((volume : Measure Torus2) univ).toReal * M₀
  let E₀ := M ^ 2 + M ^ γ₁ + M ^ (3 : ℝ) + 10
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM₀
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  obtain ⟨e₁, he₁, hLoss⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S
      (hN.trans hC₀) hϰ hα
  refine ⟨min e (min e₁ (1 / 128)), lt_min he (lt_min he₁ (by norm_num)), ?_⟩
  intro ε hε
  have hεe := hε.2.trans (min_le_left _ _)
  have hεe₁ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₁ : ε ≤ 1 := hεsmall.trans (by norm_num)
  obtain ⟨D, hD, hScale⟩ := hScale hE₀ hε.1
  let C := (1 + N) * Real.sqrt ((2 * (2 * α))⁻¹)
  have hC : 0 < C := mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
  refine ⟨4 * C * D ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro δ hδ b d Bext Bstar T z zstar t hT ht hPrep hSlab hBstar curvSup growth
  have hT₀ : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
  have ht₀ : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hTmin : (T : ℝ) ≤ min ε δ := forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _
  have hL : (1 : ℝ) ≤ b.val.2 := by exact_mod_cast b.property.1
  have hT₁ : (T : ℝ) ≤ 1 :=
    (forecast_stateCap_le_inv_index_internal S b).trans (inv_le_one_of_one_le₀ hL)
  obtain ⟨hA, hΦ, hF, hPoint⟩ := hEnd hT
    (hTmin.trans ((min_le_left _ _).trans hεe)) hPrep.1 hSlab
  have hΦc : Continuous zstar.Hplus := continuous_of_continuous_comp_torusProj hΦ.continuous
  have hFc : Continuous (fun x => ‖curvature S zstar.Aplus x 0 1‖) :=
    (continuous_curvature_zero_one S (hA.of_le (by simp))).norm
  have hF₂ : eLpNorm (fun x => twoFormNorm (curvature S zstar.Aplus x)) 2 volume ≤
      ENNReal.ofReal (M * (T : ℝ) ^ (-2 : ℝ)) := by
    have hh (x : Torus2) : ‖‖curvature S zstar.Aplus x 0 1‖‖ ≤ M₀ * (T : ℝ) ^ (-2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← twoFormNorm_curvature_eq_norm]
      exact hF x
    simpa only [twoFormNorm_curvature_eq_norm, M, mul_assoc] using
      forecast_eLpNorm_internal hFc (q := 2) (by norm_num) hh
  have hΦq (q : ℝ≥0∞) (hq : 1 ≤ q) :
      eLpNorm zstar.Hplus q volume ≤ ENNReal.ofReal (M * (T : ℝ) ^ (-p)) := by
    simpa only [M, mul_assoc] using forecast_eLpNorm_internal hΦc hq hPoint
  have hEnergy : covEnergy S (rOf ϰ) γ₁ 3 zstar.Aplus zstar.Hplus ≤
      ENNReal.ofReal (E₀ * (T : ℝ) ^ (-4 : ℝ)) :=
    forecast_endpoint_energy_internal S hT₀ hT₁ hM hp hγ hF₂ (hΦq 4 (by norm_num))
      (hΦq _ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
  let U := min (timeScale1 S ε δ (rOf ϰ) γ₀ zstar.Aplus zstar.Hplus)
    (timeScale2 S ε zstar.Aplus)
  let H := U.toReal
  have hU : U ≤ ENNReal.ofReal ε :=
    (min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S _ _ _ _ _ _)
  have hH₁ : H ≤ 1 := ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hU).trans_eq
    (ENNReal.toReal_ofReal hε.1.le)).trans hε₁
  have htH : (t : ℝ) ≤ H := by
    dsimp only [t, forecastCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU) (min_le_left _ _)
  have hHcap : H ≤ (capOf S ε δ (rOf ϰ) γ₀ zstar.Aplus zstar.Hplus 1 : ℝ) := by
    rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    change U.toReal ≤ (min U (ENNReal.ofReal ((↑(1 : ℕ) : ℝ)⁻¹))).toReal
    rw [min_eq_left (hU.trans (ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_one, inv_one])))]
  have hAdjacent : (T : ℝ) ≤ D * H ^ (1 / 10 : ℝ) :=
    hScale hδ ⟨hT₀, hTmin⟩ hA hΦc hEnergy
  have hOutLoss : lossFactor S C₀ ϰ (t : ℝ) Bstar ≤ ENNReal.ofReal ((t : ℝ) ^ (-α)) := by
    refine hLoss (δ := δ) (r := rOf ϰ) (γ₀ := γ₀) (Φ := zstar.Hplus)
      (L := forecastIndex S ϰ γ₁ zstar.Aplus zstar.Hplus)
      hBstar hε.1 hεe₁ (hεsmall.trans (by norm_num)) ht₀ ?_
    dsimp only [t, forecastCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  have hOut := forecast_outgoing_gradient_internal S hC₀ hα ⟨hε.1.le, hε₁⟩ ht₀ htH
    hHcap hBstar hOutLoss
  let X := Real.exp (N * ∫ s in (0 : ℝ)..(T : ℝ), curvSup d.B s)
  let Y := Real.exp (N * ∫ s in (0 : ℝ)..(t : ℝ), curvSup Bstar s)
  let R := Real.sqrt (∫ x, ‖covDivCurvature S (Bstar t) x‖ ^ 2)
  have hX : X ≤ (T : ℝ) ^ (-α) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT₀.le _)).1
    exact (forecast_exp_le_gronwall_internal S hC₀ hT₀.le d.B).trans
      ((gronwallPertLoss_mono_k S C₀ T d.B (by decide : 2 ≤ 10)).trans
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hPrep.2.2.2))
  have hGrowth : growth = X * Y := by
    dsimp only [growth, X, Y, N]
    rw [mul_add, Real.exp_add]
  have hTpow : Real.sqrt T * (T : ℝ) ^ (-α) = (T : ℝ) ^ (1 / 2 - α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT₀, sub_eq_add_neg]
  change Y * R ≤ C * (t : ℝ) ^ (-1 / 2 - α) * H ^ (-1 / 2 - α) at hOut
  calc
    _ = 4 * (Real.sqrt T * X * (Y * R)) := by
      rw [hGrowth]
      change 4 * (X * Y) * Real.sqrt T * R = _
      ring
    _ ≤ 4 * ((Real.sqrt T * (T : ℝ) ^ (-α)) *
        (C * (t : ℝ) ^ (-1 / 2 - α) * H ^ (-1 / 2 - α))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)) hOut
        (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (by positivity)) (by norm_num)
    _ = 4 * C * ((T : ℝ) ^ (1 / 2 - α) * (t : ℝ) ^ (-1 / 2 - α) *
        H ^ (-1 / 2 - α)) := by
      rw [hTpow]
      ring
    _ ≤ 4 * C * ((T : ℝ) ^ (1 / 2 - α) * (t : ℝ) ^ (-1 / 2 - 2 * α) *
        H ^ (-1 / 2 - α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (ht₀.trans_le htH).le _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht₀ (htH.trans hH₁) (by linarith))
        (Real.rpow_nonneg hT₀.le _)
    _ ≤ _ := by
      rw [mul_assoc (4 * C)]
      exact mul_le_mul_of_nonneg_left
        (forecastCross_budget_le_internal ⟨hT₀, hT₁⟩ ht₀ htH hH₁ hD.le hAdjacent hαsmall)
        (by positivity)

end YangMillsGlobal

end
