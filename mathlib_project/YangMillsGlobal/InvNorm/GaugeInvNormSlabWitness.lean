/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Section11.CurvatureL2
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Global.OrdinaryPacketVocabulary
public import YangMillsGlobal.InvNorm.GaugeInvNormSlabHiggs
public import YangMillsGlobal.InvNorm.GaugeInvNormSlabConnection
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Global.ModifiedIteration
public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import YangMillsGlobal.Global.ModifiedInteriorRemainder
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedStepPacket
import YangMillsGlobal.Global.ModifiedUniformMoments
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-! # Gauge-invariant norm on a selected modified slab

The prepared curvature estimate and the shifted connection and Higgs bounds
supply a paired witness. The resulting norm bound holds through the positive
endpoint of each actual modified slab, on the run used for the moment estimates.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Direct smooth-flow baseline for the weighted curvature cap.  Its constant comes only from
the flat torus heat-kernel row estimate, and is uniform in the setting, flow, time, and κ. -/
private theorem exists_smooth_weighted_curvature_pointwise_le_curvatureL2_internal :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} {𝔤 V : Type*}
        [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (S : YMHSetting n 𝔤 V) {κ : ℝ}, 0 ≤ κ →
        ∀ {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
          (_hB : IsSmoothYMFlowFrom S A B) {s : ℝ},
          0 < s → s ≤ 1 → ∀ x : Torus2,
            s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤
              C * curvatureL2 S A := by
  obtain ⟨C, hC, hKernel⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  refine ⟨C, hC, ?_⟩
  intro n 𝔤 V _ _ _ _ _ _ S κ hκ A B hB s hs hs₁ x
  have hA : ContDiff ℝ 1 (A ∘ torusProj) := by
    rw [← hB.2]
    exact (contDiff_torusLift_slice hB.1.1 (by simp)).of_le (by simp)
  let F : C(Torus2, 𝔤) :=
    ⟨fun y => curvature S A y 0 1, continuous_curvature_zero_one S hA⟩
  let M : C(Torus2, ℝ) := ⟨fun y => ‖F y‖, F.continuous.norm⟩
  have hM (y : Torus2) : ‖curvature S A y 0 1‖ ≤ M y := le_rfl
  have hFtop : MemLp (F : Torus2 → 𝔤) ⊤ :=
    F.continuous.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) volume
  have hF2 : MemLp (F : Torus2 → 𝔤) (ENNReal.ofReal (2 : ℝ)) :=
    hFtop.mono_exponent le_top
  have hSq : curvatureL2 S A ^ 2 = ∫ y, ‖F y‖ ^ 2 := by
    have h := eLpNorm_twoFormNorm_curvature_sq S
      ((continuous_curvature_zero_one S hA).norm.pow 2)
    unfold curvatureL2
    rw [← ENNReal.toReal_pow, h,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  have hLnonneg : 0 ≤ curvatureL2 S A := ENNReal.toReal_nonneg
  have hRoot : (∫ y, ‖F y‖ ^ 2) ^ (1 / (2 : ℝ)) = curvatureL2 S A := by
    rw [← Real.sqrt_eq_rpow, ← hSq, Real.sqrt_sq hLnonneg]
  have hco : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal _ hs.le
  have hposNN : (0 : ℝ) < Real.toNNReal s := by
    rw [hco]
    exact hs
  have hDom := hB.norm_curvature_le_flatHeatEvolution S hM hs.le x
  rw [flatHeatEvolution_apply_pos_kernel_sub hposNN M x, hco] at hDom
  have hSmooth := hKernel (E := 𝔤) (r := (2 : ℝ)) (by norm_num) hs hs₁
    (f := F) hF2 x
  have hPoint :
      ‖curvature S (B s) x 0 1‖ ≤
        C * s ^ (-(1 / (2 : ℝ))) * curvatureL2 S A := by
    calc
      ‖curvature S (B s) x 0 1‖ ≤
          ∫ y, torusHeatKernel s (x - y) • ‖F y‖ := by
        simpa only [M, ContinuousMap.coe_mk] using hDom
      _ ≤ C * s ^ (-(1 / (2 : ℝ))) * (∫ y, ‖F y‖ ^ 2) ^ (1 / (2 : ℝ)) := by
        simpa only [Real.rpow_two] using hSmooth
      _ = C * s ^ (-(1 / (2 : ℝ))) * curvatureL2 S A := by rw [hRoot]
  have hPow :
      s ^ ((1 + κ) / 2) * s ^ (-(1 / (2 : ℝ))) = s ^ (κ / 2) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hsκ : s ^ (κ / 2) ≤ 1 := Real.rpow_le_one hs.le hs₁ (by linarith)
  calc
    s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) =
        s ^ ((1 + κ) / 2) * ‖curvature S (B s) x 0 1‖ := by
          rw [twoFormNorm_curvature_eq_norm]
    _ ≤ s ^ ((1 + κ) / 2) *
        (C * s ^ (-(1 / (2 : ℝ))) * curvatureL2 S A) :=
      mul_le_mul_of_nonneg_left hPoint (Real.rpow_nonneg hs.le _)
    _ = C * curvatureL2 S A * s ^ (κ / 2) := by
      calc
        s ^ ((1 + κ) / 2) * (C * s ^ (-(1 / (2 : ℝ))) * curvatureL2 S A) =
            C * curvatureL2 S A *
              (s ^ ((1 + κ) / 2) * s ^ (-(1 / (2 : ℝ)))) := by ring
        _ = C * curvatureL2 S A * s ^ (κ / 2) := by rw [hPow]
    _ ≤ C * curvatureL2 S A := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hsκ (mul_nonneg (zero_le_one.trans hC) hLnonneg)

/-- The actual prepared rough flow adds at most `2 Krough * τ ^ (-2 * a)`
to the weighted smooth curvature bound on the selected interval (TeX L15473–15482). -/
private theorem weighted_preparedBackground_curvature_le_internal
    (S : YMHSetting n 𝔤 V) {C₀ ϰ a Krough M τ : ℝ}
    {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → OneFormVal 𝔤}
    (ha : 0 ≤ a) (hKrough : 0 ≤ Krough) (hM : 0 ≤ M)
    (hτcap : τ ≤ (cap : ℝ)) (hτ₁ : τ ≤ 1)
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hWitness : HasIterationWitness S C₀ ϰ a Krough cap z d)
    (hBase : ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
      s ^ ((1 + kappaOf ϰ) / 2) * twoFormNorm (curvature S (d.Bplus s) x) ≤ M) :
    ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
      s ^ ((1 + kappaOf ϰ) / 2) * twoFormNorm (curvature S (Bext s) x) ≤
        M + 2 * Krough * τ ^ (-2 * a) := by
  intro s hs x
  let κ := kappaOf ϰ
  let w := (1 + κ) / 2
  let F (y : Torus2) := curvature S (d.Bplus s) y 0 1
  let G (y : Torus2) := curvature S (d.B s) y 0 1
  let K := Krough * (cap : ℝ) ^ (-2 * a)
  let R := K * s ^ (-(κ / 2)) * (s ^ (-(1 / 2 : ℝ)) + 1)
  have hsCap : s ∈ Ioc (0 : ℝ) (cap : ℝ) := ⟨hs.1, hs.2.trans hτcap⟩
  have hs₁ : s ≤ 1 := hs.2.trans hτ₁
  have hτ : 0 < τ := hs.1.trans_le hs.2
  have hcap : 0 < (cap : ℝ) := hτ.trans_le hτcap
  have hw : 0 < s ^ w := Real.rpow_pos_of_pos hs.1 w
  have hK : 0 ≤ K := mul_nonneg hKrough (Real.rpow_nonneg hcap.le _)
  have hR : 0 ≤ R :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hs.1.le _))
      (add_nonneg (Real.rpow_nonneg hs.1.le _) zero_le_one)
  have hMdiv : 0 ≤ M / s ^ w := div_nonneg hM hw.le
  have hEq := hPrep.2.1 hsCap
  obtain ⟨_, _, _, _, hSmooth, _, _, _, hFlow, _⟩ := hPrep.1
  have hFs : ContDiff ℝ 1 (d.Bplus s ∘ torusProj) :=
    contDiff_torusLift_slice (hSmooth.1.1.of_le (by simp)) hs.1.le
  have hGs : ContDiff ℝ 1 (d.B s ∘ torusProj) :=
    contDiff_torusLift_slice (hFlow.1.2.1.1.of_le (by simp)) hsCap
  have hFc : Continuous F := continuous_curvature_zero_one S hFs
  have hGc : Continuous G := continuous_curvature_zero_one S hGs
  obtain ⟨U, L, hW, _⟩ := hWitness
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCompare, _⟩ := hW
  have hLp : eLpNorm G ⊤ volume ≤ eLpNorm F ⊤ volume + ENNReal.ofReal R :=
    (hCompare s hsCap ⊤ (Or.inr rfl)).1
  have hLpF : eLpNorm F ⊤ volume ≤ ENNReal.ofReal (M / s ^ w) := by
    rw [eLpNorm_exponent_top hFc.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun y => (le_div_iff₀ hw).2 ?_)
    simpa only [F, twoFormNorm_curvature_eq_norm, mul_comm] using hBase s hs y
  have hLpG : eLpNorm G ⊤ volume ≤ ENNReal.ofReal (M / s ^ w + R) := by
    rw [ENNReal.ofReal_add hMdiv hR]
    exact hLp.trans (add_le_add hLpF le_rfl)
  have hClosed : IsClosed {y : Torus2 | ‖G y‖ ≤ M / s ^ w + R} :=
    isClosed_le hGc.norm continuous_const
  have hAE : {y : Torus2 | ‖G y‖ ≤ M / s ^ w + R} =ᵐ[(volume : Measure Torus2)] univ := by
    rw [eLpNorm_exponent_top hGc.aestronglyMeasurable] at hLpG
    filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with y hy
    have hle := hy.trans hLpG
    rw [← ofReal_norm] at hle
    exact propext (iff_true_intro ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hMdiv hR)).mp hle))
  have hPoint : ‖G x‖ ≤ M / s ^ w + R := by
    change x ∈ {y : Torus2 | ‖G y‖ ≤ M / s ^ w + R}
    rw [hClosed.ae_eq_univ_iff_eq.mp hAE]
    trivial
  have hCancel : s ^ w * s ^ (-(κ / 2)) = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs.1, show w + -(κ / 2) = 1 / 2 by dsimp only [w]; ring]
  have hCancelHalf : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero]
  have hErrorEq : s ^ w * R = K * (1 + s ^ (1 / 2 : ℝ)) := by
    dsimp only [R]
    rw [show s ^ w * (K * s ^ (-(κ / 2)) * (s ^ (-(1 / 2 : ℝ)) + 1)) =
      K * ((s ^ w * s ^ (-(κ / 2))) * (s ^ (-(1 / 2 : ℝ)) + 1)) by ring,
      hCancel, mul_add (s ^ (1 / 2 : ℝ)), hCancelHalf, mul_one]
  have hHalf : s ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs.1.le hs₁ (by norm_num)
  have hCapPow : (cap : ℝ) ^ (-2 * a) ≤ τ ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos hτ hτcap (by linarith)
  have hError : s ^ w * R ≤ 2 * Krough * τ ^ (-2 * a) := by
    calc
      _ = K * (1 + s ^ (1 / 2 : ℝ)) := hErrorEq
      _ ≤ K * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hHalf) hK
      _ = 2 * Krough * (cap : ℝ) ^ (-2 * a) := by dsimp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCapPow (by positivity)
  rw [hEq, twoFormNorm_curvature_eq_norm]
  change s ^ w * ‖G x‖ ≤ _
  calc
    _ ≤ s ^ w * (M / s ^ w + R) := mul_le_mul_of_nonneg_left hPoint hw.le
    _ = M + s ^ w * R := by
      rw [mul_add, mul_comm (s ^ w) (M / s ^ w), div_mul_cancel₀ M hw.ne']
    _ ≤ _ := add_le_add le_rfl hError

/-- Use the smooth curvature bound from the first time scale to estimate the
prepared rough background, retaining the logarithm (TeX L15473–15482). -/
private theorem weighted_preparedBackground_curvature_log_cap_internal
    (S : YMHSetting n 𝔤 V) {C₀ ϰ a Krough C ε δ γ₀ τ : ℝ}
    {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → OneFormVal 𝔤}
    (ha : 0 ≤ a) (haHalf : 2 * a ≤ 1) (hKrough : 0 ≤ Krough) (hC : 0 ≤ C)
    (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2)) (hτcap : τ ≤ (cap : ℝ))
    (hScale : τ ≤ (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus).toReal)
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hWitness : HasIterationWitness S C₀ ϰ a Krough cap z d)
    (hBase : ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
      s ^ ((1 + kappaOf ϰ) / 2) * twoFormNorm (curvature S (d.Bplus s) x) ≤
        C * curvatureL2 S z.Aplus) :
    ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
      s ^ ((1 + kappaOf ϰ) / 2) * twoFormNorm (curvature S (Bext s) x) ≤
        (C + 4 * Krough) * (τ⁻¹ * |Real.log τ|) := by
  have hτ₁ : τ ≤ 1 := hτ.2.trans (by norm_num)
  have hlog := mul_curvatureL2_le_two_mul_abs_log_of_le_timeScale1 S δ (rOf ϰ) γ₀
    hε hεHalf hτ.1 hScale
  change τ * curvatureL2 S z.Aplus ≤ 2 * ε * |Real.log τ| at hlog
  have hF : curvatureL2 S z.Aplus ≤ τ⁻¹ * |Real.log τ| := by
    apply (le_of_mul_le_mul_left · hτ.1)
    calc
      _ ≤ 2 * ε * |Real.log τ| := hlog
      _ ≤ |Real.log τ| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      _ = τ * (τ⁻¹ * |Real.log τ|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hτ.1.ne', one_mul]
  have hAbs : (1 / 2 : ℝ) ≤ |Real.log τ| := by
    rw [abs_of_nonpos (Real.log_nonpos hτ.1.le hτ₁)]
    linarith [Real.log_le_sub_one_of_pos hτ.1, hτ.2]
  have hRpow : τ ^ (-2 * a) ≤ τ⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ₁ (by linarith)
  have hR : 2 * Krough * τ ^ (-2 * a) ≤ 4 * Krough * (τ⁻¹ * |Real.log τ|) := by
    calc
      _ ≤ 2 * Krough * τ⁻¹ := mul_le_mul_of_nonneg_left hRpow (by positivity)
      _ = (4 * Krough * τ⁻¹) * (1 / 2) := by ring
      _ ≤ (4 * Krough * τ⁻¹) * |Real.log τ| :=
        mul_le_mul_of_nonneg_left hAbs
          (mul_nonneg (mul_nonneg (by norm_num) hKrough) (inv_nonneg.mpr hτ.1.le))
      _ = _ := by ring
  intro s hs x
  calc
    _ ≤ C * curvatureL2 S z.Aplus + 2 * Krough * τ ^ (-2 * a) :=
      weighted_preparedBackground_curvature_le_internal S ha hKrough
        (mul_nonneg hC ENNReal.toReal_nonneg) hτcap hτ₁ hPrep hWitness hBase s hs x
    _ ≤ C * (τ⁻¹ * |Real.log τ|) + 4 * Krough * (τ⁻¹ * |Real.log τ|) :=
      add_le_add (mul_le_mul_of_nonneg_left hF hC) hR
    _ = _ := by ring

/-- The original background for the selected step has a uniform weighted curvature cap
from its actual smooth and rough parts and the first time scale (TeX L15473–15482). -/
private theorem exists_weighted_stateCap_preparedBackground_curvature_log_cap_internal
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {C₀ ϰ a Krough ε δ γ₀ τ : ℝ}
        {b : RestartState S ϰ a ε δ γ₀}
        {d : Prepared S} {Bext : ℝ → Torus2 → OneFormVal 𝔤},
        0 ≤ a → 2 * a ≤ 1 → 0 ≤ Krough → 0 < ε → ε ≤ 1 / 2 →
        τ ∈ Ioc (0 : ℝ) (1 / 2) →
        τ ≤ (stateCap S ϰ a ε δ γ₀ b : ℝ) →
        IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ b) b.val.1 d Bext →
        HasIterationWitness S C₀ ϰ a Krough (stateCap S ϰ a ε δ γ₀ b) b.val.1 d →
        ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
          s ^ ((1 + kappaOf ϰ) / 2) * twoFormNorm (curvature S (Bext s) x) ≤
            (C + 4 * Krough) * (τ⁻¹ * |Real.log τ|) := by
  obtain ⟨C, hC, hSmoothCap⟩ := exists_smooth_weighted_curvature_pointwise_le_curvatureL2_internal
  refine ⟨C, hC, ?_⟩
  intro C₀ ϰ a Krough ε δ γ₀ τ b d Bext ha haHalf hKrough hε hεHalf hτ hτcap hPrep hWitness
  have hτ₁ : τ ≤ 1 := hτ.2.trans (by norm_num)
  have hScale : τ ≤ (timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus).toReal :=
    hτcap.trans (forecast_cap_timeScale1_internal S b.val.1.Aplus b.val.1.Hplus b.val.2)
  obtain ⟨_, _, _, _, hSmooth, _⟩ := hPrep.1
  have hκ : 0 ≤ kappaOf ϰ := by
    rw [kappaOf]
    exact (show Even (64 : ℕ) by decide).pow_nonneg _
  exact weighted_preparedBackground_curvature_log_cap_internal S ha haHalf hKrough
    (zero_le_one.trans hC) hε hεHalf hτ hτcap hScale hPrep hWitness
    (fun s hs x => hSmoothCap S hκ hSmooth hs.1 (hs.2.trans hτ₁) x)

/-- Internal total-slice composition. The deterministic input is the checked
selected-slab packet, the linear stochastic input is obtained from the
certified first-slab estimate, and the last input is the represented remainder
from the local stochastic estimate. The conclusion is the actual closed-step
Higgs propagation with its three contributions absorbed into the deterministic
and initial Lʳ scales. -/
private theorem exists_actual_total_closedStep_higgs_heat_bound_internal
    (S : YMHSetting n 𝔤 V)
    {ϰ a γ₀ γ₁ C₀ K : ℝ} {cap τ : ℝ≥0}
    {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → OneFormVal 𝔤}
    {w : ℝ → TestDual (NoiseSpace 𝔤 V)} {u : StepPath S}
    {fullA : ℝ → TestDual (OneFormVal 𝔤)}
    (ha : 0 < a) (hγ₁ : 4 < γ₁)
    (hLamOne : lambda1Of ϰ ≤ 2 * a)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hκr : 1 / rOf ϰ ≤ kappaOf ϰ / 2)
    (hτ : 0 < (τ : ℝ)) (hτ₁ : (τ : ℝ) ≤ 1)
    (hτcap : (τ : ℝ) ≤ (cap : ℝ)) (hcap₁ : (cap : ℝ) ≤ 1)
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hCert : certifiedAt S ϰ cap τ χ ρ d Bext w)
    (hClosed : IsClosedStep S ϰ (τ : ℝ) χ ρ d w u)
    (hFullA : EqOn u.U fullA (Icc (0 : ℝ) (τ : ℝ)))
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {Cw Kh : ℝ} (hCw : 1 ≤ Cw) (hKh : 0 < Kh)
    {Krem : ℝ} (hK : 0 ≤ K) (hKrem : 0 ≤ Krem)
    (hν : 0 ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)
    (hSplit :
      (∃ B₀, IsDeterministicBackground S (kappaOf ϰ) (cap : ℝ) B₀ d.B) ∧
      ∃ h L : ℝ → Torus2 → V,
        IsLargeHiggs S (rOf ϰ) (cap : ℝ) d.B d.C
          (fun x => S.ρ (d.g 0 x) (z.Hplus x)) h ∧
        h 0 = (fun x => S.ρ (d.g 0 x) (z.Hplus x)) ∧
        IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) (cap : ℝ)
          d.B d.Hrough L ∧
        (∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
          s ^ (kappaOf ϰ / 2) * ‖L s x‖ ≤ (cap : ℝ) ^ (-2 * a)) ∧
        ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ),
          (higgsRemainderNorm S s d.B (d.H - L - h) ≤
            ENNReal.ofReal (K * s ^ (γ₁ - 4)) ∧
            ∀ x, ‖d.H s x - L s x - h s x‖ ≤ K * s ^ (γ₁ - 4)))
    (hDetSlice : ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
      ∃ D₀ : TestDual V, IsRepresentedBy D₀ (d.H t) ∧
        ∃ v : ℝ → Torus2 → V,
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
            (kappaOf ϰ) (τ : ℝ) (fun s => Bext (t + s)) D₀ v ∧
          ∀ s ∈ Ioc (0 : ℝ) (τ : ℝ), ∀ x,
            s ^ (kappaOf ϰ / 2) * ‖v s x‖ ≤
              (Cw + 2 * Kh) * (τ : ℝ) ^ (kappaOf ϰ / 2 - 1 / rOf ϰ) *
                  (eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
                    (ENNReal.ofReal (rOf ϰ)) volume).toReal +
                (2 : ℝ) ^ (kappaOf ϰ / 2) * (τ : ℝ) ^ (-2 * a) +
                K * (τ : ℝ) ^ (kappaOf ϰ / 2) * t ^ (γ₁ - 4))
    (hRemainder : ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
      ∃ f : C(Torus2, V),
        IsRepresentedBy ((u.state t).Hminus - u.Z t) f ∧
        ‖f‖ ≤ Krem * (τ : ℝ) ^
          ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)) :
    ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
      ∃ q : ℝ → Torus2 → V,
        IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) (τ : ℝ)
          (fun s => Bext (t + s)) (u.H t) q ∧
        ∀ s ∈ Ioc (0 : ℝ) (τ : ℝ), ∀ x,
          s ^ (kappaOf ϰ / 2) * ‖q s x‖ ≤
            (Cw + 2 * Kh + 3 + K + Krem) *
              ((eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
                  (ENNReal.ofReal (rOf ϰ)) volume).toReal + (τ : ℝ) ^ (-2 * a)) := by
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let p := κ / 2
  let α := κ / 2 - 1 / r
  let A := (eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
    (ENNReal.ofReal r) volume).toReal
  let B := (τ : ℝ) ^ (-2 * a)
  let ν₀ := (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
  have hα : 0 ≤ α := by dsimp [α, κ, r]; linarith
  have hp : 0 < p := by dsimp [p, κ]; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hτα : (τ : ℝ) ^ α ≤ 1 := by
    calc
      (τ : ℝ) ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hτ.le hτ₁ hα
      _ = 1 := by simp
  have hτp : (τ : ℝ) ^ p ≤ 1 := by
    calc
      (τ : ℝ) ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow hτ.le hτ₁ hp.le
      _ = 1 := by simp
  have ht1 {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (τ : ℝ)) : t ≤ 1 :=
    ht.2.trans hτ₁
  have htγ {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (τ : ℝ)) :
      t ^ (γ₁ - 4) ≤ 1 := by
    calc
      t ^ (γ₁ - 4) ≤ (1 : ℝ) ^ (γ₁ - 4) :=
        Real.rpow_le_rpow ht.1.le (ht1 ht) (by linarith)
      _ = 1 := by simp
  have hpow2 : (2 : ℝ) ^ p ≤ 2 := by
    calc
      (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [p, κ]; linarith)
      _ = 2 := by norm_num
  have hBnonneg : 0 ≤ B := by dsimp [B]; exact Real.rpow_nonneg hτ.le _
  have hBone : 1 ≤ B := by
    have h := Real.rpow_le_rpow_of_nonpos hτ hτ₁ (by linarith : -2 * a ≤ 0)
    simpa [B] using h
  have hPν : 0 ≤ p + ν₀ := by dsimp [p, κ, ν₀]; linarith [hν]
  have hτPν : (τ : ℝ) ^ (p + ν₀) ≤ 1 := by
    calc
      (τ : ℝ) ^ (p + ν₀) ≤ (1 : ℝ) ^ (p + ν₀) :=
        Real.rpow_le_rpow hτ.le hτ₁ hPν
      _ = 1 := by simp
  have hCoeffA : 0 ≤ Cw + 2 * Kh := by linarith [hCw, hKh]
  have hCoeffBoundA : Cw + 2 * Kh ≤ Cw + 2 * Kh + 3 + K + Krem := by
    have : 0 ≤ 3 + K + Krem := by linarith [hK, hKrem]
    linarith
  have hCoeffBoundB : (5 / 2 : ℝ) + K + Krem ≤
      Cw + 2 * Kh + 3 + K + Krem := by
    linarith [hCw, hKh]
  intro t ht
  obtain ⟨B₀, hBG⟩ := hSplit.1
  obtain ⟨h, L, hLarge, hh₀, hL, hLValue, hRemSplit⟩ := hSplit.2
  obtain ⟨D₀, hRepD₀, v, hv, hDProfile⟩ := hDetSlice t ht
  obtain ⟨f, hRem, hRemNorm⟩ := hRemainder t ht
  let D := (Cw + 2 * Kh) * (τ : ℝ) ^ α * A +
    (2 : ℝ) ^ p * B + K * (τ : ℝ) ^ p * t ^ (γ₁ - 4)
  have hD : ∀ s ∈ Ioc (0 : ℝ) (τ : ℝ), ∀ x,
      s ^ p * ‖v s x‖ ≤ D := by
    simpa only [D, A, α, κ, r, p, B] using hDProfile
  have hB : IsYMFlowOn S (Ioc (0 : ℝ) (τ : ℝ))
      (fun s => Bext (t + s)) := by
    obtain ⟨A₀, _, hInitial⟩ := capPreparation_shifted_initialClassFlow
      S hPrep hκ hcap₁ hτ hτcap t ht
    exact hInitial.1.2.1
  have hDF : ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) (τ : ℝ), ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (Bext (t + s)) x‖ ≤ C := by
    obtain ⟨A₀, _, hInitial⟩ := capPreparation_shifted_initialClassFlow
      S hPrep hκ hcap₁ hτ hτcap t ht
    exact hInitial.2.2
  have hFirstSlab := firstSlabPerturbation_and_linearJet_internal
    C₀ ϰ cap τ χ ρ d z Bext w u fullA hCert hClosed hPrep hτcap hFullA
      hκ hκ' hcap₁ hC₀ ht
  obtain ⟨Bslice, Cslice, hBslice, hCslice, hConn, hBext, hU, hLin, hJet⟩ :=
    hFirstSlab
  let Z := ((τ : ℝ) ^ (-lambda1Of ϰ)) / 2
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    positivity
  have hRemWeighted : (τ : ℝ) ^ p * ‖f‖ ≤ Krem := by
    have hStep : (τ : ℝ) ^ p * ‖f‖ ≤
        (τ : ℝ) ^ p * (Krem * (τ : ℝ) ^ ν₀) :=
      mul_le_mul_of_nonneg_left hRemNorm (Real.rpow_nonneg hτ.le _)
    have hProduct : (τ : ℝ) ^ (p + ν₀) ≤ 1 := hτPν
    calc
      (τ : ℝ) ^ p * ‖f‖ ≤
          (τ : ℝ) ^ p * (Krem * (τ : ℝ) ^ ν₀) := hStep
      _ = Krem * ((τ : ℝ) ^ p * (τ : ℝ) ^ ν₀) := by ring
      _ = Krem * (τ : ℝ) ^ (p + ν₀) := by rw [Real.rpow_add hτ]
      _ ≤ Krem := by
        calc
          Krem * (τ : ℝ) ^ (p + ν₀) ≤ Krem * 1 :=
            mul_le_mul_of_nonneg_left hProduct hKrem
          _ = Krem := by ring
  have hTerm1 : (Cw + 2 * Kh) * (τ : ℝ) ^ α * A ≤ (Cw + 2 * Kh) * A := by
    calc
      _ = (Cw + 2 * Kh) * ((τ : ℝ) ^ α * A) := by ring
      _ ≤ (Cw + 2 * Kh) * (1 * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτα hA) hCoeffA
      _ = (Cw + 2 * Kh) * A := by ring
  have hTimeProduct {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (τ : ℝ)) :
      (τ : ℝ) ^ p * t ^ (γ₁ - 4) ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul hτp (htγ ht) (Real.rpow_nonneg ht.1.le _) (zero_le_one : (0 : ℝ) ≤ 1)
  have hTerm2 : (2 : ℝ) ^ p * B ≤ 2 * B :=
    mul_le_mul_of_nonneg_right hpow2 hBnonneg
  have hTerm3 {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (τ : ℝ)) :
      K * (τ : ℝ) ^ p * t ^ (γ₁ - 4) ≤ K * B := by
    calc
      K * (τ : ℝ) ^ p * t ^ (γ₁ - 4) = K *
          ((τ : ℝ) ^ p * t ^ (γ₁ - 4)) := by ring
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (hTimeProduct ht) hK
      _ ≤ K * B := mul_le_mul_of_nonneg_left hBone hK
  have hDAbsorb : D ≤ (Cw + 2 * Kh) * A + (2 + K) * B := by
    dsimp [D]
    calc
      (Cw + 2 * Kh) * (τ : ℝ) ^ α * A + (2 : ℝ) ^ p * B +
          K * (τ : ℝ) ^ p * t ^ (γ₁ - 4)
        ≤ (Cw + 2 * Kh) * A + 2 * B + K * B :=
          add_le_add (add_le_add hTerm1 hTerm2) (hTerm3 ht)
      _ = (Cw + 2 * Kh) * A + (2 + K) * B := by ring
  have hZabsorb : Z ≤ B / 2 := by
    dsimp [Z]
    have hPow : (τ : ℝ) ^ (-lambda1Of ϰ) ≤ (τ : ℝ) ^ (-2 * a) := by
      exact Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith [hLamOne])
    change (τ : ℝ) ^ (-lambda1Of ϰ) / 2 ≤ (τ : ℝ) ^ (-2 * a) / 2
    nlinarith
  have hRabsorb : (τ : ℝ) ^ p * ‖f‖ ≤ Krem * B := by
    calc
      (τ : ℝ) ^ p * ‖f‖ ≤ Krem := hRemWeighted
      _ = Krem * 1 := (mul_one Krem).symm
      _ ≤ Krem * B := mul_le_mul_of_nonneg_left hBone hKrem
  have hSumAbsorb : D + Z + (τ : ℝ) ^ p * ‖f‖ ≤
      (Cw + 2 * Kh) * A + ((5 / 2 : ℝ) + K + Krem) * B := by
    calc
      D + Z + (τ : ℝ) ^ p * ‖f‖ ≤
          ((Cw + 2 * Kh) * A + (2 + K) * B) + B / 2 + Krem * B :=
            add_le_add (add_le_add hDAbsorb hZabsorb) hRabsorb
      _ = (Cw + 2 * Kh) * A +
          ((5 / 2 : ℝ) + K + Krem) * B := by ring
  have hTarget : (Cw + 2 * Kh) * A +
      ((5 / 2 : ℝ) + K + Krem) * B ≤
      (Cw + 2 * Kh + 3 + K + Krem) * (A + B) := by
    calc
      _ ≤ (Cw + 2 * Kh + 3 + K + Krem) * A +
          (Cw + 2 * Kh + 3 + K + Krem) * B :=
            add_le_add
              (mul_le_mul_of_nonneg_right hCoeffBoundA hA)
              (mul_le_mul_of_nonneg_right hCoeffBoundB hBnonneg)
      _ = _ := by ring
  have hZeq : Z = ((τ : ℝ) ^ (-lambda1Of ϰ)) / 2 := rfl
  obtain ⟨q, hq, hValue⟩ := exists_higgs_heat_of_closedStep_with_weighted_value
    S hκ hκ' hτ hτ₁ ht hZ hClosed hB hDF hRepD₀ hv hD hLin hRem
  refine ⟨q, hq, ?_⟩
  intro s hs x
  calc
    s ^ p * ‖q s x‖ ≤ D + Z + (τ : ℝ) ^ p * ‖f‖ := hValue s hs x
    _ ≤ (Cw + 2 * Kh) * A + ((5 / 2 : ℝ) + K + Krem) * B := hSumAbsorb
    _ ≤ (Cw + 2 * Kh + 3 + K + Krem) * (A + B) := hTarget

private theorem eventually_slab_higgs_remainder_parameters_internal {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ 2 * a ≤ γ₀⁻¹ ∧
      ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), lambda1Of ϰ ≤ 2 * a ∧
        0 ≤ (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ := by
  have hγ₀pos : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
  have hinv : γ₀⁻¹ < 1 / 2 := by
    simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  let ν (x : ℝ) := (1 - x ^ (4 : ℕ)) / 2 - γ₀⁻¹ - x
  have hν : Continuous ν :=
    (((continuous_const.sub (continuous_pow 4)).div_const 2).sub continuous_const).sub continuous_id
  have hν₀ : 0 < ν 0 := by simpa [ν] using sub_pos.mpr hinv
  filter_upwards [Ioo_mem_nhdsGT (half_pos (inv_pos.mpr hγ₀pos))] with a ha
  refine ⟨ha.1, by linarith [ha.2], ?_⟩
  have hpos : (0 : ℝ) ^ (2 : ℕ) < 2 * a := by nlinarith [ha.1]
  filter_upwards
    [((continuous_pow 2).continuousAt.tendsto.eventually_lt_const hpos).filter_mono
        nhdsWithin_le_nhds,
      (hν.continuousAt.tendsto.eventually_const_lt hν₀).filter_mono nhdsWithin_le_nhds]
    with ϰ hLam hRem
  exact ⟨hLam.le, hRem.le⟩

private theorem preparedSlab_higgs_init_amplitude_le_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ cap τ : ℝ} {z : Split 𝔤 V} {d : Prepared S}
    (hγ₀ : 0 < γ₀) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτcap : τ ≤ cap)
    (ha : 2 * a ≤ γ₀⁻¹) (hSlab : PreparedSlabBounds S C₀ ϰ a γ₀ cap z d) :
    let A := (eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
      (ENNReal.ofReal (rOf ϰ)) volume).toReal
    A ≤ τ ^ (-γ₀⁻¹) ∧ A + τ ^ (-2 * a) ≤ 2 * τ ^ (-γ₀⁻¹) := by
  intro A
  have hCap : 0 < cap := hτ.trans_le hτcap
  have hA : A ≤ cap ^ (-γ₀⁻¹) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hCap.le _)
      ((le_max_left _ _).trans hSlab.2.2.2.1)
  have hAτ : A ≤ τ ^ (-γ₀⁻¹) := hA.trans
    (Real.rpow_le_rpow_of_nonpos hτ hτcap (neg_nonpos.mpr (inv_nonneg.mpr hγ₀.le)))
  have hPow : τ ^ (-2 * a) ≤ τ ^ (-γ₀⁻¹) :=
    Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith)
  exact ⟨hAτ, by linarith⟩

/-- The paired gauge and horizon-one inverse-step bound for one selected slab. The
smallness and norm constants are chosen before the slab time and sample data. -/
private theorem exists_selectedSlab_short_witness_and_inverse_bound_internal
    (S : YMHSetting n 𝔤 V) {κ γ₀ Cbg Klog CΨ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hγ₀ : 2 < γ₀)
    (hCbg : 0 ≤ Cbg) (hKlog : 0 ≤ Klog) (hCΨ : 0 ≤ CΨ) :
    ∃ Cpair cpair Cout : ℝ, 0 < Cpair ∧ 0 < cpair ∧ cpair ≤ 1 ∧ 0 < Cout ∧
      ∀ {t τ C₀ G K M : ℝ}, 0 < t → 0 < τ → τ ≤ 1 → τ ≤ Real.exp (-1) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
      ∀ {Bext : ℝ → Torus2 → OneFormVal 𝔤}
        {u : StepPath S} {Bslice : C(Torus2, OneFormVal 𝔤)}
        {φ₀ : ℝ → Torus2 → V},
      IsYMFlowOn S (Ioc 0 (t + τ)) Bext →
      (∀ x, Bslice x = Bext t x) →
      u.A t - torusContinuousTestDual Bslice ∈ negHolderSpace (-κ) →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) τ
        (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) ≤
          ENNReal.ofReal K →
      gronwallFactor C₀ (fun s => curvature S (Bext s)) 0 τ *
        (1 + curvNorm S Bext (fun s => curvature S (Bext s)) 0 τ 0) ^ (100 : ℕ) ≤
          ENNReal.ofReal G →
      Cpair * G * τ ^ ((1 - κ) / 2) * K ≤ cpair →
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ τ
        (fun s => Bext (t + s)) (u.H t) φ₀ →
      (∀ s ∈ Ioc (0 : ℝ) τ, ∀ x, s ^ (κ / 2) * ‖φ₀ s x‖ ≤ M) →
      2 * M ≤ CΨ * τ ^ (-(1 / γ₀)) →
      (∀ s ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (Bext s) x) ≤
          Cbg * (τ⁻¹ * |Real.log τ|)) →
      K ≤ Klog * (τ⁻¹ * |Real.log τ|) →
      ∃ (g : Torus2 → S.G) (B₀ : C(Torus2, OneFormVal 𝔤))
        (A : TestDual (OneFormVal 𝔤)) (H : TestDual V)
        (B_g : ℝ → Torus2 → OneFormVal 𝔤) (φ : ℝ → Torus2 → V),
        (⇑B₀ = Bext t) ∧ IsHolderGauge S (1 - κ) g ∧
        IsGaugeActionConn S κ g (u.A t) A ∧ IsGaugeActionHiggs S κ g (u.H t) H ∧
        IsInitialClassFlow S κ τ A B_g ∧
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ τ B_g H φ ∧
        gaugeInvNorm S κ (u.A t) (u.H t) ≤ ENNReal.ofReal (16 * Cout * (τ⁻¹) ^ (4 : ℕ)) := by
  obtain ⟨Cpair, cpair, hCpair, hcpair, hcpair₁, hPair⟩ :=
    exists_short_gauge_witness_after_shift_of_heat_profile S hκ hκ'
  let CFlog : ℝ := Cbg + 2 * (2 + ‖S.bracket.toContinuousBilinearMap‖) * Klog
  have hCFlog : 0 ≤ CFlog := by dsimp only [CFlog]; positivity
  obtain ⟨Cout, hCout, hContinue⟩ :=
    exists_gaugeInvNorm_le_of_short_flow_log_caps S hCFlog hCΨ
  refine ⟨Cpair, cpair, Cout, hCpair, hcpair, hcpair₁, hCout, ?_⟩
  intro t τ C₀ G K M ht hτ hτ₁ hτlog hC₀ hK Bext u Bslice φ₀
    hB hSlice hNeg hJet hGronwall hSmall hHiggs hHiggsProfile hHiggsCap
    hBackgroundLog hJetLog
  obtain ⟨g, B₀, A, H, B_g, φ, hB₀, hHolder, hGaugeA, hGaugeH, hInitial,
    hScalar, hScalarCap, hCurvature⟩ :=
      hPair hC₀ ht hτ hτ₁ hK hB hNeg hJet hGronwall
        hSmall hHiggs hHiggsProfile
  have hB₀slice : B₀ = Bslice := by
    apply ContinuousMap.ext
    intro x
    exact (congrFun hB₀ x).trans (hSlice x).symm
  have hInitialInput : torusContinuousTestDual B₀ +
      (u.A t - torusContinuousTestDual Bslice) = u.A t := by
    rw [hB₀slice]
    abel
  have hGaugeA' : IsGaugeActionConn S κ g (u.A t) A := by
    rw [← hInitialInput]
    exact hGaugeA
  let L : ℝ := τ⁻¹ * |Real.log τ|
  have hPerturbationLog :
      2 * (2 + ‖S.bracket.toContinuousBilinearMap‖) * K ≤
        (2 * (2 + ‖S.bracket.toContinuousBilinearMap‖) * Klog) * L := by
    calc
      _ = (2 * (2 + ‖S.bracket.toContinuousBilinearMap‖)) * K := by ring
      _ ≤ (2 * (2 + ‖S.bracket.toContinuousBilinearMap‖)) * (Klog * L) :=
        mul_le_mul_of_nonneg_left hJetLog (by positivity)
      _ = _ := by ring
  have hCurvatureProfile : ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
      s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B_g s) x) ≤ CFlog * L := by
    intro s hs x
    have h := hCurvature (C_F := Cbg * L) hBackgroundLog s hs x
    dsimp [CFlog, L]
    calc
      _ ≤ Cbg * (τ⁻¹ * |Real.log τ|) +
          2 * (2 + ‖S.bracket.toContinuousBilinearMap‖) * K := by
            convert h using 1
            ring
      _ ≤ Cbg * L + (2 * (2 + ‖S.bracket.toContinuousBilinearMap‖) * Klog) * L :=
            add_le_add le_rfl hPerturbationLog
      _ = _ := by ring
  have hHiggsProfile' : ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x,
      s ^ (κ / 2) * ‖φ s x‖ ≤ CΨ * τ ^ (-(1 / γ₀)) := by
    intro s hs x
    exact (hScalarCap s hs x).trans hHiggsCap
  have hLogNorm := hContinue hκ hκ' hτ hτlog hγ₀ hGaugeA' hGaugeH hInitial hScalar
    (by simpa only [L, Real.rpow_neg_one, mul_assoc] using hCurvatureProfile) hHiggsProfile'
  have hAbsorb := rpow_neg_three_add_mul_log_sq_le_inv_four hκ'.le hτ hτ₁
  have hFinalReal :
      Cout * τ ^ (-(3 + κ)) * |Real.log τ| ^ 2 ≤ 16 * Cout * (τ⁻¹) ^ (4 : ℕ) := by
    calc
      _ = Cout * (τ ^ (-(3 + κ)) * |Real.log τ| ^ 2) := by ring
      _ ≤ Cout * (16 * (τ⁻¹) ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_left hAbsorb hCout.le
      _ = _ := by ring
  refine ⟨g, B₀, A, H, B_g, φ, hB₀, hHolder, hGaugeA', hGaugeH, hInitial, hScalar, ?_⟩
  exact hLogNorm.trans (ENNReal.ofReal_le_ofReal hFinalReal)

/-- Arithmetic for the selected-slab connection budget and its logarithmic cap. -/
private theorem selected_slab_jet_budget_bounds_internal
    {τ A γ₀ r lam Kconn : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτexp : τ ≤ Real.exp (-1))
    (hA₀ : 0 ≤ A) (hA : A ≤ τ ^ (-γ₀⁻¹))
    (hExponent : 3 / r + 2 * γ₀⁻¹ ≤ 3 / 2)
    (hlam : 0 ≤ lam) (hlam₁ : 2 * lam ≤ 1) (hKconn : 0 ≤ Kconn) :
    let budget : ℝ := τ ^ (1 / 2 - 3 / r) * A ^ 2 + τ ^ (-2 * lam)
    let K : ℝ := 1 + Kconn * budget
    1 ≤ K ∧ K ≤ (1 + Kconn) * budget ∧
      K ≤ (1 + 2 * Kconn) * (τ⁻¹ * |Real.log τ|) := by
  intro budget K
  have hA2 : A ^ 2 ≤ τ ^ (-(2 * γ₀⁻¹)) := by
    refine (pow_le_pow_left₀ hA₀ hA 2).trans_eq ?_
    rw [pow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  have hFirstExponent : -1 ≤ (1 / 2 - 3 / r) + (-(2 * γ₀⁻¹)) := by
    linarith
  have hFirst : τ ^ (1 / 2 - 3 / r) * A ^ 2 ≤ τ⁻¹ := by
    calc
      _ ≤ τ ^ (1 / 2 - 3 / r) * τ ^ (-(2 * γ₀⁻¹)) :=
        mul_le_mul_of_nonneg_left hA2 (Real.rpow_nonneg hτ.le _)
      _ = τ ^ ((1 / 2 - 3 / r) + (-(2 * γ₀⁻¹))) := by
        rw [← Real.rpow_add hτ]
      _ ≤ τ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ hFirstExponent
      _ = τ⁻¹ := Real.rpow_neg_one τ
  have hSecond : τ ^ (-2 * lam) ≤ τ⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith)
  have hBudgetNonneg : 0 ≤ budget := by
    dsimp [budget]
    positivity
  have hBudgetLe : budget ≤ 2 * τ⁻¹ := by
    dsimp [budget]
    calc
      _ ≤ τ⁻¹ + τ⁻¹ := add_le_add hFirst hSecond
      _ = 2 * τ⁻¹ := by ring
  have hSecondOne : 1 ≤ τ ^ (-2 * lam) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ₁ (by linarith)
  have hBudgetOne : 1 ≤ budget := by
    dsimp [budget]
    exact hSecondOne.trans (le_add_of_nonneg_left (by positivity))
  have hKOne : 1 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (mul_nonneg hKconn hBudgetNonneg)
  have hKBudget : K ≤ (1 + Kconn) * budget := by
    dsimp [K]
    calc
      _ = 1 + Kconn * budget := rfl
      _ ≤ budget + Kconn * budget := add_le_add hBudgetOne le_rfl
      _ = (1 + Kconn) * budget := by ring
  have hLog : Real.log τ ≤ -1 := by
    calc
      Real.log τ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hτ hτexp
      _ = -1 := by rw [Real.log_exp]
  have hLogAbs : 1 ≤ |Real.log τ| := by
    rw [abs_of_nonpos (hLog.trans (by norm_num))]
    linarith
  have hInv : 1 ≤ τ⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ₁ (by norm_num)
  have hInvLeLog : τ⁻¹ ≤ τ⁻¹ * |Real.log τ| := by
    calc
      _ = τ⁻¹ * 1 := by ring
      _ ≤ τ⁻¹ * |Real.log τ| :=
        mul_le_mul_of_nonneg_left hLogAbs (inv_nonneg.mpr hτ.le)
  have hLogOne : 1 ≤ τ⁻¹ * |Real.log τ| := hInv.trans hInvLeLog
  have hScaled : 2 * Kconn * τ⁻¹ ≤ 2 * Kconn * (τ⁻¹ * |Real.log τ|) :=
    mul_le_mul_of_nonneg_left hInvLeLog (by positivity)
  have hKLog : K ≤ (1 + 2 * Kconn) * (τ⁻¹ * |Real.log τ|) := by
    dsimp [K]
    calc
      _ ≤ 1 + Kconn * (2 * τ⁻¹) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudgetLe hKconn)
      _ = 1 + 2 * Kconn * τ⁻¹ := by ring
      _ ≤ τ⁻¹ * |Real.log τ| + 2 * Kconn * (τ⁻¹ * |Real.log τ|) :=
        add_le_add hLogOne hScaled
      _ = (1 + 2 * Kconn) * (τ⁻¹ * |Real.log τ|) := by ring
  exact ⟨hKOne, hKBudget, hKLog⟩

/-- Actual selected-slab gauge-invariant norm bound, with the joint local remainder
as the pathwise input. All constants and the cutoff precede the slab data. -/
private theorem eventually_gaugeInvNorm_selectedSlab_of_interior_remainder_internal
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ _γ₁ : ℝ in 𝓝[>] (4 : ℝ),
      ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ Krough > (0 : ℝ), ∀ Krem : ℝ, 0 ≤ Krem →
      ∃ ε₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C > (0 : ℝ),
        ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
          ∀ {b : RestartState S ϰ a ε δ γ₀} {τ : ℝ≥0} {χ ρ : ℝ → ℝ}
            {d : Prepared S} {Bext : ℝ → Torus2 → OneFormVal 𝔤}
            {w : ℝ → TestDual (NoiseSpace 𝔤 V)} {u : StepPath S}
            {fullA : ℝ → TestDual (OneFormVal 𝔤)},
          let cap := stateCap S ϰ a ε δ γ₀ b
          0 < τ → τ ≤ cap →
          IsCapPreparation S C₀ ϰ cap b.val.1 d Bext →
          PreparedSlabBounds S C₀ ϰ a γ₀ cap b.val.1 d →
          HasIterationWitness S C₀ ϰ a Krough cap b.val.1 d →
          certifiedAt S ϰ cap τ χ ρ d Bext w →
          IsClosedStep S ϰ (τ : ℝ) χ ρ d w u →
          EqOn u.U fullA (Icc 0 (τ : ℝ)) →
          (∀ t ∈ Ioc 0 (τ : ℝ),
            ∃ (R : C(Torus2, OneFormVal 𝔤)) (J : C(Torus2, V)),
              IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
              IsRepresentedBy ((u.state t).Hminus - u.Z t) J ∧
              ‖R‖ ≤ Krem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) ∧
              ‖J‖ ≤ Krem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)) →
          ∀ t ∈ Ioc 0 (τ : ℝ),
            gaugeInvNorm S (kappaOf ϰ) (u.A t) (u.H t) ≤
              ENNReal.ofReal (C * ((τ : ℝ)⁻¹) ^ (4 : ℕ)) := by
  obtain ⟨Csm, hCsm, hCurvature⟩ :=
    exists_weighted_stateCap_preparedBackground_curvature_log_cap_internal S
  obtain ⟨_, _, hShift⟩ := exists_selectedSlab_shifted_connection_loss_le S
  filter_upwards [eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖),
    exists_prepared_higgs_split_with_remainder_bound S,
    eventually_firstSlab_connection_budget_uniform_internal S] with C₀ hC₀ hSplit hConn
  filter_upwards [hSplit, Proofs.eventually_iterationParameterBounds_internal,
    self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)] with γ₀ hSplit hPrm hγ₀
  filter_upwards [hSplit, hPrm] with γ₁ hSplit hPrm
  filter_upwards [hSplit, hPrm, eventually_slab_higgs_remainder_parameters_internal hγ₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num)] with a hSplit hPrm ha ha20
  filter_upwards [hSplit, hPrm, hConn hγ₀ ha.1 ha20.2, ha.2.2,
    eventually_exists_prepared_deterministic_higgs_slice_restart_from_split S,
    eventually_exists_admissible_short_witness_cutoff hγ₀]
    with ϰ hSplit hp hConn hRemParams hHiggs hCut
  intro Krough hKrough Krem hKrem
  obtain ⟨eD, heD, Kdet, hKdet, hDetSplit⟩ := hSplit Krough hKrough
  obtain ⟨eA, heA, Kconn, hKconn, hConnAt⟩ := hConn Krem hKrem
  obtain ⟨Cw, Kh, hCw, hKh, hDetHiggs⟩ := hHiggs
  let Klog : ℝ := 1 + 2 * Kconn
  let Cbg : ℝ := Csm + 4 * Krough
  let Ch : ℝ := Cw + 2 * Kh + 3 + Kdet + Krem
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; linarith [hCw, hKh, hKdet]
  obtain ⟨Cp, cp, Cout, hCp, hcp, _, hCout, hWitnessAt⟩ :=
    exists_selectedSlab_short_witness_and_inverse_bound_internal S hp.kappa_pos
      hp.kappa_lt_half hγ₀ (Cbg := Cbg) (Klog := Klog) (CΨ := 4 * Ch)
      (by dsimp only [Cbg]; linarith) (by dsimp only [Klog]; linarith)
      (mul_nonneg (by norm_num) hCh)
  obtain ⟨eK, heK, hSmallAt⟩ :=
    hCut (G := 1) (K₀ := 1 + Kconn) (c := cp / Cp) zero_le_one (by linarith)
      (div_pos hcp hCp)
  let ε₀ := min (min eD eA) (min eK (Real.exp (-1)))
  have hε₀D : ε₀ ≤ eD := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀A : ε₀ ≤ eA := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀K : ε₀ ≤ eK := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀log : ε₀ ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_right _ _)
  have hε₀pos : 0 < ε₀ := lt_min (lt_min heD.1 heA.1) (lt_min heK.1 (Real.exp_pos _))
  have hε₀sm : ε₀ ≤ 1 / 128 := hε₀D.trans heD.2
  refine ⟨ε₀, ⟨hε₀pos, hε₀sm⟩, 16 * Cout, mul_pos (by norm_num) hCout, ?_⟩
  intro ε hε δ hδ b τ χ ρ d Bext w u fullA cap hτ hτcap hPrep hSlab hWit hCert hClosed hFull hRem
  have hτpos : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hτcap' : (τ : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hτcap
  have hcapε : (cap : ℝ) ≤ ε :=
    (forecast_cap_le_min_internal S hε.1.le hδ.le b.val.1.Aplus b.val.1.Hplus b.val.2).trans
      (min_le_left _ _)
  have hcap₀ := hcapε.trans hε.2
  have hcapPos := hτpos.trans_le hτcap'
  have hcap₁ : (cap : ℝ) ≤ 1 := hcap₀.trans (hε₀sm.trans (by norm_num))
  have hτ₁ := hτcap'.trans hcap₁
  have hτ₀ := hτcap'.trans hcap₀
  have hτlog := hτ₀.trans hε₀log
  have hτA : (τ : ℝ) ∈ Ioc (0 : ℝ) eA := ⟨hτpos, hτ₀.trans hε₀A⟩
  have hτK : (τ : ℝ) ∈ Ioc (0 : ℝ) eK := ⟨hτpos, hτ₀.trans hε₀K⟩
  have hεHalf : ε ≤ 1 / 2 := hε.2.trans (hε₀sm.trans (by norm_num))
  have hτHalf : (τ : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨hτpos, hτ₀.trans (hε₀sm.trans (by norm_num))⟩
  have hγpos : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
  have hC₀n : 0 ≤ C₀ :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 108)
      (norm_nonneg S.bracket.toContinuousBilinearMap)).trans hC₀
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith [hp.kappa_lt_half]
  have hLoss := hShift hC₀n hp.base_pos.le hWeight hτpos hτ₁ hτcap' hPrep
  have hBg := hCurvature hp.a_pos.le (by linarith [ha20.2]) hKrough.le
    hε.1 hεHalf hτHalf hτcap' hPrep hWit
  have hSplitAt := hDetSplit ⟨hcapPos, hcap₀.trans hε₀D⟩ hPrep.1 hSlab hWit
  have hSys : IsDeterministicSystemSol S (cap : ℝ) d.B d.C d.H d.H₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSol, _⟩ := hPrep.1
    exact hSol
  have hDetAt := hDetHiggs hp.a_pos hcap₁ hτpos hτcap' hPrep hSys hKdet.le hSplitAt
  have hARem (t : ℝ) (ht : t ∈ Ioc 0 (τ : ℝ)) :
      ∃ R : C(Torus2, OneFormVal 𝔤),
        IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
          ‖R‖ ≤ Krem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) := by
    obtain ⟨R, _, hR, _, hRbound, _⟩ := hRem t ht
    exact ⟨R, hR, hRbound⟩
  have hHRem (t : ℝ) (ht : t ∈ Ioc 0 (τ : ℝ)) :
      ∃ J : C(Torus2, V), IsRepresentedBy ((u.state t).Hminus - u.Z t) J ∧
        ‖J‖ ≤ Krem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) := by
    obtain ⟨_, J, _, hJ, _, hJbound⟩ := hRem t ht
    exact ⟨J, hJ, hJbound⟩
  let A := (eLpNorm (fun x => S.ρ (d.g 0 x) (b.val.1.Hplus x))
    (ENNReal.ofReal (rOf ϰ)) volume).toReal
  let budget := (τ : ℝ) ^ (1 / 2 - 3 / rOf ϰ) * A ^ 2 + (τ : ℝ) ^ (-2 * lambda1Of ϰ)
  let K := 1 + Kconn * budget
  let G := (τ : ℝ) ^ (-deltaLossOf ϰ)
  let M := Ch * (A + (τ : ℝ) ^ (-2 * a))
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have ⟨hAcut, hAmp⟩ := preparedSlab_higgs_init_amplitude_le_internal S
    hγpos hτpos hτ₁ hτcap' ha.2.1 hSlab
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hκsmall : kappaOf ϰ ≤ 1 / 20 := hp.kappa_le_a.trans ha20.2.le
  have hSqSmall :
      (kappaOf ϰ) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hp.kappa_pos.le hκsmall 2
  have hExp : 3 / rOf ϰ + 2 * γ₀⁻¹ ≤ 3 / 2 := by
    rw [show 3 / rOf ϰ = 3 * (1 / rOf ϰ) by ring, hp.inv_r]
    linarith only [hInv, hSqSmall]
  have hLam : 0 ≤ lambda1Of ϰ := sq_nonneg _
  have hLamUpper : 2 * lambda1Of ϰ ≤ 1 := by linarith [hRemParams.1, ha20.2]
  obtain ⟨hK, hKB, hKlog⟩ := selected_slab_jet_budget_bounds_internal
    hτpos hτ₁ hτlog hA hAcut hExp hLam hLamUpper hKconn.le
  have hGn : 0 ≤ G := Real.rpow_nonneg hτpos.le _
  have hSmall' := hSmallAt (T := (τ : ℝ)) (A := A) (P := G) (K := K) hτK hA
    (by simpa only [one_div] using hAcut) hGn (by rw [one_mul])
    (zero_le_one.trans hK) hKB
  have hSmall : Cp * G * (τ : ℝ) ^ ((1 - kappaOf ϰ) / 2) * K ≤ cp := by
    calc
      _ = (G * (τ : ℝ) ^ ((1 - kappaOf ϰ) / 2) * K) * Cp := by ring
      _ ≤ cp := (le_div_iff₀ hCp).mp hSmall'
  have hM : 2 * M ≤ (4 * Ch) * (τ : ℝ) ^ (-(1 / γ₀)) := by
    calc
      _ ≤ (2 * Ch) * (2 * (τ : ℝ) ^ (-γ₀⁻¹)) := by
        simpa only [M, mul_assoc] using
          mul_le_mul_of_nonneg_left hAmp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCh)
      _ = _ := by rw [one_div]; ring
  intro t ht
  have hBackgroundFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext :=
    hPrep.2.2.1.1.2.1
  have hFlow : IsYMFlowOn S (Ioc 0 (t + (τ : ℝ))) Bext := by
    exact hBackgroundFlow.mono (Ioc_subset_Ioc_right (by linarith [ht.2, hτcap']))
  obtain ⟨Bslice, _, _, _, _, hBslice, _, _, _, _, _, v, hv, hJet⟩ :=
    hConnAt hτA hτcap' hPrep hSlab hCert hClosed hFull hcap₁ hARem t ht
  have hNeg : u.A t - torusContinuousTestDual Bslice ∈ negHolderSpace (-kappaOf ϰ) := by
    obtain ⟨f, hf, hf₀, _⟩ := hv.2.1
    rw [← hf₀]
    exact hf.1 0 ⟨le_rfl, hτpos.le⟩
  have hJet' : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
        (τ : ℝ) (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) ≤
      ENNReal.ofReal K :=
    hJet.trans (ENNReal.ofReal_le_ofReal (by dsimp only [K, budget, A]; linarith))
  obtain ⟨q, hq, hProfile⟩ :=
    exists_actual_total_closedStep_higgs_heat_bound_internal S hp.a_pos hp.gammaOne_gt
      hRemParams.1 hp.kappa_pos hp.kappa_lt_half hp.inv_r_lt.le hτpos hτ₁ hτcap' hcap₁
      hPrep hCert hClosed hFull hC₀ hCw hKh hKdet.le hKrem hRemParams.2
      hSplitAt hDetAt hHRem t ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFinal⟩ :=
    hWitnessAt ht.1 hτpos hτ₁ hτlog hC₀ hK hFlow hBslice hNeg hJet'
      hLoss.1 hSmall hq hProfile hM hBg hKlog
  exact hFinal

namespace Modified

open Proofs

universe uLaw

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- The selected-slab norm estimate on the actual modified run, with the ordinary
remainder bound applied on the same event as the certified closed step. -/
theorem selectedSlabGaugeInvNorm_forModifiedRuns_internal (S : YMHSetting n 𝔤 V) :
    ForModifiedRuns.{uLaw} S ℝ
      (fun _ _ _ C _ _ {ϰ _ _ _ _ _} [_] _ D _ R P W =>
        0 < C ∧ ∀ m : ℕ, ∀ᵐ x ∂P,
          let u := D.base.path (R.runInput W m x)
          let τ := R.τNN D W (m + 1) x
          ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
            gaugeInvNorm S (kappaOf ϰ) (u.A t) (u.H t) ≤
              ENNReal.ofReal (C * ((τ : ℝ)⁻¹) ^ (4 : ℕ))) := by
  classical
  intro χ hχ
  filter_upwards [eventually_gaugeInvNorm_selectedSlab_of_interior_remainder_internal S,
    interiorRemainder_of_closedStep S χ hχ] with C₀ hSlab hRem
  filter_upwards [hSlab, hRem] with γ₀ hSlab hRem
  filter_upwards [hSlab] with γ₁ hSlab
  filter_upwards [hSlab] with a hSlab
  filter_upwards [hSlab, hRem] with ϰ hSlab hRem
  obtain ⟨eRem, heRem, Crem, hCrem, hRemAt⟩ := hRem
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough hKrough => ?_⟩
  obtain ⟨eSlab, heSlab, C, hC, hSlabAt⟩ := hSlab Krough hKrough Crem hCrem.le
  let e := min eSlab (min eRem (10 ^ (-10 : ℤ)))
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min heSlab.1 (lt_min heRem (by norm_num)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨1, zero_lt_one, fun Kmid _ =>
    ⟨e, he, fun ε hε => ⟨1, zero_lt_one, fun Cchange _ => ?_⟩⟩⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨1, zero_lt_one, C, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL z hz hAz hHz R hRun
  obtain ⟨_, _, _, hPrepare, _, _, hEm, hFull, hPath⟩ := hOrd
  refine ⟨hC, fun m => ?_⟩
  have hSection (b : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ y ∂(P.map (testedWienerPath W)), (b, y) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW b)
  have hHit : ∀ᵐ x ∂P, R.runInput W m x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae (R.stop m) (clock_ne_top hRun.1 m)
      (hRun.1.2.2.2.1 m).1 hEm (Eventually.of_forall hSection)
  filter_upwards [hRun.1.2.2.2.2 m, hHit] with x hx hmem
  let i := R.runInput W m x
  let τ := R.τNN D W (m + 1) x
  let cap := stateCap S ϰ a ε δ γ₀ i.1
  let w := shiftNoise W (R.t m) x
  obtain ⟨hτ, hτcap, _, hCert, hClosed, _, hFullA, _⟩ := hx
  have hw : RegularNoisePath w :=
    ⟨hW.isDistribution_shiftNoise (R.t m) x, hW.continuous_shiftNoise (R.t m) x⟩
  obtain ⟨_, _, _, _, hFacts, _, _, _⟩ := hPath i.1 w hw hmem
  obtain ⟨hPrep, hBounds, hWit, _, _⟩ := hPrepare i.1
  have hCap : (cap : ℝ) ≤ ε := by
    dsimp only [cap, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hτRem : (τ : ℝ) ≤ eRem :=
    ((NNReal.coe_le_coe.mpr hτcap).trans hCap).trans
      (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRemHere :=
    hRemAt hτ hτcap hτRem hρ hPrep.1 hBounds hFacts hCert hClosed
  exact hSlabAt ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ.1
    hτ hτcap hPrep hBounds hWit hCert hClosed hFullA hRemHere

/-- The slice norm, conditional inverse-step estimates, and uniform moments hold
on one modified run, with the same parameters and mollifier. -/
theorem selectedSlabGaugeInvNorm_with_timeMomentRows_internal (S : YMHSetting n 𝔤 V) :
    WithModifiedRun.{uLaw} S (StepBounds × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × ℝ)
      (fun _ _ C₀ _ c _ _ B L₀ _ {ϰ _ _ δ _ _} [_] _ D k R P W =>
        StepEstimatesAt D k R P W c C₀ B.1 ∧
        RareErrorsAt D k R P W (B.2.1 δ) ∧
        UniformAt D k R P W L₀ (B.2.2.1 δ) ∧
        0 < B.2.2.2 ∧ ∀ m : ℕ, ∀ᵐ x ∂P,
          let u := D.base.path (R.runInput W m x)
          let τ := R.τNN D W (m + 1) x
          ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
            gaugeInvNorm S (kappaOf ϰ) (u.A t) (u.H t) ≤
              ENNReal.ofReal (B.2.2.2 * ((τ : ℝ)⁻¹) ^ (4 : ℕ))) := by
  have hUniform := uniformIterationGoal_internal_thm.{uLaw, _, _} S
  have hRare := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  unfold uniformIterationGoal at hUniform
  unfold rareErrorsGoal at hRare
  have hRows := rareErrors_forModifiedRuns_prod
    (stepEstimates_forModifiedRuns_internal.{uLaw, _, _} S)
    (rareErrors_forModifiedRuns_prod hRare
      (rareErrors_forModifiedRuns_prod hUniform
        (selectedSlabGaugeInvNorm_forModifiedRuns_internal.{uLaw} S)))
  refine withModifiedRun_of_forModifiedRuns_internal.{uLaw} S hRows id ?_
  intro χ ρ C₀ Krough C Krem b L₀ z ϰ a ε δ γ₀ Ω mΩ 𝓕 D k R P W h
  exact h

end Modified

end YangMillsGlobal
