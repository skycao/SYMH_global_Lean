/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparationSelection

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Fixed-history bounds for the ordinary forecast -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "ConnKernel" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

/-- Internal (#100; C7). Fixed-history integrability and the cap-independent forecast bound. -/
@[expose] def ordinaryForecastMajorant_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ ρ ∈ mollifierClass,
    ∀ (Krough K δ₀ : ℝ), 0 < Krough → 0 < K → 0 < δ₀ →
    ∃ Cchange > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W →
      ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
        (Bext Bstar : ℝ → Torus2 → Conn) (v : Ω → TransferRows 𝔤 V),
        let T := stateCap S ϰ a ε δ γ₀ b
        let z := b.val.1
        let zstar := plannedSplit d T
        let tstar := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
        0 < T → 0 < tstar →
        IsCapPreparation S C₀ ϰ T z d Bext →
        PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
        HasIterationWitness S C₀ ϰ a Krough T z d →
        IsSmoothYMFlowFrom S zstar.Aplus Bstar →
        (∀ᵐ x ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
          IsLinearLimit ϰ T χ ρ d.q d.p (W x) U Z ∧ IsRepresentedBy Hplus zstar.Hplus ∧
          IsTransfer S (kappaOf ϰ) tstar Bstar Hplus (U T) (Z T) (v x)) →
        ForecastRowsBound P
          (fun x => iterationTerms S γ₁ K tstar Bstar zstar.Hplus (v x))
          (fun x => forecastMajorant S γ₁ K tstar Bstar zstar.Hplus (v x))
          (Cchange * (tstar : ℝ)⁻¹)

/-- Internal (#100; C7). The deterministic budgets absorb the five rough-jump terms into
the inverse forecast duration. -/
theorem forecastJump_budget_le_internal
    {T t L a κ α r γ₀ D Din Dout J : ℝ}
    (hT : T ∈ Ioc 0 (1 / 2)) (ht : t ∈ Ioc 0 (1 / 2))
    (hL : 0 ≤ L) (hLT : L ≤ T⁻¹) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hκ₈ : κ ≤ 1 / 8) (hα₁ : α ≤ 1 / 16) (hD : 0 ≤ D)
    (hReg : 0 ≤ 2 - 4 * α - κ - 4 / r - 4 / γ₀)
    (hRough : 0 ≤ 2 - 4 * α - 3 * κ - 4 * a)
    (hLag₁ : 0 ≤ 1 / 4 - 3 * α - 2 * a)
    (hLag₂ : 0 ≤ 1 / 4 - 2 * α - 4 * a)
    (hDin : Din ≤ D * T ^ (-1 - 2 * α)) (hDout : Dout ≤ D * t ^ (-1 - 2 * α))
    (hJ : J ^ 2 ≤ D * T ^ (-2 * α) *
      (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ) * L ^ (4 * a))) :
    t⁻¹ + T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * Din +
      T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * Dout +
      T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * J ^ 2 +
      T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
        (L ^ (2 * a) * T ^ (-α) + L ^ (4 * a)) ≤ (3 + 4 * D) * t⁻¹ := by
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  have hT₀ : 0 ≤ T := hT.1.le
  have ht₀ : 0 ≤ t := ht.1.le
  have hTp (e : ℝ) (he : 0 ≤ e) : T ^ e ≤ 1 :=
    Real.rpow_le_one hT.1.le hT₁ he
  have htp (e : ℝ) (he : -1 ≤ e) : t ^ e ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ he
  have hLp (e : ℝ) (he : 0 ≤ e) : L ^ e ≤ T ^ (-e) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow hL hLT he
  have hLag : (T + t) ^ (1 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith [hT.2, ht.2]) (by norm_num)
  have hIn :
      T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * Din ≤ D * t⁻¹ := calc
    _ ≤ T ^ (-2 * α + 4 / 3) * t ^ (-1 / 3 : ℝ) * (D * T ^ (-1 - 2 * α)) := by
      gcongr
    _ = D * T ^ (1 / 3 - 4 * α) * t ^ (-1 / 3 : ℝ) := by
      have hp : T ^ (1 / 3 - 4 * α) = T ^ (-2 * α + 4 / 3) * T ^ (-1 - 2 * α) := by
        rw [← Real.rpow_add hT.1]
        congr 1
        ring
      rw [hp]
      ring
    _ ≤ D * 1 * t⁻¹ := by
      gcongr
      · exact hTp _ (by linarith)
      · exact htp _ (by norm_num)
    _ = _ := by ring
  have hOut :
      T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * Dout ≤ D * t⁻¹ := calc
    _ ≤ T ^ (-2 * α + 1 / 2) * t ^ (-2 * α + 1 / 2) * (D * t ^ (-1 - 2 * α)) := by
      gcongr
    _ = D * T ^ (-2 * α + 1 / 2) * t ^ (-1 / 2 - 4 * α) := by
      have hp : t ^ (-1 / 2 - 4 * α) = t ^ (-2 * α + 1 / 2) * t ^ (-1 - 2 * α) := by
        rw [← Real.rpow_add ht.1]
        congr 1
        ring
      rw [hp]
      ring
    _ ≤ D * 1 * t⁻¹ := by
      gcongr
      · exact hTp _ (by linarith)
      · exact htp _ (by linarith)
    _ = _ := by ring
  have hJump :
      T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) * J ^ 2 ≤ 2 * D * t⁻¹ := calc
    _ ≤ T ^ (-2 * α + 1 - κ) * t ^ (-1 + κ) *
        (D * T ^ (-2 * α) *
          (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ) * T ^ (-(4 * a)))) := by
      refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans ?_
      gcongr
      exact hLp _ (by positivity)
    _ = D * (T ^ (2 - 4 * α - κ - 4 / r - 4 / γ₀) + T ^ (2 - 4 * α - 3 * κ - 4 * a)) *
        t ^ (-1 + κ) := by
      rw [show 2 - 4 * α - κ - 4 / r - 4 / γ₀ =
        (-2 * α + 1 - κ) + (-2 * α) + (1 - 4 / r - 4 / γ₀) by ring,
        show 2 - 4 * α - 3 * κ - 4 * a =
          (-2 * α + 1 - κ) + (-2 * α) + (1 - 2 * κ) + -(4 * a) by ring]
      simp only [Real.rpow_add hT.1]
      ring
    _ ≤ D * (1 + 1) * t⁻¹ := by
      gcongr
      · exact hTp _ hReg
      · exact hTp _ hRough
      · exact htp _ (by linarith)
    _ = _ := by ring
  have hRem :
      T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * (T + t) ^ (1 / 8 : ℝ) *
        (L ^ (2 * a) * T ^ (-α) + L ^ (4 * a)) ≤ 2 * t⁻¹ := calc
    _ ≤ T ^ (-2 * α + 1 / 4) * t ^ (-3 / 8 - 2 * κ) * 1 *
        (T ^ (-(2 * a)) * T ^ (-α) + T ^ (-(4 * a))) := by
      gcongr
      · exact hLp _ (by positivity)
      · exact hLp _ (by positivity)
    _ = (T ^ (1 / 4 - 3 * α - 2 * a) + T ^ (1 / 4 - 2 * α - 4 * a)) *
        t ^ (-3 / 8 - 2 * κ) := by
      rw [show 1 / 4 - 3 * α - 2 * a = (-2 * α + 1 / 4) + -(2 * a) + (-α) by ring,
        show 1 / 4 - 2 * α - 4 * a = (-2 * α + 1 / 4) + -(4 * a) by ring]
      simp only [Real.rpow_add hT.1]
      ring
    _ ≤ (1 + 1) * t⁻¹ := by
      gcongr
      · exact hTp _ hLag₁
      · exact hTp _ hLag₂
      · exact htp _ (by linarith)
    _ = _ := by ring
  linarith only [hIn, hOut, hJump, hRem]

/-- Internal (#100; C7). The adjacent smooth time scale absorbs the losses in the
connection cross term. -/
theorem forecastCross_budget_le_internal {T t H D α : ℝ}
    (hT : T ∈ Ioc 0 1) (ht : 0 < t) (htH : t ≤ H) (hH : H ≤ 1)
    (hD : 0 ≤ D) (hScale : T ≤ D * H ^ (1 / 10 : ℝ)) (hα : α ≤ 1 / 128) :
    T ^ (1 / 2 - α) * t ^ (-1 / 2 - 2 * α) * H ^ (-1 / 2 - α) ≤
      D ^ (1 / 4 : ℝ) * t⁻¹ := by
  have hHpos := ht.trans_le htH
  have hH₀ := hHpos.le
  have hTp : T ^ (1 / 2 - α) ≤ T ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith)
  have hTq : T ^ (1 / 4 : ℝ) ≤ D ^ (1 / 4 : ℝ) * H ^ (1 / 40 : ℝ) := by
    refine (Real.rpow_le_rpow hT.1.le hScale (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
    rw [Real.mul_rpow hD (Real.rpow_nonneg hH₀ _), ← Real.rpow_mul hH₀]
    norm_num
  have ht₀ := ht.le
  have hT₀ := hT.1.le
  have htPow : t ^ (-1 / 2 - 2 * α) = t⁻¹ * t ^ (1 / 2 - 2 * α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    congr 1
    ring
  calc
    _ ≤ (D ^ (1 / 4 : ℝ) * H ^ (1 / 40 : ℝ)) * t ^ (-1 / 2 - 2 * α) *
        H ^ (-1 / 2 - α) := by
      gcongr
      exact hTp.trans hTq
    _ ≤ (D ^ (1 / 4 : ℝ) * H ^ (1 / 40 : ℝ)) * (t⁻¹ * H ^ (1 / 2 - 2 * α)) *
        H ^ (-1 / 2 - α) := by
      rw [htPow]
      have hp : t ^ (1 / 2 - 2 * α) ≤ H ^ (1 / 2 - 2 * α) :=
        Real.rpow_le_rpow ht₀ htH (by linarith)
      gcongr
    _ = D ^ (1 / 4 : ℝ) * t⁻¹ * H ^ (1 / 40 - 3 * α) := by
      have hp : H ^ (1 / 40 - 3 * α) =
          H ^ (1 / 40 : ℝ) * H ^ (1 / 2 - 2 * α) * H ^ (-1 / 2 - α) := by
        rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
        congr 1
        ring
      rw [hp]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hH₀ hH (by linarith))

/-- Internal (#100; C7). The forecast time scale bounds the Higgs factor after
interpolation between the spatial four norm and the pointwise bound. -/
theorem forecastHiggs_budget_le_internal {t Q R M γ₀ γ₁ : ℝ}
    (ht : t ∈ Ioc 0 1) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hQR : Q ≤ M * R) (hγ : 0 ≤ γ₁ - 2) (hγ' : γ₁ - 2 ≤ γ₀)
    (hRscale : R ^ γ₀ ≤ t⁻¹) :
    Q ^ (γ₁ - 2) ≤ max 1 (M ^ γ₀) * t⁻¹ := by
  by_cases hQ₁ : Q ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one hQ hQ₁ hγ
      _ ≤ t⁻¹ := (one_le_inv₀ ht.1).2 ht.2
      _ ≤ _ := le_mul_of_one_le_left (inv_nonneg.mpr ht.1.le) (le_max_left _ _)
  · have hγ₀ : 0 ≤ γ₀ := hγ.trans hγ'
    calc
      _ ≤ Q ^ γ₀ := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hQ₁) hγ'
      _ ≤ (M * R) ^ γ₀ := Real.rpow_le_rpow hQ hQR hγ₀
      _ = M ^ γ₀ * R ^ γ₀ := Real.mul_rpow hM hR
      _ ≤ _ := mul_le_mul (le_max_right _ _) hRscale
        (Real.rpow_nonneg hR _) (zero_le_one.trans (le_max_left _ _))

/-- Internal (#100; C7). Interpolate the spatial sixth norm using a pointwise
bound and the fourth norm. -/
theorem forecastHiggs_six_norm_le_internal {f : Torus2 → V} (hf : Continuous f)
    {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    eLpNorm f 6 volume ^ (3 : ℕ) ≤ ENNReal.ofReal M * eLpNorm f 4 volume ^ (2 : ℕ) := by
  let μ : Measure Torus2 := volume
  let m := ENNReal.ofReal M
  have hPoint (x : Torus2) : ‖f x‖ₑ ^ (6 : ℝ) ≤ m ^ 2 * ‖f x‖ₑ ^ (4 : ℝ) := by
    have hx : ‖f x‖ₑ ≤ m := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h x)
    rw [show (6 : ℝ) = 2 + 4 by norm_num, ENNReal.rpow_add_of_nonneg 2 4
      (by norm_num) (by norm_num), ENNReal.rpow_two]
    exact mul_le_mul' (pow_le_pow_left' hx 2) le_rfl
  have hIntegral := lintegral_mono (μ := μ) hPoint
  have hMeas : Measurable (fun x => ‖f x‖ₑ ^ (4 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp hf.enorm.measurable
  rw [lintegral_const_mul _ hMeas] at hIntegral
  have hLp₆ := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (μ := μ) (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  have hLp₄ := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (μ := μ) (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  rw [hLp₆, hLp₄, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  refine (ENNReal.rpow_le_rpow hIntegral (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

/-- Internal (#100; C7). Pointwise agreement with a measurable version gives
product-measure agreement for an almost surely continuous field. -/
private theorem forecast_joint_ae_eq_internal {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {F : Ω → Torus2 → E} {G : Torus2 × Ω → E} (hG : StronglyMeasurable G)
    (hF : ∀ᵐ ω ∂P, Continuous (F ω))
    (h : ∀ x, ∀ᵐ ω ∂P, G (x, ω) = F ω x) :
    G =ᵐ[(volume : Measure Torus2).prod P] fun p => F p.2 p.1 := by
  borelize E
  let R (j : ℕ) := (stronglyMeasurable_id (α := Torus2)).approx j
  let Z (j : ℕ) (p : Torus2 × Ω) := G (R j p.1, p.2)
  have hm (j : ℕ) : StronglyMeasurable (Z j) :=
    (hG.measurable.comp (((R j).measurable.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have hEval : ∀ᵐ ω ∂P, ∀ j (x : (R j).range), G (x, ω) = F ω x :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x => h x
  have hLim : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun j => Z j (x, ω)) atTop (𝓝 (F ω x)) := by
    filter_upwards [hF, hEval] with ω hω he x
    exact ((hω.tendsto x).comp
      ((stronglyMeasurable_id (α := Torus2)).tendsto_approx x)).congr fun j =>
        (he j ⟨R j x, SimpleFunc.mem_range_self _ _⟩).symm
  let U (p : Torus2 × Ω) := F p.2 p.1
  have hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae hLim).mono fun p hp => hp p.1)
  have hEq : G =ᵐ[(volume : Measure Torus2).prod P] hU.mk U := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hG.measurable hU.stronglyMeasurable_mk.measurable)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hU.ae_eq_mk] with x hx
    filter_upwards [h x, hx] with ω h₁ h₂
    exact h₁.trans h₂
  exact hEq.trans hU.ae_eq_mk.symm

/-- Internal (#100; C7). The connection transfer on a fixed ordinary history
is jointly square integrable and its spatial tests satisfy the glued Wiener estimate. -/
theorem forecastConnection_window_moments_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T t : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : t ∈ Ioc 0 (1 / 128))
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {A : Torus2 → Conn} {Bstar : ℝ → Torus2 → Conn}
    (hBstar : IsSmoothYMFlowFrom S A Bstar)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (u : Ω → ℝ → Torus2 → Conn)
    (hu : ∀ᵐ ω ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W ω) U Z ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bstar (U T) (u ω)) :
    MemLp (fun p : Torus2 × Ω => u p.2 t p.1) 2 ((volume : Measure Torus2).prod P) ∧
      ∀ ψ : Torus2 → Conn, MemLp ψ 2 →
        let X ω := ∫ x, inner ℝ (ψ x) (u ω t x)
        let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ x, ‖curvature S (B r) x 0 1‖
        let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in (0 : ℝ)..T, curvSup d.B r) + ∫ r in (0 : ℝ)..t, curvSup Bstar r))
        MemLp X 2 P ∧ eLpNorm X 2 P ≤ ENNReal.ofReal
          (2 * growth * Real.sqrt T * Real.sqrt (∫ x, ‖ψ x‖ ^ 2)) := by
  classical
  let B r := Bstar (-T + r)
  have hB : IsYMFlowOn S (Icc T (0 + 2)) B :=
    (hBstar.1.comp_const_add (-T)).mono fun r hr =>
      show -T + r ∈ Ici (0 : ℝ) from by
        simpa only [mem_Ici, sub_eq_add_neg, add_comm] using sub_nonneg.mpr hr.1
  have hBA : (fun r => B (T + r)) = Bstar := by
    funext r
    simp only [B, ← add_assoc, neg_add_cancel, zero_add]
  have hT₂ : T < 0 + 2 := by linarith [hT.2]
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S hT₂ hB
  let Q : ConnKernel := fun r y b x => ∫ w, (Kp b x w).comp (d.q r y T w)
  let U (ω : Ω) := if h : ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W ω) U Z ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bstar (U T) (u ω) then
        h.choose T else 0
  have hW₀ (ω : Ω) : W ω 0 = 0 := hW.zero ω
  have hu' : ∀ᵐ ω ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - 0) χ ρ (fun r y v x => d.q (0 + r) y (0 + v) x)
        (fun r y v x => d.p (0 + r) y (0 + v) x) (fun r => W ω (0 + r) - W ω 0) F Z ∧
      U ω = F (T - 0) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t (fun r => B (T + r)) (U ω) (u ω) := by
    filter_upwards [hu] with ω hω
    obtain ⟨Z, hF, hProp⟩ := hω.choose_spec
    simpa only [sub_zero, zero_add, hW₀, hBA, U, dite_eq_left hω] using
      (show ∃ F Z, IsLinearLimit ϰ T χ ρ d.q d.p (W ω) F Z ∧
        hω.choose T = F T ∧
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bstar (hω.choose T) (u ω) from
        ⟨hω.choose, Z, hF, rfl, hProp⟩)
  have hVal := roughJump_glued_value_window_internal S hW hκ hκ₁ hT ht le_rfl hT.1 hd
    hB hqp hKp hχ hρ U u hu'
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _⟩ := hd
  have hq' : IsCovHeatKernelCurv S S.bracket (T - 0) (fun r => d.B (0 + r)) d.q := by
    simpa only [sub_zero, zero_add] using hq
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hQ (r : ℝ) (_ : r ∈ Ioo 0 T) (y : Torus2) (b : ℝ) (_ : b ∈ Ioc T (0 + 2))
      (x : Torus2) : Q r y b x = ∫ w, (Kp b x w).comp (d.q (r - 0) y (T - 0) w) := by
    simp only [Q, sub_zero]
  have h₁ : T < T + t := by linarith [ht.1]
  have h₂ : T + t ≤ 0 + 2 := by linarith [hT.2, ht.2]
  obtain ⟨G, hG, hLim⟩ := hW.noiseConn.exists_stronglyMeasurable_jumpField S
    le_rfl hT.1 hInit.1.2.1 hInt hB hq' hqp hKp hQ h₁ h₂
  have huG (x : Torus2) : (fun ω => G (x, ω)) =ᵐ[P] fun ω => u ω t x :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hVal x))
  have huCont : ∀ᵐ ω ∂P, Continuous (u ω t) := by
    filter_upwards [hu] with ω ⟨_, _, _, hProp⟩
    exact continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hProp.1.1 (show t ∈ Ioc 0 t from ⟨ht.1, le_rfl⟩)).continuous
  have hG₂ := hW.noiseConn.memLp_jumpField S le_rfl hT.1 hInit.1.2.1 hInt hB hq'
    hqp hKp hQ h₁ h₂ hG.aestronglyMeasurable hLim
  have hRow := MemLp.ae_eq (forecast_joint_ae_eq_internal hG huCont huG) hG₂
  refine ⟨hRow, ?_⟩
  intro ψ hψ X curvSup growth
  let R := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in (0 : ℝ)..T, curvSup d.B r) + ∫ r in T..(T + t), curvSup B r))
  have hR : R = growth := by
    dsimp only [R, growth]
    rw [← hBA]
    congr 3
    have hShift := intervalIntegral.integral_comp_add_left (curvSup B) T
      (a := (0 : ℝ)) (b := t)
    simpa only [add_zero] using hShift.symm
  obtain ⟨D, hD, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  have hQbd (x : Torus2) (r : ℝ) (hr : r ∈ Ioo 0 T) (y : Torus2) :
      ‖Q r y (T + t) x‖ ≤ R * (D / t) := by
    have hBase := norm_jumpKernel_le_of_Ioc S hInit.1.2.1 hB hq' hqp hKp hQ hr ⟨h₁, h₂⟩ y x
    have hCurv : (∫ v₀ in r..T, curvSup d.B v₀) ≤ ∫ v₀ in (0 : ℝ)..T, curvSup d.B v₀ :=
      intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
        (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
    have hLag : 0 < T + t - r := by linarith [hr.2]
    have hFlat : torusHeatKernel (T + t - r) (x - y) ≤ D / t :=
      (hHeat hLag (by linarith [hT.2, ht.2, hr.1]) (x - y)).trans
        (div_le_div_of_nonneg_left (by positivity) ht.1 (by linarith [hr.2]))
    refine hBase.trans (mul_le_mul ?_ hFlat (torusHeatKernel_pos hLag _).le (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hCurv le_rfl) (by positivity))
  let e := stdOrthonormalBasis ℝ Conn
  have hMom := hW.noiseConn.eLpNorm_integral_inner_windowField_le le_rfl hT.1
    (contDiffOn_jumpKernel_source S hB hq' hqp hKp hQ ⟨h₁, h₂⟩) hQbd
    (fun _ hs _ => (continuous_jumpKernel_field S hB hq' hqp hKp hQ hs ⟨h₁, h₂⟩).1.comp
      (continuous_const.prodMk continuous_id)) hRow.aestronglyMeasurable hVal hψ e
    (le_rfl : (2 : ℝ) ≤ 2)
  have hVar := (setIntegral_sum_sq_integral_inner_jumpKernel_le S hInit.1.2.1 hInt hB
    hq' hqp hKp hQ hT.1 h₁ h₂ hψ e).2
  have hPow : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((∫ r in (0 : ℝ)..T, curvSup d.B r) + ∫ r in T..(T + t), curvSup B r)) = R ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hPow, sub_zero] at hVar
  have hSq := Real.sqrt_le_sqrt hVar
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (show 0 ≤ R by positivity),
    Real.sqrt_mul hT.1.le, hR] at hSq
  have hFour : Real.sqrt ((2 : ℝ) + 2) = 2 := by
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ENNReal.ofReal_ofNat, hFour] at hMom
  exact ⟨hMom.1, hMom.2.trans (ENNReal.ofReal_le_ofReal (by linarith only [hSq]))⟩

/-- Internal (#100; C7). The inverse-index cap remains below the ε ceiling. -/
private theorem forecast_cap_le_epsilon_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 ≤ ε) (A : Torus2 → Conn) (H : Torus2 → V) (L : ℕ) :
    (capOf S ε δ r γ₀ A H L : ℝ) ≤ ε := by
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hε)
  exact (min_le_left _ _).trans ((min_le_left _ _).trans
    (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A H))

/-- Internal (#100; C7). The signed bracket has a finite absolute first moment whenever the
terminal connection field has a finite joint second moment. -/
theorem forecastBracket_integrable_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Torus2 → 𝔤} (hF : Continuous F) {u : Torus2 × Ω → Conn}
    (hu : MemLp u 2 ((volume : Measure Torus2).prod P)) :
    Integrable (fun ω => 2 * ∫ x, inner ℝ (F x) (S.bracket (u (x, ω) 0) (u (x, ω) 1))) P := by
  borelize 𝔤 Conn
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let μ := (volume : Measure Torus2).prod P
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let f (p : Torus2 × Ω) := inner ℝ (F p.1) (S.bracket (u p 0) (u p 1))
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 (mem_univ _))
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hU (j : Fin 2) : AEStronglyMeasurable (fun p => u p j) μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hB : AEStronglyMeasurable (fun p => S.bracket (u p 0) (u p 1)) μ :=
    S.bracket.toContinuousBilinearMap.continuous₂.comp_aestronglyMeasurable
      ((hU 0).prodMk (hU 1))
  have hFm : AEStronglyMeasurable (fun p : Torus2 × Ω => F p.1) μ :=
    (hF.measurable.comp measurable_fst).aestronglyMeasurable
  have hSq : Integrable (fun p => ‖u p‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hu.integrable_norm_rpow (by norm_num) (by norm_num)
  have hf : Integrable f μ := by
    apply (hSq.const_mul (M * N)).mono' (hFm.inner hB)
    filter_upwards with p
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hbr := S.bracket.toContinuousBilinearMap.le_opNorm₂ (u p 0) (u p 1)
    have hbr' : ‖S.bracket (u p 0) (u p 1)‖ ≤ N * ‖u p‖ * ‖u p‖ :=
      hbr.trans (by gcongr <;> exact PiLp.norm_apply_le _ _)
    calc
      _ ≤ M * (N * ‖u p‖ * ‖u p‖) := by
        gcongr
        exact hM p.1 (mem_univ _)
      _ = _ := by ring
  exact hf.integral_prod_right.const_mul 2

/-- Internal (#100; C7). A quadratic-mean bound controls the absolute expectation
on a probability space. -/
theorem forecastMeanAbs_le_internal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f P) (hC : 0 ≤ C)
    (hBound : eLpNorm f 2 P ≤ ENNReal.ofReal C) :
    Integrable f P ∧ (∫ ω, |f ω| ∂P) ≤ C := by
  have h₁ : eLpNorm f 1 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hBound
  have hLp : MemLp f 1 P := h₁.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable f P := memLp_one_iff_integrable.mp hLp
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hf] at h₁
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  simpa only [← Real.norm_eq_abs, ofReal_norm] using h₁

/-- Internal (#100; C7). Integration by parts transfers a spatial test moment
to the absolute curvature cross term. -/
theorem forecastCurl_cross_of_test_moment_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Torus2 → Conn} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hF : ContDiff ℝ 1 ((fun x => curvature S A x 0 1) ∘ torusProj))
    {u : Ω → Torus2 → Conn} (hu : ∀ᵐ ω ∂P, ContDiff ℝ 1 (u ω ∘ torusProj)) {M : ℝ}
    (hM : 0 ≤ M) :
    let X ω := ∫ x, inner ℝ (covDivCurvature S A x) (u ω x)
    let c ω := 2 * ∫ x, inner ℝ (curvature S A x 0 1) (covariantCurl S A (u ω) x)
    MemLp X 2 P → eLpNorm X 2 P ≤ ENNReal.ofReal M →
    Integrable c P ∧ (∫ ω, |c ω| ∂P) ≤ 2 * M := by
  intro X c hLp hBound
  have hEq : c =ᵐ[P] fun ω => 2 * X ω := by
    filter_upwards [hu] with ω hω
    let F (x : Torus2) := curvature S A x 0 1
    have hCodiff (x : Torus2) :
        (WithLp.toLp 2 fun j : Fin 2 =>
          if j = 0 then covD S.bracket A 1 F x else -covD S.bracket A 0 F x : Conn) =
          covDivCurvature S A x := by
      ext j
      fin_cases j
      · simp [F, covDivCurvature_apply_zero]
      · simp [F, covDivCurvature_apply_one]
    have hp := integral_inner_covariantCurl_eq_codiff S.bracket S.inner_bracket_left
      A (u ω) F hA hω hF
    simp_rw [hCodiff] at hp
    change (∫ x, inner ℝ (covariantCurl S A (u ω) x) (F x)) =
      ∫ x, inner ℝ (u ω x) (covDivCurvature S A x) at hp
    calc
      _ = 2 * (∫ x, inner ℝ (covariantCurl S A (u ω) x) (F x)) := by
        exact congrArg ((2 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun _ =>
          real_inner_comm _ _))
      _ = 2 * (∫ x, inner ℝ (u ω x) (covDivCurvature S A x)) := by rw [hp]
      _ = _ := by
        exact congrArg ((2 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun _ =>
          real_inner_comm _ _))
  obtain ⟨hX, hMean⟩ := forecastMeanAbs_le_internal hLp.aestronglyMeasurable hM hBound
  refine ⟨(hX.const_mul 2).congr hEq.symm, ?_⟩
  rw [integral_congr_ae (hEq.mono fun _ he => congrArg abs he)]
  simp_rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), integral_const_mul]
  exact mul_le_mul_of_nonneg_left hMean (by norm_num)

/-- Internal (#100; C7). Integrable forecast rows with bounds on the three nonnegative
contributions yield the signed comparison and the mean bound. -/
theorem forecastRowsBound_of_moments_internal
    (S : YMHSetting n 𝔤 V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {γ₁ K t Csq Ccross Chiggs : ℝ} (hK : 0 ≤ K)
    {B : ℝ → Torus2 → Conn} {H : Torus2 → V} {v : Ω → TransferRows 𝔤 V}
    (hB : ContDiff ℝ 2 (B t ∘ torusProj))
    (hv : ∀ᵐ ω ∂P, ContDiff ℝ 2 ((v ω).a t ∘ torusProj)) :
    let F x := curvature S (B t) x 0 1
    let J ω := covariantCurl S (B t) ((v ω).a t)
    let q ω := ∫ x, ‖J ω x‖ ^ 2
    let d ω := ∫ x, ‖covCodiff S.bracket (B t) ((v ω).a t) x‖ ^ 2
    let c ω := 2 * ∫ x, inner ℝ (F x) (J ω x)
    let b ω := 2 * ∫ x, inner ℝ (F x) (S.bracket ((v ω).a t x 0) ((v ω).a t x 1))
    let h ω := K * (eLpNorm H 4 volume).toReal ^ (γ₁ - 4) *
      |∫ x, ‖(v ω).hplus t x‖ ^ 2 * inner ℝ ((v ω).hplus t x) ((v ω).hminus t x)|
    Integrable q P → Integrable d P → Integrable c P → Integrable b P → Integrable h P →
    (∫ ω, q ω + d ω ∂P) ≤ Csq * t⁻¹ →
    (∫ ω, |c ω| ∂P) ≤ Ccross * t⁻¹ →
    (∫ ω, h ω ∂P) ≤ Chiggs * t⁻¹ →
    ForecastRowsBound P (fun ω => iterationTerms S γ₁ K t B H (v ω))
      (fun ω => forecastMajorant S γ₁ K t B H (v ω)) ((2 * Csq + Ccross + Chiggs) * t⁻¹) := by
  intro F J q d c b h hq hd hc hb hh hSq hCross hHiggs
  have hy : Integrable (fun ω => q ω + c ω + b ω + h ω) P :=
    ((hq.add hc).add hb).add hh
  have hM : Integrable (fun ω => 2 * q ω + |c ω| + d ω + h ω) P :=
    (((hq.const_mul 2).add hc.abs).add hd).add hh
  have hq₀ (ω : Ω) : 0 ≤ q ω := integral_nonneg fun _ => sq_nonneg _
  have hd₀ (ω : Ω) : 0 ≤ d ω := integral_nonneg fun _ => sq_nonneg _
  have hh₀ (ω : Ω) : 0 ≤ h ω :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (abs_nonneg _)
  change Integrable (fun ω => q ω + c ω + b ω + h ω) P ∧
    Integrable (fun ω => 2 * q ω + |c ω| + d ω + h ω) P ∧
    (∀ᵐ ω ∂P, q ω + c ω + b ω + h ω ≤ 2 * q ω + |c ω| + d ω + h ω ∧
      0 ≤ 2 * q ω + |c ω| + d ω + h ω) ∧
    (∫ ω, 2 * q ω + |c ω| + d ω + h ω ∂P) ≤ _
  refine ⟨hy, hM, ?_, ?_⟩
  · filter_upwards [hv] with ω hω
    have he := (two_mul_integral_inner_curvature_bracket_eq S (B t) ((v ω).a t) hB hω).1
    have hGrad : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x, ‖covD S.bracket (B t) j (fun y => (v ω).a t y i) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    change b ω = q ω + d ω - _ at he
    constructor
    · linarith only [he, hGrad, le_abs_self (c ω)]
    · linarith only [hq₀ ω, hd₀ ω, hh₀ ω, abs_nonneg (c ω)]
  · calc
      _ = ((2 * (∫ ω, q ω ∂P) + ∫ ω, |c ω| ∂P) + ∫ ω, d ω ∂P) +
          ∫ ω, h ω ∂P := by
        have hac := integral_add (hq.const_mul (2 : ℝ)) hc.abs
        have had := integral_add ((hq.const_mul (2 : ℝ)).add hc.abs) hd
        have hah := integral_add (((hq.const_mul (2 : ℝ)).add hc.abs).add hd) hh
        simp only [Pi.add_apply] at hac had hah
        rw [hah, had, hac, integral_const_mul]
      _ ≤ _ := by
        have hqd : (∫ ω, q ω + d ω ∂P) = (∫ ω, q ω ∂P) + ∫ ω, d ω ∂P :=
          integral_add hq hd
        rw [hqd] at hSq
        have hDiv : 0 ≤ ∫ ω, d ω ∂P := integral_nonneg hd₀
        linarith only [hSq, hCross, hHiggs, hDiv]

/-- Internal (#100; C7). The remaining fixed-history estimates, with one constant per
contribution to the majorant. -/
@[expose] def ordinaryForecastMomentControls_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ ρ ∈ mollifierClass,
    ∀ (Krough K δ₀ : ℝ), 0 < Krough → 0 < K → 0 < δ₀ →
    ∃ Csq > (0 : ℝ), ∃ Ccross > (0 : ℝ), ∃ Chiggs > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W →
      ∀ (b : RestartState S ϰ a ε δ γ₀) (d : Prepared S)
        (Bext Bstar : ℝ → Torus2 → Conn) (v : Ω → TransferRows 𝔤 V),
        let T := stateCap S ϰ a ε δ γ₀ b
        let z := b.val.1
        let zstar := plannedSplit d T
        let tstar := forecastCap S ϰ ε δ γ₀ γ₁ zstar.Aplus zstar.Hplus
        0 < T → 0 < tstar →
        IsCapPreparation S C₀ ϰ T z d Bext →
        PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
        HasIterationWitness S C₀ ϰ a Krough T z d →
        IsSmoothYMFlowFrom S zstar.Aplus Bstar →
        (∀ᵐ x ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
          IsLinearLimit ϰ T χ ρ d.q d.p (W x) U Z ∧ IsRepresentedBy Hplus zstar.Hplus ∧
          IsTransfer S (kappaOf ϰ) tstar Bstar Hplus (U T) (Z T) (v x)) →
        let J ω := covariantCurl S (Bstar tstar) ((v ω).a tstar)
        let q ω := ∫ x, ‖J ω x‖ ^ 2
        let div ω := ∫ x, ‖covCodiff S.bracket (Bstar tstar) ((v ω).a tstar) x‖ ^ 2
        let h ω := K * (eLpNorm zstar.Hplus 4 volume).toReal ^ (γ₁ - 4) *
          |∫ x, ‖(v ω).hplus tstar x‖ ^ 2 *
            inner ℝ ((v ω).hplus tstar x) ((v ω).hminus tstar x)|
        let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ x, ‖curvature S (B r) x 0 1‖
        let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in (0 : ℝ)..(T : ℝ), curvSup d.B r) +
            ∫ r in (0 : ℝ)..(tstar : ℝ), curvSup Bstar r))
        Integrable q P ∧ Integrable div P ∧
          (∫ ω, q ω + div ω ∂P) ≤ Csq * (tstar : ℝ)⁻¹ ∧
          4 * growth * Real.sqrt T *
            Real.sqrt (∫ x, ‖covDivCurvature S (Bstar tstar) x‖ ^ 2) ≤
              Ccross * (tstar : ℝ)⁻¹ ∧
          Integrable h P ∧ (∫ ω, h ω ∂P) ≤ Chiggs * (tstar : ℝ)⁻¹

/-- Internal (#100; C7). Assemble the fixed-history estimates into the prescribed majorant. -/
theorem ordinaryForecastMajorant_of_controls_internal (S : YMHSetting n 𝔤 V)
    (hControls : ordinaryForecastMomentControls_internal.{uLaw, _, _} S) :
    ordinaryForecastMajorant_internal.{uLaw, _, _} S := by
  intro χ hχ
  specialize hControls χ hχ
  filter_upwards [hControls] with C₀ hControls
  filter_upwards [hControls] with γ₀ hControls
  filter_upwards [hControls] with γ₁ hControls
  filter_upwards [hControls] with a hControls
  filter_upwards [hControls, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)]
    with ϰ hControls hϰ
  obtain ⟨ε₀, hε₀, hControls⟩ := hControls
  refine ⟨min ε₀ (1 / 128), lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε ρ hρ Krough K δ₀ hKrough hK hδ₀
  have hε' : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  obtain ⟨Csq, hCsq, Ccross, hCcross, Chiggs, hChiggs, hControls⟩ :=
    hControls ε hε' ρ hρ Krough K δ₀ hKrough hK hδ₀
  refine ⟨2 * Csq + Ccross + Chiggs, by positivity, ?_⟩
  intro δ hδ Ω mΩ P pP 𝓕 W hW b d Bext Bstar v T z zstar tstar
    hT ht hPrep hSlab hWitness hBstar hv
  obtain ⟨hq, hd, hSq, hCross, hh, hHiggs⟩ :=
    hControls δ hδ P 𝓕 W hW b d Bext Bstar v hT ht hPrep hSlab hWitness hBstar hv
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  have hεsmall : ε ≤ 1 / 128 := hε.2.trans (min_le_right _ _)
  have hTs : (T : ℝ) ∈ Ioc 0 (1 / 128) :=
    ⟨NNReal.coe_pos.mpr hT, (forecast_cap_le_epsilon_internal S hε.1.le
      z.Aplus z.Hplus b.val.2).trans hεsmall⟩
  have hts : (tstar : ℝ) ∈ Ioc 0 (1 / 128) :=
    ⟨NNReal.coe_pos.mpr ht, (forecast_cap_le_epsilon_internal S hε.1.le zstar.Aplus
      zstar.Hplus (forecastIndex S ϰ γ₁ zstar.Aplus zstar.Hplus)).trans hεsmall⟩
  have hd' : IsPrepared S ϰ (Real.toNNReal (T : ℝ)) z d := by
    simpa only [Real.toNNReal_coe] using hPrep.1
  obtain ⟨hField, hTests⟩ := forecastConnection_window_moments_internal S hW
    hκ hκ₁ hTs hts hd' hBstar hχ hρ
    (fun x => (v x).a) (hv.mono fun _ ⟨U, Z, _, hLim, _, hTransfer⟩ =>
      ⟨U, Z, hLim, hTransfer.1⟩)
  have ht₀ : 0 < (tstar : ℝ) := NNReal.coe_pos.mpr ht
  have hSmooth := contDiff_torusLift_slice hBstar.1.1
    (show (tstar : ℝ) ∈ Ici 0 from tstar.coe_nonneg)
  have hFlow : IsYMFlowOn S (Icc 0 (tstar : ℝ)) Bstar :=
    hBstar.1.mono Icc_subset_Ici_self
  have hFtime := Proofs.contDiffOn_curvature_torusLift S ht₀ (m := 1)
    (hFlow.1.of_le (by simp)) 0 1
  let A := Bstar tstar
  let F (x : Torus2) := curvature S A x 0 1
  have hF' : ContDiff ℝ 1 (F ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun s x => curvature S (Bstar s) x 0 1) hFtime
      (show (tstar : ℝ) ∈ Icc 0 (tstar : ℝ) from ⟨ht₀.le, le_rfl⟩)
  have hF : Continuous F := continuous_of_continuous_comp_torusProj hF'.continuous
  have hb := forecastBracket_integrable_internal S P hF hField
  have hv₂ : ∀ᵐ ω ∂P, ContDiff ℝ 2 ((v ω).a tstar ∘ torusProj) := by
    filter_upwards [hv] with ω ⟨U, Z, Hplus, _, _, hTransfer⟩
    exact (contDiff_torusLift_slice hTransfer.1.1.1
      (show (tstar : ℝ) ∈ Ioc 0 (tstar : ℝ) from ⟨ht₀, le_rfl⟩)).of_le (by simp)
  have hA : ContDiff ℝ 1 (A ∘ torusProj) := hSmooth.of_le (by simp)
  have hDiv : Continuous (covDivCurvature S A) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous (fun x => covDivCurvature S A x 0)
      simpa only [covDivCurvature_apply_zero] using continuous_covD_bracket S hA hF' 1
    · change Continuous (fun x => covDivCurvature S A x 1)
      simp only [covDivCurvature_apply_one]
      exact (continuous_covD_bracket S hA hF' 0).neg
  obtain ⟨hCrossLp, hCrossBd⟩ :=
    hTests (covDivCurvature S A) (hDiv.memLp_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨hc, hCrossMean⟩ := forecastCurl_cross_of_test_moment_internal S hA hF'
    (hv₂.mono fun _ h₁ => h₁.of_le (by simp)) (by positivity) hCrossLp hCrossBd
  exact forecastRowsBound_of_moments_internal S P hK.le (hSmooth.of_le (by simp)) hv₂
    hq hd hc hb hh hSq (hCrossMean.trans (le_trans (by ring_nf; exact le_rfl) hCross)) hHiggs

end YangMillsGlobal

end
