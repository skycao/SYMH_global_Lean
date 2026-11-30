/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJumpFive
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.RefinedUhWeighted
import YangMillsGlobal.YMFlow.Bracket

/-! # The two incoming rough curvature contributions at a forecast jump -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). The fixed regularity range already controls the loss exponent. -/
theorem roughJump_delta_le_one_sub_kappa_internal {ϰ : ℝ}
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) :
    0 < deltaLossOf ϰ ∧ deltaLossOf ϰ ≤ 1 - kappaOf ϰ := by
  have hκ₀ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ.le _
  have hα : deltaLossOf ϰ = kappaOf ϰ ^ (4 : ℕ) := by
    unfold deltaLossOf kappaOf
    rw [← pow_mul]
  refine ⟨pow_pos hϰ _, ?_⟩
  rw [hα]
  have h₁ : kappaOf ϰ ≤ 1 := hκ.le.trans (by norm_num)
  have hPow := pow_le_pow_of_le_one hκ₀ h₁ (show (1 : ℕ) ≤ 4 by norm_num)
  rw [pow_one] at hPow
  exact hPow.trans (by linarith)

/-- Internal (#100; C7). The weaker square lag dominates both undifferentiated time weights. -/
theorem roughJump_common_lag_internal {κ T b : ℝ} (hκ : 0 ≤ κ) (hT : 0 < T)
    (hb : 0 < b) (hb₁ : b ≤ 1) :
    b ^ (-1 / 4 - κ) ≤ b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) := by
  have h := (Real.rpow_le_rpow_of_exponent_ge hb hb₁
    (show (1 / 8 : ℝ) ≤ 1 / 8 + κ by linarith)).trans
    (Real.rpow_le_rpow hb.le (le_add_of_nonneg_left hT.le) (by norm_num : (0 : ℝ) ≤ 1 / 8))
  calc
    _ = b ^ (-3 / 8 - 2 * κ) * b ^ (1 / 8 + κ) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hb.le _)

/-- Internal (#100; C7). The smooth cap pays for the square of the curvature logarithm. -/
theorem roughJump_smooth_curvature_log_internal {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hT₁ : T ≤ 1) :
    |Real.log T| ^ 2 ≤ (4 / α) ^ 2 * T ^ (-(α / 2)) := by
  have hP : 0 < T ^ (-(α / 4)) := Real.rpow_pos_of_pos hT _
  have hlog := Real.log_le_sub_one_of_pos hP
  rw [Real.log_rpow hT] at hlog
  have hA : |Real.log T| ≤ (4 / α) * T ^ (-(α / 4)) := by
    rw [abs_of_nonpos (Real.log_nonpos hT.le hT₁)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith only [hlog]
  refine (pow_le_pow_left₀ (abs_nonneg _) hA 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hT.le]
  congr 2
  push_cast
  ring

/-- Internal (#100; C7). The source derivative estimate allows the entire outgoing
lag range once the incoming horizon is sufficiently small. -/
theorem roughJump_glued_scalar_sourceDerivative_long_lag_internal (S : YMHSetting n 𝔤 V) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {T r b : ℝ} {B : ℝ → Torus2 → Conn} {p : Kernel 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel S.bracket T B p →
      0 < r → r < T → T ≤ ε → 0 < b → b ≤ 1 →
      curvNorm S B (fun v => curvature S (B v)) 0 T 1 ≠ ⊤ →
      ∀ (i : Fin 2) (x : Torus2) {P : Torus2 → 𝔤 →L[ℝ] 𝔤},
      (∀ w, ‖P w‖ ≤ torusHeatKernel b (x - w)) →
      let J := fun y w => Proofs.mixedKernelRow S.bracket B p T [] [i] 0 r y T w
      let N := (curvNorm S B (fun v => curvature S (B v)) 0 T 1).toReal
      (∫ y, ‖∫ w, (P w).comp (J y w)‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
        C * (1 + N) * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ) := by
  have hLie (X Y v : 𝔤) :
      S.bracket (S.bracket X Y) v = S.bracket X (S.bracket Y v) - S.bracket Y (S.bracket X v) := by
    rw [S.bracket_leibniz X Y v]
    abel
  obtain ⟨c, hc, h⟩ := Proofs.exists_isCovHeatKernel_sourceWord_gaussian_noGronwall
    S S.bracket hLie S.inner_bracket_left
  obtain ⟨D, hD, hDeriv⟩ := h 1
  obtain ⟨A, hA, hGlue⟩ := roughJump_sourceGaussian_glue_internal (E := 𝔤) hc
  refine ⟨min 1 (2 * c), lt_min zero_lt_one (by positivity), A * D, mul_pos hA hD, ?_⟩
  intro T r b B p hB hp hr hrT hT hb hb₁ hN i x P hP J N
  let a := T - r
  let G := D * (1 + N) * min r a ^ (-1 / 2 : ℝ)
  have ha := sub_pos.mpr hrT
  have haε : a ≤ min 1 (2 * c) := (sub_le_self T hr.le).trans hT
  have ha₂ : a / (2 * c) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    simpa only [one_mul] using haε.trans (min_le_right _ _))
  have hN' : 1 + curvNorm S B (fun v => curvature S (B v)) 0 T 1 =
      ENNReal.ofReal (1 + N) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hN]
  have hJ (y w : Torus2) :
      ‖J y w‖ ≤ G * a⁻¹ * Real.exp (-(c * ‖w - y‖ ^ 2 / a)) := by
    have hEst := hDeriv hB hp hr hrT le_rfl (haε.trans (min_le_left _ _)) [i] rfl y w
    rw [pow_one, hN', ← ofReal_norm, ← ENNReal.ofReal_mul hD.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
      dist_eq_norm] at hEst
    have hPow : (-(↑(1 : ℕ) : ℝ) / 2) = -1 / 2 := by norm_num
    rw [hPow] at hEst
    simpa only [J, G, a, mul_assoc] using hEst
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  have hEstimate := hGlue ha hb (show 0 ≤ G by dsimp [G]; positivity) (zero_le_one (α := ℝ))
    (by linarith [ha₂, hb₁]) x hJ (fun w => by simpa only [one_mul] using hP w)
  convert hEstimate using 1
  rw [show T + b - r = a + b by dsimp [a]; ring]
  dsimp [G]
  ring

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). A nonnegative time majorant controls the square of
the norm of the response integral. -/
theorem roughJump_sq_intervalIntegral_le_internal {s T M : ℝ} (hsT : s ≤ T) (hM : 0 ≤ M)
    {f : ℝ → 𝔤} {g : ℝ → ℝ≥0∞}
    (hfg : ∀ r ∈ Ioo s T, ‖f r‖ₑ ≤ g r)
    (hg : (∫⁻ r in Ioo s T, g r) ^ 2 ≤ ENNReal.ofReal M) :
    ‖∫ r in s..T, f r‖ ^ 2 ≤ M := by
  rw [intervalIntegral.integral_of_le hsT, ← restrict_Ioo_eq_restrict_Ioc]
  apply (ENNReal.ofReal_le_ofReal_iff hM).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm f).trans ?_) 2).trans hg
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hfg)

/-- Internal (#100; C7). Spatial Hölder pairs a scalar kernel in L4/3 with
a response in L4 and a bounded curvature factor. -/
theorem roughJump_spatial_bracket_holder_internal (S : YMHSetting n 𝔤 V)
    {R : Torus2 → 𝔤 →L[ℝ] 𝔤} (hR : Continuous R)
    {v : Torus2 → 𝔤} (hv : Continuous v) {F : Torus2 → 𝔤} {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ y, ‖F y‖ ≤ M) :
    ‖∫ y, R y ((2 : ℝ) • S.bracket (F y) (v y))‖ ≤
      (2 * ‖S.bracket.toContinuousBilinearMap‖ * M) *
        (∫ y, ‖R y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
        (∫ y, ‖v y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hcont := (hR.norm.mul hv.norm).const_mul (2 * N * M)
  have hpf : ∀ y, ‖R y ((2 : ℝ) • S.bracket (F y) (v y))‖ ≤
      (2 * N * M) * (‖R y‖ * ‖v y‖) := by
    intro y
    have hB := S.bracket.toContinuousBilinearMap.le_opNorm₂ (F y) (v y)
    change ‖S.bracket (F y) (v y)‖ ≤ N * ‖F y‖ * ‖v y‖ at hB
    have hB' := hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF y) hN) (norm_nonneg (v y)))
    calc
      _ ≤ ‖R y‖ * ‖(2 : ℝ) • S.bracket (F y) (v y)‖ := (R y).le_opNorm _
      _ ≤ ‖R y‖ * (2 * (N * M * ‖v y‖)) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB' (by norm_num))
          (norm_nonneg _)
      _ = _ := by ring
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (4 / 3 : ℝ).HolderConjugate 4 from Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (ae_of_all volume fun y => norm_nonneg (R y)) (ae_of_all volume fun y => norm_nonneg (v y))
    (hR.norm.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hv.norm.memLp_of_hasCompactSupport (.of_compactSpace _))
  calc
    _ ≤ ∫ y, (2 * N * M) * (‖R y‖ * ‖v y‖) := norm_integral_le_of_norm_le
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hpf)
    _ ≤ _ := by
      rw [integral_const_mul]
      norm_num at hH ⊢
      exact (mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * N * M by positivity)).trans_eq
        (by dsimp [N]; ring)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). A flat heat majorant gives the scalar kernel's L4/3 gain. -/
theorem roughJump_flat_kernel_LfourThirds_internal :
    ∃ C > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ ≤ 2 → ∀ (x : Torus2)
      (R : Torus2 → 𝔤 →L[ℝ] 𝔤), (∀ y, ‖R y‖ ≤ torusHeatKernel τ (x - y)) →
      (∫ y, ‖R y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ C * τ ^ (-1 / 4 : ℝ) := by
  obtain ⟨D, hD, hDHeat⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  refine ⟨D ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hD _, ?_⟩
  intro τ hτ hτ₂ x R hR
  have hCont := ((continuous_torusHeatKernel hτ).comp
    (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))).rpow_const
      (p := (4 / 3 : ℝ)) (fun _ => Or.inr (by norm_num))
  have hh := integral_mono_of_nonneg
    (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg (R y)) (4 / 3 : ℝ))
    (hCont.integrable_of_hasCompactSupport (μ := (volume : Measure Torus2)) (.of_compactSpace _))
    (ae_of_all _ fun y => Real.rpow_le_rpow (norm_nonneg (R y)) (hR y) (by norm_num))
  have h := (hDHeat τ hτ hτ₂ x).2 (4 / 3) (by norm_num)
  norm_num at h
  rw [Real.div_rpow hD.le hτ.le] at h
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hτ.le, ← div_eq_mul_inv]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hh (by norm_num)).trans h

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The positive-source derivative term uses its L¹ time weight. -/
theorem roughJump_sourceDerivative_timeSq_internal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {s T b A : ℝ}, 0 ≤ s → s < T → 0 < b → b ≤ 1 → 0 ≤ A →
      ∀ f : ℝ → 𝔤,
      (∀ r ∈ Ioo s T, ‖f r‖ ≤ A * (r ^ (-1 / 4 - κ / 2) *
        (min r (T - r)) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ))) →
      ‖∫ r in s..T, f r‖ ^ 2 ≤
        C * A ^ 2 * (T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ)) := by
  obtain ⟨C, hC, hWeight⟩ := roughJump_sourceDerivative_weight_internal hκ hκ₁
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro s T b A hs hsT hb hb₁ hA f hf
  have hT := hs.trans_lt hsT
  let w (r : ℝ) := ENNReal.ofReal (r ^ (-1 / 4 - κ / 2) *
    (min r (T - r)) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (((measurable_id.pow_const _).mul ((measurable_id.min
      (measurable_const.sub measurable_id)).pow_const _)).mul
        ((measurable_const.sub measurable_id).pow_const _))
  refine roughJump_sq_intervalIntegral_le_internal hsT.le (by positivity)
    (g := fun r => ENNReal.ofReal A * w r) ?_ ?_
  · intro r hr
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (hf r hr)
  · rw [lintegral_const_mul _ hw]
    have h := (lintegral_mono_set (show Ioo s T ⊆ Ioo 0 T from
      fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩) (f := w)).trans (hWeight hT hb)
    refine (pow_le_pow_left' (mul_le_mul_right h _) 2).trans ?_
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast hT.le, ← Real.rpow_mul_natCast hb.le]
    have h₁ : (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 := by norm_num
    have h₂ : (-1 / 8 - κ / 2) * (2 : ℕ) = -1 / 4 - κ := by push_cast; ring
    rw [h₁, h₂]
    exact ENNReal.ofReal_le_ofReal (by
      have hlag := roughJump_common_lag_internal hκ.le hT hb hb₁
      calc
        _ = C ^ 2 * A ^ 2 * T ^ (1 / 4 : ℝ) * b ^ (-1 / 4 - κ) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hlag (by positivity : 0 ≤ C ^ 2 * A ^ 2 *
          T ^ (1 / 4 : ℝ))).trans_eq (by ring))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The bracket with smooth curvature uses Cauchy–Schwarz
against the cap's squared curvature integral. -/
theorem roughJump_smoothBracket_timeSq_internal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ {s T b A : ℝ}, 0 ≤ s → s < T → 0 < b → b ≤ 1 → 0 ≤ A →
      ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc 0 T) → (∀ r, 0 ≤ F r) →
      ∀ f : ℝ → 𝔤,
      (∀ r ∈ Ioo s T, ‖f r‖ ≤ A * (r ^ (-1 / 4 - κ / 2) *
        (T + b - r) ^ (-1 / 4 : ℝ)) * (r ^ (1 / 2 : ℝ) * F r)) →
      ‖∫ r in s..T, f r‖ ^ 2 ≤
        C * A ^ 2 * (T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ)) *
          (T * ∫ r in 0..T, F r ^ 2) := by
  obtain ⟨C, hC, hWeight⟩ := roughJump_bracket_weight_internal hκ hκ₁
  refine ⟨C, hC, ?_⟩
  intro s T b A hs hsT hb hb₁ hA F hF hF₀ f hf
  let μ := (volume : Measure ℝ).restrict (Ioo s T)
  let w (r : ℝ) := ENNReal.ofReal (r ^ (-1 / 4 - κ / 2) * (T + b - r) ^ (-1 / 4 : ℝ))
  let v (r : ℝ) := ENNReal.ofReal (r ^ (1 / 2 : ℝ) * F r)
  have hT := hs.trans_lt hsT
  have hInt : IntegrableOn (fun r => F r ^ 2) (Ioo 0 T) :=
    ((hF.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI : 0 ≤ ∫ r in 0..T, F r ^ 2 := intervalIntegral.integral_nonneg hT.le
    fun _ _ => sq_nonneg _
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
  have hv : AEMeasurable v μ := ENNReal.measurable_ofReal.comp_aemeasurable
    ((measurable_id.pow_const _).aemeasurable.mul
      ((hF.mono (show Ioo s T ⊆ Icc 0 T from fun _ hr =>
        ⟨hs.trans hr.1.le, hr.2.le⟩)).aemeasurable measurableSet_Ioo))
  have hW : (∫⁻ r, w r ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal
      (C * T ^ (1 / 4 : ℝ) * b ^ (-1 / 4 - κ)) := by
    refine le_trans ?_ (hWeight hT hb)
    calc
      _ = ∫⁻ r in Ioo s T,
          ENNReal.ofReal (r ^ (-1 / 2 - κ) * (T + b - r) ^ (-1 / 2 : ℝ)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        have hr₀ := hs.trans_lt hr.1
        have hL : 0 < T + b - r := by linarith [hr.2]
        dsimp only [w]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
          ← Real.rpow_mul_natCast hr₀.le, ← Real.rpow_mul_natCast hL.le]
        push_cast
        ring_nf
      _ ≤ _ := lintegral_mono_set (show Ioo s T ⊆ Ioo 0 T from
        fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩)
  have hV : (∫⁻ r, v r ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (T * ∫ r in 0..T, F r ^ 2) := by
    calc
      _ ≤ ∫⁻ r in Ioo s T, ENNReal.ofReal T * ENNReal.ofReal (F r ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        have hr₀ := hs.trans_lt hr.1
        dsimp only [v]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity [hF₀ r]), mul_pow,
          ← Real.rpow_mul_natCast hr₀.le, ← ENNReal.ofReal_mul hT.le]
        norm_num
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg _))
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal T * ENNReal.ofReal (F r ^ 2) :=
        lintegral_mono_set (show Ioo s T ⊆ Ioo 0 T from
          fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _),
          ← ENNReal.ofReal_mul hT.le, intervalIntegral.integral_of_le hT.le,
          restrict_Ioo_eq_restrict_Ioc]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hw.aemeasurable hv
  have hSq : (∫⁻ r, w r * v r ∂μ) ^ 2 ≤ (∫⁻ r, w r ^ (2 : ℝ) ∂μ) *
      ∫⁻ r, v r ^ (2 : ℝ) ∂μ := by
    refine (pow_le_pow_left' hCS 2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  refine roughJump_sq_intervalIntegral_le_internal hsT.le (by positivity)
    (g := fun r => ENNReal.ofReal A * (w r * v r)) ?_ ?_
  · intro r hr
    dsimp only [w, v]
    have hr₀ := hs.trans hr.1.le
    have hL : 0 ≤ T + b - r := by linarith [hr.2]
    have hw₀ : 0 ≤ r ^ (-1 / 4 - κ / 2) * (T + b - r) ^ (-1 / 4 : ℝ) := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hw₀, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal ((hf r hr).trans_eq (by ring))
  · change (∫⁻ r, ENNReal.ofReal A * (w * v) r ∂μ) ^ 2 ≤ _
    rw [lintegral_const_mul'' _ (hw.aemeasurable.mul hv), mul_pow]
    refine (mul_le_mul' le_rfl (hSq.trans (mul_le_mul' hW hV))).trans ?_
    rw [← ENNReal.ofReal_pow hA,
      ← ENNReal.ofReal_mul (show 0 ≤ C * T ^ (1 / 4 : ℝ) * b ^ (-1 / 4 - κ) by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg A)]
    apply ENNReal.ofReal_le_ofReal
    have hlag := roughJump_common_lag_internal hκ.le hT hb hb₁
    rw [← mul_assoc]
    calc
      _ ≤ (A ^ 2 * (C * T ^ (1 / 4 : ℝ) *
          (b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ)))) *
          (T * ∫ r in 0..T, F r ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlag (by positivity)) (sq_nonneg A))
          (mul_nonneg hT.le hI)
      _ = _ := by ring

/-- Internal (#100; C7). The preparatory loss controls the response amplitude
and one factor of the first curvature norm together. -/
theorem roughJump_source_response_loss_internal (S : YMHSetting n 𝔤 V)
    {T C₀ ϰ : ℝ} (hT : 0 < T) (B : ℝ → Torus2 → Conn)
    (hC₀ : 5 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    let F := fun v => curvature S (B v)
    let M := curvNorm S B F 0 T 1
    let X := ∫ r in (0 : ℝ)..T, ⨆ z : Torus2, ‖F r z 0 1‖
    M ≠ ⊤ ∧ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * X) * (1 + M.toReal) ≤
      T ^ (-deltaLossOf ϰ) := by
  intro F M X
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hC : 0 ≤ C₀ := (show 0 ≤ 5 * N by positivity).trans hC₀
  have hM : 1 + M ≤ 1 + curvNorm S B F 0 T 2 :=
    add_le_add_right (curvNorm_mono_k S B F 0 T (show (1 : ℕ) ≤ 2 by decide)) _
  have hG : 1 ≤ gronwallFactor C₀ F 0 T := one_le_gronwallFactor hC F 0 T
  have hPow : 1 + M ≤ (1 + curvNorm S B F 0 T 2) ^ 10 :=
    hM.trans (by
      simpa only [pow_one] using pow_le_pow_right₀
        (le_self_add : (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 T 2) (by decide : 1 ≤ (10 : ℕ)))
  have hLarge : (1 + curvNorm S B F 0 T 2) ^ 10 ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) :=
    (le_mul_of_one_le_left' hG).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss)
  have hFin : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_of_nonneg_left (zero_le_one (α := ℝ≥0∞))).trans (hPow.trans hLarge))
  refine ⟨hFin, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).1 ?_⟩
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hFin]
  have hExp := (ofReal_exp_curvature01_le_gronwallFactor S B
    (show 0 ≤ 2 * N by positivity) hT.le).trans
    (gronwallFactor_mono_const (show 2 * N ≤ C₀ by linarith) F 0 T)
  exact (mul_le_mul' hExp hPow).trans
    ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss)

/-- Internal (#100; C7). The L4 amplitude of an incoming response retains
the unsquared exponential for use with the source derivative. -/
theorem roughJump_incoming_Lfour_amplitude_internal :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T : ℝ} {B : ℝ → Torus2 → Conn}
      {q : Kernel Conn} {h : ℝ × Torus2 → Conn},
      0 ≤ s → s < T → T ≤ 2 →
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume 0 T →
      ContinuousOn h (Icc 0 T ×ˢ univ) → (∀ z : ℝ × Torus2, z.1 < s → h z = 0) →
      ∀ r ∈ Ioo s T,
      let X := ∫ v in (0 : ℝ)..T, ⨆ z : Torus2, ‖curvature S (B v) z 0 1‖
      let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * X)
      let E := ∫ v in s..T, ∫ z, ‖h (v, z)‖ ^ 2
      let u y := ∫ v in s..r, ∫ z, q v z r y (h (v, z))
      (∫ y, ‖u y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ C * G * r ^ (1 / 4 : ℝ) * E ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hBound⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro S s T B q h hs hsT hT₂ hB hq hInt hh hzero r hr X G E u
  have hT := hs.trans_lt hsT
  have hr₀ := hs.trans_lt hr.1
  have hK := hBound S (T := T) (σ := T) (s := r) (h := fun v z => h (v, z))
    hB hq hT₂ hInt hT hr₀ hr.2.le hh
  rw [min_eq_left hr.2.le] at hK
  have hu (y : Torus2) : (∫ v in (0 : ℝ)..r, ∫ z, q v z r y (h (v, z))) = u y :=
    roughJump_integral_trim_internal hs hr.1.le (fun v hv => by simp [hzero (v, _) hv.2])
  have hE : (∫ v in (0 : ℝ)..T, ∫ z, ‖h (v, z)‖ ^ 2) = E :=
    roughJump_integral_trim_internal hs hsT.le (fun v hv => by simp [hzero (v, _) hv.2])
  simp_rw [hu, hE] at hK
  have hG₀ := Real.exp_pos (2 * ‖S.bracket.toContinuousBilinearMap‖ * X)
  have hE₀ : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ => integral_nonneg
    fun _ => sq_nonneg _
  have hExp : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ∫ v in (0 : ℝ)..r, ⨆ z : Torus2, ‖curvature S (B v) z 0 1‖) ≤ G := by
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hr₀.le hr.2.le
      (ae_of_all _ fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _)) hInt) (by positivity)
  have h' : (∫ y, ‖u y‖ ^ (4 : ℝ)) ≤
      (C * G * r ^ (1 / 4 : ℝ)) ^ (4 : ℝ) * E ^ (4 / 2 : ℝ) := by
    refine hK.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      ?_ (by norm_num)) (Real.rpow_nonneg hE₀ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC.le)
      (Real.rpow_nonneg hr₀.le _)
  apply (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h'
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq
  rw [Real.mul_rpow (by positivity [hG₀]) (Real.rpow_nonneg hE₀ _),
    ← Real.rpow_mul (show 0 ≤ C * G * r ^ (1 / 4 : ℝ) by positivity [hG₀, hr₀]),
    ← Real.rpow_mul hE₀]
  norm_num

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). Taking either component preserves the L4 amplitude. -/
theorem roughJump_Lfour_component_le_internal {u : Torus2 → Conn} (hu : Continuous u)
    (i : Fin 2) :
    (∫ y, ‖u y i‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (∫ y, ‖u y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by norm_num)
  have hc := hu.norm.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 4))
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun y => Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le _ _) (by norm_num))

/-- Internal (#100; C7). Spatial Cauchy–Schwarz for the derivative on
the response uses the scalar heat weight of mass one. -/
theorem roughJump_spatial_bracket_gradient_internal (S : YMHSetting n 𝔤 V)
    {τ : ℝ} (hτ : 0 < τ) (x : Torus2)
    {R : Torus2 → 𝔤 →L[ℝ] 𝔤} (hR : ∀ y, ‖R y‖ ≤ torusHeatKernel τ (x - y))
    {v : Torus2 → 𝔤} (hv : Continuous v) {F : Torus2 → 𝔤} {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ y, ‖F y‖ ≤ M) :
    ‖∫ y, R y ((2 : ℝ) • S.bracket (F y) (v y))‖ₑ ≤
      ENNReal.ofReal (2 * ‖S.bracket.toContinuousBilinearMap‖ * M) *
        (∫⁻ y, ENNReal.ofReal (torusHeatKernel τ (x - y)) * ‖v y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  let D := 2 * ‖S.bracket.toContinuousBilinearMap‖ * M
  let k (y : Torus2) := torusHeatKernel τ (x - y)
  let A (y : Torus2) := (ENNReal.ofReal (k y)) ^ (1 / 2 : ℝ)
  let B (y : Torus2) := A y * ‖v y‖ₑ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk₀ (y : Torus2) : 0 ≤ k y := (torusHeatKernel_pos hτ _).le
  have hk : Continuous k :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  have hAk : Measurable A := (ENNReal.measurable_ofReal.comp hk.measurable).pow_const _
  have hBk : Measurable B := hAk.mul hv.enorm.measurable
  have hK : ∫⁻ y, ENNReal.ofReal (k y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hk.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hk₀)]
    dsimp only [k]
    simp only [← neg_sub _ x, torusHeatKernel_neg hτ,
      integral_sub_right_eq_self, integral_torusHeatKernel hτ, ENNReal.ofReal_one]
  have hA (y : Torus2) : A y ^ (2 : ℝ) = ENNReal.ofReal (k y) := by
    dsimp only [A]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hB (y : Torus2) : B y ^ (2 : ℝ) = ENNReal.ofReal (k y) * ‖v y‖ₑ ^ 2 := by
    dsimp only [B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hA, ENNReal.rpow_two]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume : Measure Torus2) Real.HolderConjugate.two_two hAk.aemeasurable hBk.aemeasurable
  simp only [Pi.mul_apply, hA, hB, hK, ENNReal.one_rpow, one_mul] at hcs
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans
    (b := ∫⁻ y : Torus2, ENNReal.ofReal D * (A y * B y)) ?_ ?_)
  · apply lintegral_mono
    intro y
    calc
      _ ≤ ENNReal.ofReal (D * (k y * ‖v y‖)) := by
        change ‖R y ((2 : ℝ) • S.bracket (F y) (v y))‖ₑ ≤ _
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hbp := S.bracket.toContinuousBilinearMap.le_opNorm₂ (F y) (v y)
        have hbr := norm_nonneg S.bracket.toContinuousBilinearMap
        have hb' := hbp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hF y) hbr) (norm_nonneg (v y)))
        refine ((R y).le_opNorm _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (mul_le_mul (hR y) (mul_le_mul_of_nonneg_left hb' (by norm_num))
          (mul_nonneg (by norm_num) (norm_nonneg _)) (hk₀ y)).trans_eq (by dsimp [D]; ring)
      _ = ENNReal.ofReal D * (A y * B y) := by
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (hk₀ y), ofReal_norm]
        dsimp only [B]
        rw [← mul_assoc (A y), ← pow_two (A y), ← ENNReal.rpow_two, hA]
  · change (∫⁻ y, ENNReal.ofReal D * (A * B) y) ≤ _
    rw [lintegral_const_mul _ (hAk.mul hBk)]
    exact mul_le_mul_right hcs _

/-- Internal (#100; C7). Common time coefficient for the two incoming rough corrections. -/
@[expose] noncomputable def roughJump_lagWeight_internal (κ T b : ℝ) : ℝ :=
  T ^ (1 / 4 : ℝ) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ)

/-- Internal (#100; C7). The bracket between the rough value jet and the smooth
curvature is controlled by the curvature budget at the Higgs-dependent cap. -/
theorem roughJump_smoothBracket_square_internal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b A H : ℝ},
      0 ≤ s → s < T → 0 < b → b ≤ 1 → T + b ≤ s + 2 → 0 ≤ A → 0 ≤ H →
      ∀ (x : Torus2) {R : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} {v F : ℝ → Torus2 → 𝔤} {G : ℝ → ℝ},
      ContinuousOn G (Icc 0 T) → (∀ r, 0 ≤ G r) →
      (∀ r ∈ Ioo s T, Continuous (R r) ∧ Continuous (v r)) →
      (∀ r ∈ Ioo s T, ∀ y, ‖R r y‖ ≤ torusHeatKernel (T + b - r) (x - y)) →
      (∀ r ∈ Ioo s T, ∀ y, ‖F r y‖ ≤ A * r ^ (-(κ / 2)) * G r) →
      (∀ r ∈ Ioo s T, (∫ y, ‖v r y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ H * r ^ (1 / 4 : ℝ)) →
      ‖∫ r in s..T, ∫ y, R r y ((2 : ℝ) • S.bracket (F r y) (v r y))‖ ^ 2 ≤
        C * (‖S.bracket.toContinuousBilinearMap‖ * A * H) ^ 2 *
          roughJump_lagWeight_internal κ T b * (T * ∫ r in 0..T, G r ^ 2) := by
  obtain ⟨C, hC, hTime⟩ := roughJump_smoothBracket_timeSq_internal (𝔤 := 𝔤) hκ hκ₁
  obtain ⟨D, hD, hHeat⟩ := roughJump_flat_kernel_LfourThirds_internal (𝔤 := 𝔤)
  refine ⟨C * (2 * D) ^ 2, by positivity, ?_⟩
  intro S s T b A H hs hsT hb hb₁ ht hA hH x R v F G hG hG₀ hc hR hF hv
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have h := hTime hs hsT hb hb₁ (A := 2 * D * (N * A * H)) (by positivity) hG hG₀
    (fun r => ∫ y, R r y ((2 : ℝ) • S.bracket (F r y) (v r y))) ?_
  · exact h.trans_eq (by dsimp only [roughJump_lagWeight_internal, N]; ring)
  intro r hr
  have hr₀ := hs.trans_lt hr.1
  have hτ : 0 < T + b - r := by linarith [hr.2]
  have hτ₂ : T + b - r ≤ 2 := by linarith [hr.1]
  have hM : 0 ≤ A * r ^ (-(κ / 2)) * G r := by positivity [hG₀ r]
  have hSp := roughJump_spatial_bracket_holder_internal S (hc r hr).1 (hc r hr).2 hM (hF r hr)
  have hK := hHeat hτ hτ₂ x (R r) (hR r hr)
  calc
    _ ≤ (2 * N * (A * r ^ (-(κ / 2)) * G r)) *
          (D * (T + b - r) ^ (-1 / 4 : ℝ)) * (H * r ^ (1 / 4 : ℝ)) := by
      have hnon : 0 ≤ (∫ y, ‖R r y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by positivity
      exact hSp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity))
        (hv r hr) (by positivity) (by positivity))
    _ = _ := by
      have heq : r ^ (-(κ / 2)) * r ^ (1 / 4 : ℝ) =
          r ^ (-1 / 4 - κ / 2) * r ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
        congr 1
        ring
      rw [show (2 * N * (A * r ^ (-(κ / 2)) * G r)) *
            (D * (T + b - r) ^ (-1 / 4 : ℝ)) * (H * r ^ (1 / 4 : ℝ)) =
          (2 * D * (N * A * H)) * (r ^ (-(κ / 2)) * r ^ (1 / 4 : ℝ)) *
            ((T + b - r) ^ (-1 / 4 : ℝ) * G r) by ring, heq]
      ring

/-- Internal (#100; C7). The part of the differentiated rough curvature
correction with the derivative on the glued source kernel. -/
theorem roughJump_roughJets_source_square_internal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (S : YMHSetting n 𝔤 V) {s T b A H D : ℝ},
      0 ≤ s → s < T → 0 < b → b ≤ 1 → 0 ≤ A → 0 ≤ H → 0 ≤ D →
      ∀ {J : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} {Q v : ℝ → Torus2 → 𝔤},
      (∀ r ∈ Ioo s T, Continuous (J r) ∧ Continuous (v r)) →
      (∀ r ∈ Ioo s T, (∫ y, ‖J r y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
        D * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ)) →
      (∀ r ∈ Ioo s T, ∀ y, ‖Q r y‖ ≤ A * r ^ (-(1 + κ) / 2)) →
      (∀ r ∈ Ioo s T, (∫ y, ‖v r y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ H * r ^ (1 / 4 : ℝ)) →
      ‖∫ r in s..T, ∫ y, J r y ((2 : ℝ) • S.bracket (Q r y) (v r y))‖ ^ 2 ≤
        C * (‖S.bracket.toContinuousBilinearMap‖ * A * (H * D)) ^ 2 *
          roughJump_lagWeight_internal κ T b := by
  obtain ⟨C, hC, hTime⟩ := roughJump_sourceDerivative_timeSq_internal (𝔤 := 𝔤) hκ hκ₁
  refine ⟨4 * C, by positivity, ?_⟩
  intro S s T b A H D hs hsT hb hb₁ hA hH hD J Q v hc hJ hQ hv
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have h := hTime hs hsT hb hb₁ (A := 2 * N * A * (H * D)) (by positivity)
    (fun r => ∫ y, J r y ((2 : ℝ) • S.bracket (Q r y) (v r y))) ?_
  · exact h.trans_eq (by dsimp only [roughJump_lagWeight_internal, N]; ring)
  intro r hr
  have hr₀ := hs.trans_lt hr.1
  have hM : 0 ≤ A * r ^ (-(1 + κ) / 2) := by positivity
  have hSp := roughJump_spatial_bracket_holder_internal S (hc r hr).1 (hc r hr).2 hM (hQ r hr)
  have hK := hJ r hr
  have hτ : 0 ≤ T + b - r := by linarith [hr.2]
  have hmin : 0 ≤ min r (T - r) := le_min hr₀.le (sub_nonneg.mpr hr.2.le)
  calc
    _ ≤ (2 * N * (A * r ^ (-(1 + κ) / 2))) *
          (D * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ)) *
            (H * r ^ (1 / 4 : ℝ)) := by
      exact hSp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity))
        (hv r hr) (by positivity) (by positivity))
    _ = _ := by
      have heq : r ^ (-(1 + κ) / 2) * r ^ (1 / 4 : ℝ) = r ^ (-1 / 4 - κ / 2) := by
        rw [← Real.rpow_add hr₀]
        congr 1
        ring
      rw [show (2 * N * (A * r ^ (-(1 + κ) / 2))) *
            (D * min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ)) *
              (H * r ^ (1 / 4 : ℝ)) =
          (2 * N * A * (H * D)) * ((r ^ (-(1 + κ) / 2) * r ^ (1 / 4 : ℝ)) *
            min r (T - r) ^ (-1 / 2 : ℝ) * (T + b - r) ^ (-1 / 4 : ℝ)) by ring, heq]

end YangMillsGlobal

end
