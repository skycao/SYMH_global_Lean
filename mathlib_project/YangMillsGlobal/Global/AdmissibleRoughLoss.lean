/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
public import YangMillsGlobal.Global.AdmissibleInitialClassFlow

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm

/-! # Loss on the rough admissible restart horizon

The power error in the curvature transfer is absorbed into the logarithmic
envelope on the restart slab. The factorial curvature bound then gives the
loss factor required by TeX L13412–13423. -/

public section

open Filter Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A positive power of the restart parameter fits into the logarithmic
estimate, with a uniformly small new parameter. -/
private theorem exists_restart_log_envelope {b A η : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₁ → 0 < T → T ≤ ε →
      ∃ ξ : ℝ, ξ ≤ η ∧
        6 * Real.sqrt ε * |Real.log T| + (1 + A) * ε ^ b ≤
          6 * Real.sqrt ξ * |Real.log T| := by
  let d := (1 + A) / (6 * Real.log 2)
  let M := Real.sqrt η / 2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd : 0 < d := by dsimp [d]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hMd : 0 < M / d := div_pos hM hd
  refine ⟨min (1 / 2) (min (M ^ 2) ((M / d) ^ b⁻¹)),
    lt_min one_half_pos (lt_min (pow_pos hM 2) (Real.rpow_pos_of_pos hMd _)), ?_⟩
  intro ε T hε₀ hε hT hTε
  have hεhalf : ε ≤ 1 / 2 := hε.trans (min_le_left _ _)
  have hsqrt : Real.sqrt ε ≤ M := by
    exact (Real.sqrt_le_sqrt (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq
      (Real.sqrt_sq hM.le)
  have hpower : ε ^ b ≤ M / d := by
    refine (Real.rpow_le_rpow hε₀.le
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hb.le).trans_eq ?_
    rw [← Real.rpow_mul hMd.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hterm : d * ε ^ b ≤ M := by
    calc
      _ ≤ d * (M / d) := mul_le_mul_of_nonneg_left hpower hd.le
      _ = _ := by field_simp
  have hsum0 : 0 ≤ Real.sqrt ε + d * ε ^ b := by positivity
  have hsum : Real.sqrt ε + d * ε ^ b ≤ Real.sqrt η := by
    dsimp only [M] at hsqrt hterm
    linarith
  refine ⟨(Real.sqrt ε + d * ε ^ b) ^ 2, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hsum0 hsum 2).trans_eq (Real.sq_sqrt hη.le)
  have hlogT : Real.log 2 ≤ |Real.log T| := by
    calc
      Real.log 2 = -Real.log (1 / 2) := by rw [one_div, Real.log_inv, neg_neg]
      _ ≤ -Real.log T := neg_le_neg (Real.log_le_log hT (hTε.trans hεhalf))
      _ ≤ _ := neg_le_abs _
  rw [Real.sqrt_sq hsum0]
  have hdlog : (1 + A) * ε ^ b = (6 * d * ε ^ b) * Real.log 2 := by
    dsimp only [d]
    field_simp
  calc
    _ = 6 * Real.sqrt ε * |Real.log T| + (6 * d * ε ^ b) * Real.log 2 := by rw [hdlog]
    _ ≤ 6 * Real.sqrt ε * |Real.log T| + (6 * d * ε ^ b) * |Real.log T| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogT (by positivity))
    _ = _ := by ring

/-- Curvature comparison with a smooth restart flow bounds the loss of the
rough flow on the same slab. The two pointwise inputs are the curvature and
gradient conclusions of the prescribed-horizon construction. -/
theorem exists_lossFactor_le_rpow_neg_of_admissible_comparison
    (S : YMHSetting n 𝔤 V) {κ ϰ a C₀ α C : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hκw : κ < roughDataWeightOf ϰ)
    (hw : roughDataWeightOf ϰ < 1) (hb : 0 < (1 - κ) / 2 - 2 * a)
    (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hC : 0 < C) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε δ r γ₀ T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V}
      {B B₁ : ℝ → Torus2 → OneFormVal 𝔤},
      IsSmoothYMFlowFrom S A B → IsYMFlowOn S (Ioc 0 T) B₁ →
      0 < ε → ε ≤ ε₁ → 0 < T → T ≤ ε →
      T ≤ (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A)).toReal →
      let K := C * T ^ (-(2 * a))
      let c := ‖S.bracket.toContinuousBilinearMap‖
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        ‖curvature S (B₁ t) x 0 1‖ ≤
          ‖curvature S (B t) x 0 1‖ + (2 + c) * ((2 * K) * t ^ (-((1 + κ) / 2))) ∧
        ‖covariantGradient S.bracket (B₁ t) (fun y => curvature S (B₁ t) y 0 1) x‖ ≤
          ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
            2 * ((2 + 4 * c + c ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))) +
            2 * (c * ((2 * K) * t ^ (-(κ / 2)))) * ‖curvature S (B t) x 0 1‖) →
      lossFactor S C₀ ϰ T B₁ ≤ ENNReal.ofReal (T ^ (-α)) := by
  let w := roughDataWeightOf ϰ
  let b := (1 - κ) / 2 - 2 * a
  let c := ‖S.bracket.toContinuousBilinearMap‖
  let a₀ := (2 + c) * 2
  let a₁ := 2 * (2 + 4 * c + c ^ 2) * 2
  let a₂ := 2 * c * 2
  let E := (a₀ + 2 * a₁) * ((Real.sqrt (w - κ))⁻¹ + 2 / (w - κ))
  let M := 2 + 2 * (a₂ * C)
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀, c]; positivity
  have ha₂ : 0 ≤ a₂ := by dsimp [a₂, c]; positivity
  have hE : 0 ≤ E := by
    have hgap : 0 < w - κ := sub_pos.mpr hκw
    dsimp only [E, a₀, a₁, c]
    positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨Cw, hCw, hWeighted⟩ :=
    IsSmoothYMFlowFrom.exists_weightedCurvatureNorm_le_of_le_min_timeScale S (hκ.trans hκw)
  let Ctotal := M * Cw + E * C
  have hCtotal : 0 ≤ Ctotal := by dsimp [Ctotal]; positivity
  obtain ⟨η, hη, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_curvature_bounds_internal
    S (ϰ := ϰ) hC₀ hCtotal hα
  obtain ⟨εlog, hεlog, hEnvelope⟩ := exists_restart_log_envelope (b := b)
    (A := 6 * a₀ * C) hb (by positivity) hη
  refine ⟨min (1 / 2) εlog, lt_min one_half_pos hεlog, ?_⟩
  intro ε δ r γ₀ T A Φ B B₁ hB hB₁ hε₀ hε hT hTε hTmin K _c hpt
  have hεhalf : ε ≤ 1 / 2 := hε.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hεhalf.trans (by norm_num)
  obtain ⟨ξ, hξ, hlog⟩ := hEnvelope hε₀ (hε.trans (min_le_right _ _)) hT hTε
  let u := 6 * Real.sqrt ε * |Real.log T|
  let U := 6 * Real.sqrt ξ * |Real.log T|
  let Z := K * T ^ ((1 - κ) / 2)
  have hK : 0 ≤ K := by positivity
  have hZ : Z ≤ C * ε ^ b := by
    dsimp only [Z, K, b]
    rw [mul_assoc, ← Real.rpow_add hT, neg_add_eq_sub]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTε hb.le) hC.le
  have hZC : Z ≤ C := hZ.trans (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one hε₀.le hε1 hb.le))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hεb : 0 ≤ ε ^ b := Real.rpow_nonneg hε₀.le _
  have hlog' : u + (1 + 6 * a₀ * C) * ε ^ b ≤ U := hlog
  have hUu : u ≤ U := (le_add_of_nonneg_right (by positivity)).trans hlog'
  have hUε : ε ^ b ≤ U :=
    ((le_mul_of_one_le_left hεb (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_left hu)).trans hlog'
  have hWindow : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hSmooth₀ : curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ ENNReal.ofReal u :=
    hB.curvNorm_curvature_zero_le_of_le_min_timeScale S δ r γ₀ hε₀ hεhalf hT hTmin
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖curvature S (B₁ t) x 0 1‖ ≤
        ‖curvature S (B t) x 0 1‖ + a₀ * K * t ^ (-((1 + κ) / 2)) :=
    (hpt t ht x).1.trans_eq (by dsimp [a₀]; ring)
  have hZero := curvNorm_curvature_zero_le_add_of_pointwise_le S hκ hκ₁ hT ha₀ hK hWindow hF
  have hx : curvNorm S B₁ (fun t => curvature S (B₁ t)) 0 T 0 ≤ ENNReal.ofReal U := by
    have hErr : 6 * a₀ * Z ≤ (1 + 6 * a₀ * C) * ε ^ b := by
      calc
        _ ≤ (6 * a₀) * (C * ε ^ b) := mul_le_mul_of_nonneg_left hZ (by positivity)
        _ ≤ _ := by nlinarith only [hεb]
    refine hZero.trans ?_
    change curvNorm S B (fun t => curvature S (B t)) 0 T 0 +
      ENNReal.ofReal (6 * a₀ * K * T ^ ((1 - κ) / 2)) ≤ ENNReal.ofReal U
    rw [mul_assoc (6 * a₀) K]
    refine (add_le_add hSmooth₀ (ENNReal.ofReal_le_ofReal hErr)).trans ?_
    rw [← ENNReal.ofReal_add hu (by positivity)]
    exact ENNReal.ofReal_le_ofReal hlog'
  have hSmoothW :
      ENNReal.ofReal (T ^ ((1 - w) / 2)) *
        curvNorm S B (fun t x i j => t ^ (-(1 - w) / 2) • curvature S (B t) x i j) 0 T 1 ≤
        ENNReal.ofReal (Cw * (1 + U) * U) := by
    refine (hWeighted hB hε₀ hεhalf hT hTmin).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hUu) hCw.le) hUu hu
      (by positivity)
  have hRoughW := rpow_mul_curvNorm_weightedCurvature_one_le_of_rough_comparison
    S hκw hw hT hK hWindow hpt
  have hFactor : (2 : ℝ≥0∞) + 2 * ENNReal.ofReal (a₂ * Z) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ (2 : ℝ≥0∞) + 2 * ENNReal.ofReal (a₂ * C) :=
        add_le_add le_rfl (mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZC ha₂)))
      _ = _ := by
        dsimp only [M]
        rw [ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num
  have hWErr : E * Z ≤ (E * C) * U := by
    rw [mul_assoc E C U]
    exact mul_le_mul_of_nonneg_left
      (hZ.trans (mul_le_mul_of_nonneg_left hUε hC.le)) hE
  have hWt :
      ENNReal.ofReal (T ^ ((1 - w) / 2)) *
        curvNorm S B₁ (fun t x i j => t ^ (-(1 - w) / 2) • curvature S (B₁ t) x i j) 0 T 1 ≤
        ENNReal.ofReal (Ctotal * (1 + U) * U) := by
    have hRough :
        ENNReal.ofReal (T ^ ((1 - w) / 2)) *
          curvNorm S B₁ (fun t x i j => t ^ (-(1 - w) / 2) • curvature S (B₁ t) x i j) 0 T 1 ≤
        (2 + 2 * ENNReal.ofReal (a₂ * Z)) *
          (ENNReal.ofReal (T ^ ((1 - w) / 2)) *
            curvNorm S B (fun t x i j => t ^ (-(1 - w) / 2) • curvature S (B t) x i j)
              0 T 1) + ENNReal.ofReal (E * Z) := by
      let P := (Real.sqrt (w - κ))⁻¹ + 2 / (w - κ)
      have hD : a₂ * K * T ^ ((1 - κ) / 2) = a₂ * Z := mul_assoc _ _ _
      have hA : (a₀ + 2 * a₁) * K * T ^ ((1 - κ) / 2) * P = E * Z := by
        dsimp only [E, Z, P]
        ring
      change _ ≤ (2 + 2 * ENNReal.ofReal (a₂ * K * T ^ ((1 - κ) / 2))) * _ +
        ENNReal.ofReal ((a₀ + 2 * a₁) * K * T ^ ((1 - κ) / 2) * P) at hRoughW
      rw [hD, hA] at hRoughW
      exact hRoughW
    refine hRough.trans ((add_le_add (mul_le_mul' hFactor hSmoothW)
      (ENNReal.ofReal_le_ofReal hWErr)).trans ?_)
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hLinear : (E * C) * U ≤ (E * C) * ((1 + U) * U) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU (le_add_of_nonneg_right hU))
        (mul_nonneg hE hC.le)
    dsimp only [Ctotal]
    nlinarith only [hLinear]
  exact hLoss hξ hT (hTε.trans hε1) hB₁ hx hWt

/-- On the admissible horizon, the rough Yang–Mills flow in its constructed
gauge has the prescribed inverse-horizon loss. Its initial connection and
the aligned Higgs datum lie in the initial class on that horizon
(TeX L13400–13423 and L13444). -/
theorem YMHSetting.exists_rough_yangMills_loss_on_admissible_horizon
    (S : YMHSetting n 𝔤 V) {κ ϰ a C₀ α : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hκw : κ < roughDataWeightOf ϰ)
    (hw : roughDataWeightOf ϰ < 1) (ha : 0 < a) (he : 0 < (1 - κ) / 2 - 3 * a)
    (hC₀ : 0 ≤ C₀) (hα : 0 < α) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε δ r γ₀ L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)},
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      0 < ε → ε ≤ ε₁ → 1 ≤ L → 0 < T →
      T ≤ (min (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A))
        (ENNReal.ofReal L⁻¹)).toReal →
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u₀ ≤ ENNReal.ofReal (L ^ a) →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ A₀ : TestDual (OneFormVal 𝔤),
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        ⇑B₀ = B 0 ∧ IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) A₀ ∧
        IsInitialClassFlow S κ T A₀ B_g ∧
        lossFactor S C₀ ϰ T B_g ≤ ENNReal.ofReal (T ^ (-α)) ∧
        ∀ {H₀ : TestDual V}, H₀ ∈ negHolderSpace (-κ) →
          ∃ H : TestDual V, IsGaugeActionHiggs S κ (g 0) H₀ H ∧ InitialClass S κ T A₀ H := by
  obtain ⟨c₀, _, _, hc₀, _, _, _, hSolve⟩ := S.exists_rough_yangMills_on_admissible_horizon hκ hκ₁
  obtain ⟨C, εJet, hC, hεJet, hJet⟩ := exists_restartHorizon_smallness_with_power_bound
    S hκ hκ₁ ha he hc₀
  obtain ⟨εLoss, hεLoss, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_admissible_comparison
    S (a := a) hκ hκ₁ hκw hw (by linarith) hC₀ hα (zero_lt_one.trans_le hC)
  refine ⟨min εJet εLoss, lt_min hεJet hεLoss, ?_⟩
  intro ε δ r γ₀ L T A Φ B u₀ hB hu₀ hε₀ hε hL hT hTH hAdm
  obtain ⟨hT₁, hWindow, hK, hBound, hSmall⟩ :=
    hJet hB hu₀ hε₀ (hε.trans (min_le_left _ _)) hL hT hTH hAdm
  obtain ⟨_v, u, g, B₀, Z, _hv, _hu, hg, hEnd, hHol, hCont, hYM, hB₀, hZ, hGauge, hRep,
    _hRem, _hRemNorm, hCurv, _hDirs, _hEnergy⟩ :=
    hSolve hT hT₁ hWindow hu₀ le_rfl hK hBound hSmall
  let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
  have hTε : T ≤ ε := hTH.trans (AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε₀.le A Φ)
  have hTmin : T ≤ (min (timeScale1 S ε δ r γ₀ A Φ) (timeScale2 S ε A)).toReal :=
    hTH.trans (ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A Φ)
      (min_le_left _ _))
  have hBoundLoss : lossFactor S C₀ ϰ T B_g ≤ ENNReal.ofReal (T ^ (-α)) :=
    hLoss (B₁ := B_g) hB hYM hε₀ (hε.trans (min_le_right _ _)) hT hTε hTmin
      (fun t ht x => (hCurv t ht).1 x)
  have hFlow : IsYMFlowFrom S κ T (Z 0) B_g := ⟨hT, hYM, Z, hZ, rfl, hRep⟩
  have hInitial := isInitialClassFlow_of_rough_curvature_comparison S hκ hT₁
    (zero_le_one.trans hK) hWindow hFlow (fun t ht x => (hCurv t ht).1 x)
  refine ⟨u, g, B₀, Z 0, hEnd, hHol, hg, hCont, hB₀, hGauge, hInitial, hBoundLoss, ?_⟩
  intro H₀ hH₀
  exact hInitial.exists_initialClass_after_higgsGauge S hκ hκ₁ hT₁
    (hHol 0 ⟨le_rfl, hT.le⟩) hH₀

end YangMillsGlobal

end
