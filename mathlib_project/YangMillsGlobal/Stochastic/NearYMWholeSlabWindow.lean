/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMWholeSlabCurvatureJets
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm

import YangMillsGlobal.Heat.CovariantRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.StationaryMehlerSourceWindow
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.ContinuationBounds
import YangMillsGlobal.Stochastic.ShiftedLinearField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Short windows on a smooth near Yang–Mills slab -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn

open Proofs

private theorem window_curvature_bound (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ}
    (hC₀ : 0 < C₀) (hT : T ∈ Ioo 0 1) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) :
    ∀ r ∈ Icc (T / 8) T, ∀ x : Torus2,
      ‖curvature S (B r) x 0 1‖ ≤ (8 * deltaLossOf ϰ / C₀) * |Real.log T| / T := by
  let F := fun r => curvature S (B r)
  let X := twoFormL1LinfNorm F 0 T
  have hGr : gronwallFactor C₀ F 0 T ≤ lossFactor S C₀ ϰ T B := by
    unfold lossFactor
    apply le_mul_of_one_le_right'
    apply one_le_pow₀
    exact le_add_right (le_add_right le_rfl)
  have hFin : X ≠ ⊤ := by
    intro h
    have hb := hGr.trans hLoss
    rw [gronwallFactor, show twoFormL1LinfNorm F 0 T = X from rfl, h,
      ennrealExpMul_top] at hb
    exact ENNReal.ofReal_ne_top (top_unique hb)
  have hExp : Real.exp (C₀ * X.toReal) ≤ T ^ (-deltaLossOf ϰ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGr.trans hLoss)
    rwa [toReal_gronwallFactor C₀ hFin, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.1.le _)] at h
  have hX : X.toReal ≤ deltaLossOf ϰ * |Real.log T| / C₀ := by
    rw [Real.rpow_def_of_pos hT.1, Real.exp_le_exp] at hExp
    rw [le_div_iff₀ hC₀, abs_of_neg (Real.log_neg hT.1 hT.2)]
    convert hExp using 1 <;> ring
  intro r hr x
  have hTr := hT.1
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity : 0 < T / 8) hr.1
  have hBr : IsYMFlowOn S (Ioc 0 r) B :=
    hB.mono fun _ hs => ⟨hs.1.le, hs.2.trans hr.2⟩
  have hPt : ENNReal.ofReal ‖F r x 0 1‖ ≤ ENNReal.ofReal r⁻¹ * X := by
    rw [← twoFormNorm_curvature_eq_norm]
    exact (le_iSup (fun y => ENNReal.ofReal (twoFormNorm (F r y))) x).trans
      ((iSup_twoFormNorm_curvature_le_inv_mul_twoFormL1LinfNorm S hr₀ hBr).trans
        (mul_le_mul_right (twoFormL1LinfNorm_mono (G := F) le_rfl hr.2) _))
  calc
    _ ≤ r⁻¹ * X.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) hPt
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hr₀.le)] at h
    _ ≤ (T / 8)⁻¹ * (deltaLossOf ϰ * |Real.log T| / C₀) :=
      mul_le_mul (inv_anti₀ (by positivity) hr.1) hX ENNReal.toReal_nonneg
        (inv_nonneg.mpr (by positivity))
    _ = _ := by ring

private theorem window_dissipation_pole (S : YMHSetting n 𝔤 V) {T C₁ : ℝ}
    (hT : 0 < T) (hC₁ : 0 < C₁) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hD : nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T) :
    ∃ a ∈ Icc (T / 8) (T / 4),
      Real.sqrt (∫ x : Torus2, ‖covDivCurvature S (B a) x‖ ^ 2) ≤ 3 * C₁ / T := by
  let E (r : ℝ) := ∫ x : Torus2, ‖covDivCurvature S (B r) x‖ ^ 2
  have hE₀ (r : ℝ) : 0 ≤ E r := integral_nonneg fun _ => sq_nonneg _
  have hEc : ContinuousOn E (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc (0 : ℝ) T => E r)
    simpa only [E, setIntegral_univ] using
      continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ)
        (hB.continuous_energy_densities S hT).2 isCompact_univ
  have hSub : Icc (T / 8) (T / 4) ⊆ Icc 0 T :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hle : T / 8 ≤ T / 4 := by linarith
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) (hEc.mono hSub)
  refine ⟨a, ha, ?_⟩
  have hInt := hEc.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hInt' := (hEc.mono hSub).intervalIntegrable_of_Icc (μ := volume) hle
  have hMass : (∫ r in Ioc 0 T, E r) ≤ (C₁ / Real.sqrt T) ^ 2 := by
    have hn := integral_nonneg_of_ae (μ := volume.restrict (Ioc 0 T)) (ae_of_all _ hE₀)
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
    change Real.sqrt (∫ r in Ioc 0 T, E r) ^ 2 ≤ _ at h
    rwa [Real.sq_sqrt hn] at h
  have hAvg : E a * (T / 8) ≤ (C₁ / Real.sqrt T) ^ 2 := calc
    _ = ∫ r in (T / 8)..(T / 4), E a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ r in (T / 8)..(T / 4), E r :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const hInt' fun r hr => hmin hr
    _ ≤ ∫ r in Ioc 0 T, E r := by
      rw [intervalIntegral.integral_of_le hle]
      exact setIntegral_mono_set hInt.1 (ae_of_all _ hE₀)
        (ae_of_all _ fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    _ ≤ _ := hMass
  change Real.sqrt (E a) ≤ 3 * C₁ / T
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (hE₀ a)]
  calc
    _ ≤ (C₁ / Real.sqrt T) ^ 2 / (T / 8) :=
      (le_div_iff₀ (by positivity)).mpr hAvg
    _ = 8 * (C₁ / T) ^ 2 := by rw [div_pow, Real.sq_sqrt hT.le]; ring
    _ ≤ _ := by rw [mul_div_assoc, mul_pow]; nlinarith [sq_nonneg (C₁ / T)]

private theorem window_norm_pair_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : OneFormVal E) {P : ℝ} (hP : 0 ≤ P) (hv : ∀ i, ‖v i‖ ≤ P) :
    ‖v‖ ≤ 2 * P := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hv 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hv 1) 2, sq_nonneg P]

private theorem window_uniform_norm_le {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {f : ℝ → Torus2 → E} {P : ℝ}
    (h : ∀ r ∈ I, ∀ x, ‖f r x‖ ≤ P) : slabUniformNorm I f ≤ ENNReal.ofReal P := by
  refine iSup_le fun p => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h p.1 p.1.property p.2)

private theorem window_flow_norm_of_words (S : YMHSetting n 𝔤 V)
    {T a : ℝ} {U : ℝ≥0} {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ha : 0 < a) (hU : 0 < (U : ℝ)) (haU : a + U ≤ T)
    {M P₁ P₂ P₃ : ℝ} (hM : 0 ≤ M) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hP₃ : 0 ≤ P₃)
    (hF : ∀ r ∈ Ioo a (a + (U : ℝ)), ∀ x,
      ‖curvature S (B r) x 0 1‖ ≤ M)
    (h₁ : ∀ r ∈ Ioo a (a + (U : ℝ)), ∀ i x,
      ‖covariantDerivativeWord S.bracket (B r) (fun y => curvature S (B r) y 0 1) [i] x‖ ≤ P₁)
    (h₂ : ∀ r ∈ Ioo a (a + (U : ℝ)), ∀ i j x,
      ‖covariantDerivativeWord S.bracket (B r) (fun y => curvature S (B r) y 0 1) [i, j] x‖ ≤ P₂)
    (h₃ : ∀ r ∈ Ioo a (a + (U : ℝ)), ∀ i j k x,
      ‖covariantDerivativeWord S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) [i, j, k] x‖ ≤ P₃) :
    nearYangMillsFlowNorm S U (fun r => B (a + r)) ≤
      ENNReal.ofReal ((U : ℝ) ^ (3 / 2 : ℝ) *
        (4 * P₃ + 4 * ‖S.bracket.toContinuousBilinearMap‖ * M * P₁) +
        U * (6 * P₂) + Real.sqrt U * (4 * P₁)) := by
  let I := Ioo a (a + (U : ℝ))
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let G (r : ℝ) := covariantGradient S.bracket (B r) (F r)
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  -- In two dimensions the velocity is the covariant gradient with its components rotated.
  let J : Conn →L[ℝ] Conn := (rotBlockLin (LinearMap.id : 𝔤 →ₗ[ℝ] 𝔤)).toContinuousLinearMap
  have hJ (v : Conn) : ‖-J v‖ = ‖v‖ := by
    rw [norm_neg]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖rotBlock (LinearMap.id : 𝔤 →ₗ[ℝ] 𝔤) v‖ ^ 2 = _
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rotBlock_apply_zero,
      rotBlock_apply_one, LinearMap.id_apply, norm_neg]
    exact add_comm _ _
  have hTime (r : ℝ) (hr : r ∈ I) : r ∈ interior (Icc 0 T) := by
    rw [interior_Icc]
    exact ⟨ha.trans hr.1, hr.2.trans_le haU⟩
  have hVel (r : ℝ) (hr : r ∈ I) (x : Torus2) : dB r x = -J (G r x) := by
    change deriv (fun s => B s x) r = _
    rw [(hB.2 r (hTime r hr) x).deriv]
    congr 1
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact covDivCurvature_apply_zero S (B r) x
    · exact covDivCurvature_apply_one S (B r) x
  have hGrad (r : ℝ) (hr : r ∈ I) (x : Torus2) : ‖G r x‖ ≤ 2 * P₁ :=
    window_norm_pair_le _ hP₁ fun i => h₁ r hr i x
  have hVelBound (r : ℝ) (hr : r ∈ I) (x : Torus2) : ‖dB r x‖ ≤ 2 * P₁ := by
    rw [hVel r hr x, hJ]
    exact hGrad r hr x
  have hFTime (r : ℝ) (hr : r ∈ I) (x : Torus2) : ‖deriv (fun s => F s x) r‖ ≤ 2 * P₂ := by
    rw [(hB.hasDerivAt_curvature (hTime r hr) x).deriv, covLap, Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₂ r hr 0 0 x) (h₂ r hr 1 1 x))
  have hVelGrad (r : ℝ) (hr : r ∈ I) (x : Torus2) :
      ‖covariantGradientOneForm S.bracket (B r) (dB r) x‖ ≤ 4 * P₂ := by
    have hz : (fun y => dB r y 0) = fun y => -covD S.bracket (B r) 1 (F r) y := by
      funext y
      rw [hVel r hr]
      rfl
    have ho : (fun y => dB r y 1) = covD S.bracket (B r) 0 (F r) := by
      funext y
      rw [hVel r hr]
      change -(-covD S.bracket (B r) 0 (F r) y) = _
      exact neg_neg _
    rw [show 4 * P₂ = 2 * (2 * P₂) by ring]
    refine window_norm_pair_le _ (by positivity) fun i =>
      window_norm_pair_le _ hP₂ fun j => ?_
    fin_cases i
    · change ‖covD S.bracket (B r) j (fun y => dB r y 0) x‖ ≤ P₂
      rw [hz, show covD S.bracket (B r) j (fun y => -covD S.bracket (B r) 1 (F r) y) x =
          -covD S.bracket (B r) j (covD S.bracket (B r) 1 (F r)) x by
        simp only [covD, torusPartial, deriv.fun_neg, map_neg]
        exact (neg_add _ _).symm, norm_neg]
      exact h₂ r hr j 1 x
    · change ‖covD S.bracket (B r) j (fun y => dB r y 1) x‖ ≤ P₂
      rw [ho]
      exact h₂ r hr j 0 x
  have hBpos := hB.mono Ioc_subset_Icc_self
  have haa : a < a + (U : ℝ) := by linarith
  have hG : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc a (a + (U : ℝ))) G :=
    isClassicalSolOn_covariantGradient_of_isYMFlowOn S S.bracket
      (fun X Y v => eq_sub_iff_add_eq.mpr (S.bracket_leibniz X Y v).symm)
      ha haa haU hBpos (isClassicalSolOn_curvature01 S ha haa haU hBpos)
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have hAcceleration (r : ℝ) (hr : r ∈ I) (x : Torus2) :
      ‖deriv (fun s => dB s x) r‖ ≤ 4 * P₃ + 4 * C * M * P₁ := by
    have hE : (fun s => dB s x) =ᶠ[𝓝 r] fun s => -J (G s x) :=
      (show ∀ᶠ s in 𝓝 r, s ∈ I from isOpen_Ioo.mem_nhds hr).mono fun s hs => hVel s hs x
    have hGt := hG.2 r (by rwa [interior_Icc]) x
    have hd := (J.hasFDerivAt.comp_hasDerivAt r hGt).neg.congr_of_eventuallyEq hE
    rw [hd.deriv, hJ, show 4 * P₃ + 4 * C * M * P₁ = 2 * (2 * P₃ + 2 * (C * M * P₁)) by ring]
    refine window_norm_pair_le _ (by positivity) fun i => ?_
    have hLap : ‖covLap S.bracket (B r) (fun y => G r y i) x‖ ≤ 2 * P₃ := by
      rw [show (fun y => G r y i) = covD S.bracket (B r) i (F r) from rfl,
        covLap, Fin.sum_univ_two, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₃ r hr 0 0 i x) (h₃ r hr 1 1 i x))
    have hBracket (j : Fin 2) : ‖S.bracket (F r x) (G r x j)‖ ≤ C * M * P₁ :=
      (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hF r hr x) hC)
          (h₁ r hr j x) (norm_nonneg _) (mul_nonneg hC hM))
    have hCurv : ‖curvAct S S.bracket (B r) x (G r x) i‖ ≤ C * M * P₁ := by
      rw [curvAct_eq_rotBlock]
      fin_cases i
      · exact hBracket 1
      · change ‖-S.bracket (F r x) (G r x 0)‖ ≤ _
        rw [norm_neg]
        exact hBracket 0
    simp only [covLapCurv, covLapOneForm, PiLp.add_apply, PiLp.smul_apply]
    refine (norm_add_le _ _).trans (add_le_add hLap ?_)
    simpa only [norm_smul, Real.norm_ofNat] using
      mul_le_mul_of_nonneg_left hCurv (by norm_num : (0 : ℝ) ≤ 2)
  have hSecondOrder :=
    add_le_add (window_uniform_norm_le hFTime) (window_uniform_norm_le hVelGrad)
  have hFirstOrder :=
    add_le_add (window_uniform_norm_le hGrad) (window_uniform_norm_le hVelBound)
  rw [nearYangMillsFlowNorm_comp_const_add]
  change ENNReal.ofReal ((U : ℝ) ^ (3 / 2 : ℝ)) *
      slabUniformNorm I (fun r x => deriv (fun s => dB s x) r) +
    (U : ℝ≥0∞) * (slabUniformNorm I (fun r x => deriv (fun s => F s x) r) +
      slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)) +
    ENNReal.ofReal (Real.sqrt U) * (slabUniformNorm I G + slabUniformNorm I dB) ≤ _
  refine (add_le_add (add_le_add (mul_le_mul_right (window_uniform_norm_le hAcceleration) _)
    (mul_le_mul_right hSecondOrder _)) (mul_le_mul_right hFirstOrder _)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * P₂) (by positivity),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * P₁) (by positivity)]
  have hWeight₃ : 0 ≤ (U : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg U.2 _
  have hTerm₃ : 0 ≤ (U : ℝ) ^ (3 / 2 : ℝ) * (4 * P₃ + 4 * C * M * P₁) := by positivity
  have hTerm₂ : 0 ≤ (U : ℝ) * (2 * P₂ + 4 * P₂) := by positivity
  have hTerm₁ : 0 ≤ Real.sqrt U * (2 * P₁ + 2 * P₁) := by positivity
  rw [← ENNReal.ofReal_mul hWeight₃,
    ← ENNReal.ofReal_mul (p := (U : ℝ)) (q := 2 * P₂ + 4 * P₂) hU.le,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg (U : ℝ)), ← ENNReal.ofReal_add hTerm₃ hTerm₂,
    ← ENNReal.ofReal_add (add_nonneg hTerm₃ hTerm₂) hTerm₁]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  dsimp [C]
  ring

private theorem window_log_threshold {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ L₀ : ℝ, 16 ≤ L₀ ∧ ∀ L ≥ L₀,
      2 ≤ Real.log L ∧ 1 ≤ a * Real.log L ∧ Real.log L ≤ L / 16 ∧
        L * Real.exp (-κ * L) ≤ a := by
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hPow : Tendsto (fun L : ℝ => L * Real.exp (-κ * L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ
  have hLarge : ∀ᶠ L : ℝ in atTop, 16 ≤ L ∧ 2 ≤ Real.log L ∧ 1 ≤ a * Real.log L ∧
      Real.log L ≤ L / 16 ∧ L * Real.exp (-κ * L) ≤ a := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop (1 / a), hLog,
      hPow.eventually_lt_const ha] with L hL h₂ hInv hUpper hExp
    refine ⟨hL, h₂, ?_, ?_, hExp.le⟩
    · rw [mul_comm]
      exact (div_le_iff₀ ha).mp hInv
    · simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L)] at hUpper
      linarith [le_abs_self (Real.log L)]
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hLarge
  exact ⟨L₀, (hL₀ L₀ le_rfl).1, fun L hL => (hL₀ L hL).2⟩

private theorem window_duration_logs {T v L : ℝ} (hT : T ∈ Ioo 0 1)
    (hL : L = |Real.log T|) (hv₀ : T ^ 2 ≤ v) (hv₁ : v ≤ T) :
    L ≤ |Real.log v| ∧ |Real.log v| ≤ 2 * L := by
  have hv : 0 < v := (pow_pos hT.1 2).trans_le hv₀
  have h₀ := Real.log_le_log (pow_pos hT.1 2) hv₀
  have h₁ := Real.log_le_log hv hv₁
  rw [Real.log_pow, Nat.cast_ofNat] at h₀
  rw [hL, abs_of_neg (Real.log_neg hv (hv₁.trans_lt hT.2)),
    abs_of_neg (Real.log_neg hT.1 hT.2)]
  constructor <;> linarith

private theorem window_growth_bound {J A a L q : ℝ} (hJ : 0 < J) (hA : 0 < A)
    (hL : 1 ≤ L) (hq : q ≤ 1 + a * Real.log L) (ha : J * A * a ≤ 1 / 100) :
    Real.exp (J * A * q) ≤ Real.exp (J * A) * L ^ (1 / 100 : ℝ) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL), ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ J * A * (1 + a * Real.log L) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = J * A + J * A * a * Real.log L := by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ha (Real.log_nonneg hL)]

private theorem window_weighted_profile_bound
    {C M A T L z v H G : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hG : 0 < G) (hT : 0 < T)
    (hL : 1 ≤ L) (hz : 1 ≤ z) (hH₁ : 2 ≤ Real.log H) (hzH : z ≤ Real.log H)
    (hH₀ : 0 < H) (hH₂ : H ≤ 2 * L) (hv : v = (T / L) * z)
    (hA : (T / L) * M = A) :
    let d := T / L
    let P := G * L ^ (1 / 100 : ℝ) / T
    let P₁ := P * d ^ (-(1 / 2) : ℝ)
    let P₂ := P * d ^ (-1 : ℝ)
    let P₃ := P * d ^ (-(3 / 2) : ℝ)
    v ^ (3 / 2 : ℝ) * (4 * P₃ + 4 * C * M * P₁) + v * (6 * P₂) +
        Real.sqrt v * (4 * P₁) ≤
      (2 * (14 + 4 * C * A) * G) * Real.log H ^ (100 : ℕ) / (Real.sqrt H * v) := by
  intro d P P₁ P₂ P₃
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 < d := div_pos hT hL₀
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA₀ : 0 ≤ A := hA ▸ mul_nonneg hd.le hM
  have hv₀ : 0 < v := hv.symm ▸ mul_pos hd (zero_lt_one.trans_le hz)
  have hScale (p : ℝ) : v ^ p * (P * d ^ (-p)) = z ^ p * P := by
    rw [hv, Real.mul_rpow hd.le (by positivity), Real.rpow_neg hd.le]
    field_simp [(Real.rpow_pos_of_pos hd p).ne']
  have hScale₁ : Real.sqrt v * P₁ = z ^ (1 / 2 : ℝ) * P := by
    rw [Real.sqrt_eq_rpow]
    exact hScale _
  have hScale₂ : v * P₂ = z * P := by simpa only [Real.rpow_one] using hScale 1
  have hScale₃ : v ^ (3 / 2 : ℝ) * P₃ = z ^ (3 / 2 : ℝ) * P := hScale _
  have hMixed : v ^ (3 / 2 : ℝ) * (M * P₁) = A * z ^ (3 / 2 : ℝ) * P := by
    have he : d ^ (3 / 2 : ℝ) * d ^ (-(1 / 2) : ℝ) = d := by
      rw [← Real.rpow_add hd, show (3 / 2 : ℝ) + -(1 / 2) = 1 by norm_num, Real.rpow_one]
    rw [hv, Real.mul_rpow hd.le (by positivity)]
    change d ^ (3 / 2 : ℝ) * z ^ (3 / 2 : ℝ) * (M * (P * d ^ (-(1 / 2) : ℝ))) = _
    rw [show d ^ (3 / 2 : ℝ) * z ^ (3 / 2 : ℝ) * (M * (P * d ^ (-(1 / 2) : ℝ))) =
      (d ^ (3 / 2 : ℝ) * d ^ (-(1 / 2) : ℝ)) * M * z ^ (3 / 2 : ℝ) * P by ring,
      he, hA]
  have hPower (p : ℝ) (hp : p ≤ 2) : z ^ p ≤ z ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hz hp
  have hOne : z ≤ z ^ 2 := by simpa only [Real.rpow_one] using hPower 1 (by norm_num)
  have hThreeHalves := hPower (3 / 2) (by norm_num)
  have hHalfPower := hPower (1 / 2) (by norm_num)
  have hProfile :
      v ^ (3 / 2 : ℝ) * (4 * P₃ + 4 * C * M * P₁) + v * (6 * P₂) +
        Real.sqrt v * (4 * P₁) ≤ (14 + 4 * C * A) * z ^ 2 * P := by
    calc
      _ = 4 * (v ^ (3 / 2 : ℝ) * P₃) + 4 * C * (v ^ (3 / 2 : ℝ) * (M * P₁)) +
          6 * (v * P₂) + 4 * (Real.sqrt v * P₁) := by ring
      _ = 4 * (z ^ (3 / 2 : ℝ) * P) + 4 * C * (A * z ^ (3 / 2 : ℝ) * P) +
          6 * (z * P) + 4 * (z ^ (1 / 2 : ℝ) * P) := by
        rw [hScale₃, hMixed, hScale₂, hScale₁]
      _ ≤ 4 * (z ^ 2 * P) + 4 * C * (A * z ^ 2 * P) +
          6 * (z ^ 2 * P) + 4 * (z ^ 2 * P) := by
        gcongr
      _ = _ := by ring
  refine hProfile.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have hRoot : Real.sqrt H ≤ 2 * Real.sqrt L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hH₀.le, mul_pow, Real.sq_sqrt hL₀.le]
    linarith
  have hSmallPow : L ^ (1 / 100 : ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hZPow : z ^ 3 ≤ Real.log H ^ (100 : ℕ) :=
    (pow_le_pow_left₀ (by positivity) hzH 3).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  calc
    _ ≤ (14 + 4 * C * A) * z ^ 2 * (G * Real.sqrt L / T) * (2 * Real.sqrt L * v) := by
      dsimp only [P]
      gcongr
    _ = 2 * (14 + 4 * C * A) * G * z ^ 3 := by
      rw [hv]
      calc
        _ = 2 * (14 + 4 * C * A) * G * z ^ 3 * (Real.sqrt L ^ 2 / L) := by
          field_simp
        _ = _ := by rw [Real.sq_sqrt hL₀.le, div_self hL₀.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZPow (by positivity)

/-- Internal (#98; TeX L12809–12873 and L13073–13077). Choose the short window
with R-054 ordering and both inputs to the logarithmic Mehler estimate. -/
theorem nearYMWholeSlab_exists_window (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ C₁ cstar : ℝ, 0 < C₁ → 0 < cstar →
        ∃ a₀ K T₀ : ℝ, 0 < a₀ ∧ 0 < K ∧ 0 < T₀ ∧
          ∀ {T : ℝ}, T ∈ Ioo 0 T₀ → ∀ {B : ℝ → Torus2 → Conn},
            IsYMFlowOn S (Icc 0 T) B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T →
            let L := |Real.log T|
            ∃ t₀ m t₁ : ℝ, T / 8 ≤ t₀ ∧ t₀ < m ∧ m < t₁ ∧
              m + T ^ (1 + kappaOf ϰ) ≤ t₁ ∧ t₁ ≤ 3 * T / 8 ∧
              m - t₀ = a₀ * T / L ∧ t₁ - t₀ = a₀ * T * Real.log L / L ∧
              m - t₀ ≤ (t₁ - t₀) / 2 ∧
              (∀ t ∈ Icc t₀ t₁,
                Real.sqrt (∫ x : Torus2, ‖covDivCurvature S (B t) x‖ ^ 2) ≤
                  K * L ^ (1 / 100 : ℝ) / T) ∧
              let U : ℝ≥0 := (t₁ - t₀).toNNReal
              let B₀ := fun r => B (t₀ + r)
              YangMillsGlobal.Proofs.nearYangMillsFlowNorm S U B₀ ≤
                ENNReal.ofReal
                  (K * Real.log |Real.log (U : ℝ)| ^ (100 : ℕ) /
                    (Real.sqrt |Real.log (U : ℝ)| * U)) ∧
              (∀ t ∈ Icc 0 (U : ℝ), ∀ x : Torus2,
                ‖curvature S (B₀ t) x 0 1‖ ≤ cstar * Real.log |Real.log (U : ℝ)| / U) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with C₀ hC₀
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hϰ
  intro C₁ cstar hC₁ hstar
  have hϰ₀ : 0 < ϰ := hϰ
  have hC₀₀ : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  let A := 8 * deltaLossOf ϰ / C₀
  have hA : 0 < A := by dsimp [A, deltaLossOf]; positivity
  obtain ⟨J, hJ, hJets⟩ := nearYMWholeSlab_curvatureDerivativeJets S A hA.le
  let a₀ := min 1 (min ((1 / 100) / (J * A)) (cstar / A))
  have ha₀ : 0 < a₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ha₁ : a₀ ≤ 1 := min_le_left _ _
  have hJa : J * A * a₀ ≤ 1 / 100 := by
    rw [mul_comm (J * A)]
    exact (le_div_iff₀ (mul_pos hJ hA)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hAa : A * a₀ ≤ cstar := by
    rw [mul_comm A]
    exact (le_div_iff₀ hA).mp ((min_le_right _ _).trans (min_le_right _ _))
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  let G := J * Real.exp (J * A) * (3 * C₁)
  have hG : 0 < G := by dsimp [G]; positivity
  let K := max G (2 * (14 + 4 * C * A) * G)
  obtain ⟨L₀, hL₀, hLarge⟩ := window_log_threshold ha₀ hκ
  refine ⟨a₀, K, Real.exp (-L₀), ha₀, hG.trans_le (le_max_left _ _), Real.exp_pos _, ?_⟩
  intro T hT B hB hLoss hD L
  have hT₀ : 0 < T := hT.1
  have hT₁ : T < 1 := hT.2.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have hlog : Real.log T = -L := by
    dsimp [L]
    rw [abs_of_neg (Real.log_neg hT₀ hT₁), neg_neg]
  have hTL₀ : L₀ ≤ L := by
    have h := Real.log_le_log hT₀ hT.2.le
    rw [hlog, Real.log_exp] at h
    linarith
  have hL₁ : 1 ≤ L := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨hlog₂, hz₁, hlogUpper, hTimePow⟩ := hLarge L hTL₀
  let d := T / L
  -- The window is z times the smoothing lag d.
  let z := a₀ * Real.log L
  let v := d * z
  let M := A * L / T
  have hd : 0 < d := div_pos hT₀ hL
  have hz : 0 < z := zero_lt_one.trans_le hz₁
  have hv : 0 < v := mul_pos hd hz
  have hM : 0 < M := div_pos (mul_pos hA hL) hT₀
  have hDM : d * M = A := by dsimp [d, M]; field_simp
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    exact (div_le_iff₀ hL).mpr (by linarith)
  have hEndGap : d + v ≤ T / 8 := by
    have hzUpper : z ≤ L / 16 :=
      (mul_le_of_le_one_left (by linarith : 0 ≤ Real.log L) ha₁).trans hlogUpper
    calc
      d + v = d * (1 + z) := by dsimp [v]; ring
      _ ≤ d * (L / 8) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = T / 8 := by dsimp [d]; field_simp
  obtain ⟨a, ha, hDa⟩ := window_dissipation_pole S hT₀ hC₁ hB hD
  have ha₀' : 0 < a := (by positivity : 0 < T / 8).trans_le ha.1
  let t₀ := a + d
  let m := t₀ + a₀ * d
  let t₁ := t₀ + v
  have hLeft : T / 8 ≤ t₀ := by dsimp [t₀]; linarith [ha.1]
  have ht₀ : 0 < t₀ := (by positivity : 0 < T / 8).trans_le hLeft
  have hRight : t₁ ≤ 3 * T / 8 := by dsimp [t₁, t₀]; linarith [ha.2]
  have ht₁T : t₁ ≤ T := by linarith
  have hmid : t₀ < m := lt_add_of_pos_right _ (mul_pos ha₀ hd)
  have hHalf : a₀ * d ≤ v / 2 := by
    dsimp [v, z]
    nlinarith [mul_nonneg (mul_nonneg hd.le ha₀.le) (show 0 ≤ Real.log L - 2 by linarith)]
  have hmt₁ : m < t₁ := by dsimp [m, t₁]; linarith
  have hLag : T ^ (1 + kappaOf ϰ) ≤ a₀ * d := by
    have h := (le_div_iff₀ hL).mpr (by linarith [hTimePow] :
      Real.exp (-kappaOf ϰ * L) * L ≤ a₀)
    rw [Real.rpow_add hT₀, Real.rpow_one, Real.rpow_def_of_pos hT₀, hlog]
    calc
      _ = T * Real.exp (-kappaOf ϰ * L) := by rw [mul_comm (-L), mul_neg, neg_mul]
      _ ≤ T * (a₀ / L) := mul_le_mul_of_nonneg_left h hT₀.le
      _ = _ := by dsimp [d]; ring
  have hF := window_curvature_bound S hC₀₀ ⟨hT₀, hT₁⟩ hB hLoss
  have hM₀ : ∀ x : Torus2, ‖curvature S (B a) x 0 1‖ ≤ M :=
    hF a ⟨ha.1, by linarith [ha.2]⟩
  obtain ⟨hDJet, hWords⟩ := hJets hB ha₀' hd hd₁
    (show a + d ≤ T by dsimp [t₁, t₀] at ht₁T; linarith) hM.le hDM.le hM₀
  let P := G * L ^ (1 / 100 : ℝ) / T
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJetFactor (r : ℝ) (hr : r ∈ Icc t₀ t₁) :
      J * Real.exp (J * M * (r - a)) *
        Real.sqrt (∫ x : Torus2, ‖covDivCurvature S (B a) x‖ ^ 2) ≤ P := by
    have hq : (r - a) / d ≤ 1 + z := by
      apply (div_le_iff₀ hd).2
      calc
        r - a ≤ d + v := by
          have h := hr.2
          dsimp [t₁, t₀] at h
          linarith
        _ = _ := by dsimp [v]; ring
    have heq : J * M * (r - a) = J * A * ((r - a) / d) := by
      rw [← hDM]
      field_simp
    have hExp := window_growth_bound hJ hA hL₁ hq hJa
    rw [← heq] at hExp
    calc
      _ ≤ J * (Real.exp (J * A) * L ^ (1 / 100 : ℝ)) * (3 * C₁ / T) := by
        gcongr
      _ = _ := by dsimp [P, G]; ring
  have hJetWords (r : ℝ) (hr : r ∈ Icc t₀ t₁) (w : List (Fin 2))
      (hw₁ : 1 ≤ w.length) (hw₃ : w.length ≤ 3) (x : Torus2) :
      ‖covariantDerivativeWord S.bracket (B r) (fun y => curvature S (B r) y 0 1) w x‖ ≤
        P * d ^ (-(w.length : ℝ) / 2) := by
    refine (hWords r ⟨hr.1, hr.2.trans ht₁T⟩ w hw₁ hw₃ x).trans ?_
    rw [mul_right_comm (J * Real.exp (J * M * (r - a)))]
    exact mul_le_mul_of_nonneg_right (hJetFactor r hr) (Real.rpow_nonneg hd.le _)
  have ht₁₀ : t₁ - t₀ = v := by dsimp [t₁]; ring
  let U := (t₁ - t₀).toNNReal
  have hU : (U : ℝ) = v := by
    change ((t₁ - t₀).toNNReal : ℝ) = v
    rw [ht₁₀, Real.coe_toNNReal _ hv.le]
  have hU₀ : 0 < (U : ℝ) := hU.symm ▸ hv
  have ht₀U : t₀ + (U : ℝ) = t₁ := by rw [hU]
  have hTexp : T = Real.exp (-L) := by rw [← hlog, Real.exp_log hT₀]
  have hTL : T * L ≤ 1 := calc
    _ ≤ T * Real.exp L := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp L]) hT₀.le
    _ = _ := by nth_rw 1 [hTexp]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hvLower : T ^ 2 ≤ v := calc
    _ ≤ d := (le_div_iff₀ hL).mpr (by nlinarith [mul_le_mul_of_nonneg_left hTL hT₀.le])
    _ ≤ _ := by dsimp [v]; exact le_mul_of_one_le_right hd.le hz₁
  have hvUpper : v ≤ T := by linarith
  let H := |Real.log (U : ℝ)|
  have hHH : L ≤ H ∧ H ≤ 2 * L := by
    dsimp [H]
    rw [hU]
    exact window_duration_logs ⟨hT₀, hT₁⟩ rfl hvLower hvUpper
  have hH : 0 < H := hL.trans_le hHH.1
  have hlogH : Real.log L ≤ Real.log H := Real.log_le_log hL hHH.1
  have hFS (r : ℝ) (hr : r ∈ Icc t₀ t₁) (x : Torus2) :
      ‖curvature S (B r) x 0 1‖ ≤ M := hF r ⟨hLeft.trans hr.1, hr.2.trans ht₁T⟩ x
  have hSub : Ioo t₀ (t₀ + (U : ℝ)) ⊆ Icc t₀ t₁ := by
    rw [ht₀U]
    exact Ioo_subset_Icc_self
  let P₁ := P * d ^ (-(1 / 2) : ℝ)
  let P₂ := P * d ^ (-1 : ℝ)
  let P₃ := P * d ^ (-(3 / 2) : ℝ)
  have hProfile := window_flow_norm_of_words S hB ht₀ hU₀ (ht₀U ▸ ht₁T)
    (M := M) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃)
    hM.le (by dsimp [P₁]; positivity) (by dsimp [P₂]; positivity) (by dsimp [P₃]; positivity)
    (fun r hr => hFS r (hSub hr))
    (fun r hr i x => by
      have h := hJetWords r (hSub hr) [i] (by simp) (by simp) x
      norm_num [P₁] at h ⊢
      exact h)
    (fun r hr i j x => by
      have h := hJetWords r (hSub hr) [i, j] (by simp) (by simp) x
      norm_num [P₂] at h ⊢
      exact h)
    (fun r hr i j k x => by
      have h := hJetWords r (hSub hr) [i, j, k] (by simp) (by simp) x
      norm_num [P₃] at h ⊢
      exact h)
  have hzH : z ≤ Real.log H :=
    (mul_le_of_le_one_left (by linarith : 0 ≤ Real.log L) ha₁).trans hlogH
  have hProfile' := window_weighted_profile_bound (v := (U : ℝ)) hC hM.le hG hT₀ hL₁ hz₁
    (hlog₂.trans hlogH) hzH hH hHH.2 hU hDM
  refine ⟨t₀, m, t₁, hLeft, hmid, hmt₁, ?_, hRight, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [m, t₁]
    linarith
  · dsimp [m, d]
    ring
  · rw [ht₁₀]
    dsimp [v, d, z]
    ring
  · rw [ht₁₀]
    dsimp [m]
    linarith
  · intro r hr
    have hra : r ∈ Icc a T := ⟨(le_add_of_nonneg_right hd.le).trans hr.1, hr.2.trans ht₁T⟩
    refine (hDJet r hra).trans ((hJetFactor r hr).trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hL.le _)) hT₀.le
  · refine hProfile.trans (ENNReal.ofReal_le_ofReal (hProfile'.trans ?_))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (by linarith : 0 ≤ Real.log H) _)) (by positivity)
  · intro r hr x
    have hMem : t₀ + r ∈ Icc t₀ t₁ :=
      ⟨le_add_of_nonneg_right hr.1, ht₀U ▸ add_le_add_right hr.2 t₀⟩
    refine (hFS (t₀ + r) hMem x).trans ((le_div_iff₀ hU₀).mpr ?_)
    change M * (U : ℝ) ≤ cstar * Real.log H
    calc
      M * (U : ℝ) = M * v := by rw [hU]
      M * v = (A * a₀) * Real.log L := by
        calc
          M * v = (d * M) * (a₀ * Real.log L) := by dsimp [v, z]; ring
          _ = _ := by rw [hDM]; ring
      _ ≤ cstar * Real.log L := mul_le_mul_of_nonneg_right hAa (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogH hstar.le

end YangMillsGlobal

end
