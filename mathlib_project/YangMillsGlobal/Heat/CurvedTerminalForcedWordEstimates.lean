/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.TerminalForcedEnergy
public import YangMillsGlobal.Heat.TerminalForcedWordEstimates

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.TerminalCurvatureDifference
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian

/-! # Curved terminal forced word estimates

The heat-row bounds at orders zero through two for the forced curvature equation.
See `Yang-Mills_Global.tex` L6070–6142.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open scoped Interval

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

-- Supply the usual operator norm structures for the inner map of the bilinear action.
noncomputable local instance curvedWordEndomorphismNorm :
    NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance curvedWordEndomorphismNormedSpace :
    NormedSpace ℝ (OneFormVal E →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable abbrev curvedWordLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

private theorem curvedWord_divergence
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → OneFormVal E} (hB : IsYMFlowOn S (Icc a b) B)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift G) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (i : Fin 2) (w : List (Fin 2)) :
    let act' := oneFormAct act
    let U := fun r => covariantDerivativeWord act' (B r) (u r) (i :: w)
    let P := fun r y => curvatureHeatPotential S act (B r) y (u r y)
    let R := fun r y => scalarHeatWordForcing S act' (B r) (u r) (i :: w) y +
      covariantDerivativeWord act' (B r) (P r) (i :: w) y
    let H := fun r => covariantDerivativeWord act' (B r) (G r) w
    ContinuousOn (curvedWordLift R) (Icc a b ×ˢ univ) ∧
      IsClassicalSolOn (fun r f y => covLap act' (B r) f y + R r y +
        ∑ l, covD act' (B r) l (if l = i then H r else 0) y) (Icc a b) U := by
  intro act' U P R H
  let J := fun r y => P r y + G r y
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift P) (Icc a b ×ˢ univ) := by
    let F (z : ℝ × (Fin 2 → ℝ)) : Fin 2 → Fin 2 → 𝔤 :=
      curvature S (B z.1) (torusProj z.2)
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Icc a b ×ˢ univ) := by
      refine contDiffOn_pi.2 (fun i => contDiffOn_pi.2 (fun j => ?_))
      exact contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB.1) i j
    have hP := ((curvatureHeatAction act).contDiff.comp_contDiffOn hF).clm_apply hu.1
    simpa only [curvedWordLift, curvatureHeatPotential, smul_apply, Function.comp_apply, F, P]
      using hP.const_smul (2 : ℝ)
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift J) (Icc a b ×ˢ univ) := hP.add hG
  have hu' : IsClassicalSolOn (fun r f y => covLap act' (B r) f y + J r y) (Icc a b) u := by
    refine ⟨hu.1, fun r hr y => ?_⟩
    have hBr := contDiff_torusLift_slice (f := B) hB.1 (interior_subset hr)
    have hur := contDiff_torusLift_slice (f := u) hu.1 (interior_subset hr)
    simpa only [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act
      (hBr.of_le (by simp)) (hur.of_le (by simp)), J, P, act', add_assoc] using hu.2 r hr y
  have hLie := oneFormAct_bracket S act hact
  obtain ⟨hscalar, _, _⟩ :=
    isClassicalSolOn_covariantDerivativeWord_divergence_internal S act' hLie hab hB hJ hu' i w
  refine ⟨hscalar.add (contDiffOn_covariantDerivativeWord act' hab hB.1 hP _).continuousOn,
    ⟨contDiffOn_covariantDerivativeWord act' hab hB.1 hu.1 _, ?_⟩⟩
  intro r hr y
  rw [interior_Icc] at hr
  have hsum : (∑ l, covD act' (B r) l (if l = i then H r else 0) y) =
      covariantDerivativeWord act' (B r) (G r) (i :: w) y := by
    rw [Finset.sum_eq_single i]
    · simp only [H, ite_true, covariantDerivativeWord]
    · intro l _ hl
      simp [hl, covD, torusPartial]
    · simp
  have hadd (v : List (Fin 2)) : covariantDerivativeWord act' (B r) (J r) v =
      covariantDerivativeWord act' (B r) (P r) v +
        covariantDerivativeWord act' (B r) (G r) v := by
    induction v with
    | nil => rfl
    | cons l v ih =>
      rw [covariantDerivativeWord, ih]
      have hs {f : ℝ → Torus2 → OneFormVal E}
          (hf : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift f) (Icc a b ×ˢ univ)) :=
        (contDiff_torusLift_slice (f := fun t => covariantDerivativeWord act' (B t) (f t) v)
          (contDiffOn_covariantDerivativeWord act' hab hB.1 hf v)
          (Ioo_subset_Icc_self hr)).differentiable (by simp)
      exact funext (covD_add_of_differentiable act' (B r) (hs hP) (hs hG) l)
  have hd := hasDerivAt_covariantDerivativeWord_forced_Icc_internal S act' hLie hB hJ hu'
    hr (i :: w) y
  rw [hadd] at hd
  change HasDerivAt (fun t => U t y) (covLap act' (B r) (U r) y + R r y + _) r
  rw [hsum]
  simpa only [U, R, Pi.add_apply, add_assoc] using hd

private theorem curvedWord_gronwall_ne_top
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc a b ×ˢ univ)) (C₀ : ℝ) :
    gronwallFactor C₀ (fun r => curvature S (B r)) a b ≠ ⊤ := by
  obtain ⟨_, f, _, _, _, hf, _, _⟩ := difference_curvature_profile S hab hB 0
  rw [gronwallFactor, ← hf, ennrealExpMul_of_ne_top _ ENNReal.ofReal_ne_top]
  exact ENNReal.ofReal_ne_top

private theorem curvedWord_zero
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {C₀ : ℝ} (hC₀ : 2 * ‖act.toContinuousBilinearMap‖ ≤ C₀)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc a b ×ˢ univ))
    (hG : ContinuousOn (curvedWordLift G) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (hu0 : u a = 0) :
    terminalForcedWordEstimate (oneFormAct act) B u G a b
      (ENNReal.ofReal 2 * gronwallFactor C₀ (fun r => curvature S (B r)) a b) 0 := by
  let act' := oneFormAct act
  let N := terminalForcingNorm act' B G a b 0
  let F := fun r => curvature S (B r)
  let Gr := gronwallFactor C₀ F a b
  have hC₀n : 0 ≤ C₀ := (by positivity : 0 ≤ 2 * ‖act.toContinuousBilinearMap‖).trans hC₀
  intro x
  change _ ≤ ENNReal.ofReal 2 * Gr * N ∧ _ ≤ ENNReal.ofReal 2 * Gr * N
  by_cases hN : N = ⊤
  · rw [hN, ENNReal.mul_top (mul_ne_zero (by norm_num)
      (ne_of_gt (zero_lt_one.trans_le (one_le_gronwallFactor hC₀n F a b))))]
    exact ⟨le_top, le_top⟩
  have hGr : Gr ≠ ⊤ := curvedWord_gronwall_ne_top S hab hB C₀
  let M := Gr.toReal * N.toReal
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMc : ENNReal.ofReal M = Gr * N := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hGr,
      ENNReal.ofReal_toReal hN]
  have hN₀ : N = ∫⁻ r in Ioo a b, ⨆ y, ENNReal.ofReal ‖G r y‖ := by
    simp [N, terminalForcingNorm, covariantDerivativeWord]
  have huc := continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hD (j : Fin 2) := continuous_torusLift_slab (f := fun r => covD act' (B r) j (u r))
    (contDiffOn_covD_torusLift act' hab (m := (⊤ : ℕ∞)) hB (by simpa using hu.1) j).continuousOn
  let g : C(Icc a b × Torus2, OneFormVal E) := ⟨_, continuous_torusLift_slab (f := G) hG⟩
  let gMax (r : ℝ) := ‖g.curry (projIcc a b hab.le r)‖
  have hgMax : Continuous gMax := (g.curry.continuous.comp continuous_projIcc).norm
  have hgr (r : ℝ) (hr : r ∈ Icc a b) :
      gMax r = ⨆ y : Torus2, ‖G r y‖ := by
    dsimp only [gMax]
    rw [projIcc_of_mem hab.le hr, ContinuousMap.norm_eq_iSup_norm]
    rfl
  have hgLe (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) : ‖G r y‖ ≤ gMax r := by
    dsimp only [gMax]
    rw [projIcc_of_mem hab.le hr]
    exact ContinuousMap.norm_coe_le_norm (g.curry ⟨r, hr⟩) y
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  have hcut (c : ℝ) (hc : c ∈ Ioo a b) :
      Real.sqrt (∫ y, K c y * ‖u c y‖ ^ 2) ≤ M ∧
        Real.sqrt (∫ r in a..c, ∫ y, K r y *
          ∑ j : Fin 2, ‖covD act' (B r) j (u r) y‖ ^ 2) ≤ M := by
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2.le
    have hprod : Icc a c ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      prod_mono hsub subset_rfl
    have hgc : Continuous (fun p : Icc a c × Torus2 => G p.1 p.2) :=
      g.continuous.comp ((continuous_inclusion hsub).prodMap continuous_id)
    have hvc : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y)
        (Icc a c) u := ⟨hu.1.mono hprod, fun r hr => hu.2 r (interior_mono hsub hr)⟩
    obtain ⟨hK, hKb, hKn⟩ := lateHeatRow_backwardWeight (a := a) hc.2 x
    have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
    have hrow := sqrt_integral_weighted_covLapCurv_forced_energy_le S act hskew hc.1
      ((hB.of_le (by simp)).mono hprod) hgc hvc hK hKb hKn (right_mem_Icc.mpr hc.1.le)
    have hD_eq (r : ℝ) (hr : r ∈ uIcc a c) (y : Torus2) :
        (∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) =
          ∑ j : Fin 2, ‖covD act' (B r) j (u r) y‖ ^ 2 := by
      rw [uIcc_of_le hc.1.le] at hr
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact (norm_sq_covD_oneFormDiagonalAction act
        (contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) (hsub hr)) j y).symm
    have hD_integral : (∫ r in a..c, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) =
        ∫ r in a..c, ∫ y, K r y * ∑ j : Fin 2, ‖covD act' (B r) j (u r) y‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      simp only [hD_eq r hr]
    change Real.sqrt ((∫ y, K c y * ‖u c y‖ ^ 2) + 2 *
      (∫ r in a..c, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2)) ≤ _ at hrow
    rw [hD_integral] at hrow
    have hExp : Real.exp (∫ r in a..c, ⨆ z : Torus2,
        ‖curvatureHeatPotential S act (B r) z‖) ≤ Gr.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hGr).mp
      have h := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B zero_le_one hc.1.le
      rw [one_mul, one_mul] at h
      exact (h.trans (gronwallFactor_mono_const hC₀ F a c)).trans
        (gronwallFactor_mono_interval hC₀n F le_rfl hc.2.le)
    let p (r : ℝ) := Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)
    have hp : ContinuousOn p (Icc a c) := Real.continuous_sqrt.comp_continuousOn
      (forcedWord_integral_continuousOn_internal (hKc.mul (hgc.norm.pow 2)))
    have hforcing : (∫ r in a..c, p r) ≤ N.toReal := by
      refine (intervalIntegral.integral_mono_on hc.1.le (hp.intervalIntegrable_of_Icc hc.1.le)
        (hgMax.intervalIntegrable a c) (fun r hr => ?_)).trans ?_
      · have hs : Continuous (fun y : Torus2 => (⟨r, hr⟩, y) : _ → Icc a c × Torus2) :=
          continuous_const.prodMk continuous_id
        have hKr := hKc.comp hs
        have hmass : ∫ y, K r y = 1 := by
          dsimp only [K]
          rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel (sub_pos.mpr
            (hr.2.trans_lt hc.2))]
        apply Real.sqrt_le_iff.mpr
        refine ⟨norm_nonneg _, ?_⟩
        calc
          (∫ y, K r y * ‖G r y‖ ^ 2) ≤ ∫ y, K r y * gMax r ^ 2 := integral_mono
            ((hKr.mul ((hgc.comp hs).norm.pow 2)).integrable_of_hasCompactSupport
              (.of_compactSpace _))
            ((hKr.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
            (fun y => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hgLe r (hsub hr) y) _) (hKn r hr y))
          _ = _ := by rw [integral_mul_const, hmass, one_mul]
      · apply (ENNReal.ofReal_le_iff_le_toReal hN).mp
        rw [hN₀]
        refine (ofReal_intervalIntegral_le_lintegral hc.1.le (fun _ _ => norm_nonneg _)).trans ?_
        refine (setLIntegral_mono' (g := fun r => ⨆ y, ENNReal.ofReal ‖G r y‖)
          measurableSet_Icc (fun r hr => ?_)).trans ?_
        · change ENNReal.ofReal (gMax r) ≤ ⨆ y, ENNReal.ofReal ‖G r y‖
          rw [hgr r (hsub hr)]
          exact ofReal_iSup_le_iSup_ofReal _
        · rw [← restrict_Ioo_eq_restrict_Icc]
          exact lintegral_mono_set (Ioo_subset_Ioo_right hc.2.le)
    simp only [hu0, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      integral_zero, Real.sqrt_zero, zero_add] at hrow
    have hrow := hrow.trans (mul_le_mul hExp hforcing
      (intervalIntegral.integral_nonneg hc.1.le (fun _ _ => Real.sqrt_nonneg _))
      ENNReal.toReal_nonneg)
    have hd : 0 ≤ ∫ r in a..c, ∫ y, K r y * ∑ j : Fin 2, ‖covD act' (B r) j (u r) y‖ ^ 2 :=
      intervalIntegral.integral_nonneg hc.1.le fun r hr => integral_nonneg fun y =>
        mul_nonneg (hKn r hr y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have he : 0 ≤ ∫ y, K c y * ‖u c y‖ ^ 2 := integral_nonneg fun y =>
      mul_nonneg (hKn c (right_mem_Icc.mpr hc.1.le) y) (sq_nonneg _)
    exact ⟨(Real.sqrt_le_sqrt (by linarith)).trans hrow,
      (Real.sqrt_le_sqrt (by linarith)).trans hrow⟩
  obtain ⟨henergy, hpoint⟩ := forcedWord_word_bounds_internal act' hab x 0 huc hD hM
    (fun c hc => by simpa only [pow_zero, one_mul, K] using (hcut c hc).1)
    (fun c hc => by simpa only [pow_zero, one_mul, K] using (hcut c hc).2)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hMc] at henergy
  rw [hMc] at hpoint
  constructor
  · simpa only [heatRowWordEnergy, covariantDerivativeWords, covariantDerivativeWord,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_assoc] using henergy
  · simp only [covariantDerivativeWords, covariantDerivativeWord, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] at hpoint
    exact hpoint.trans (by
      calc
        Gr * N = 1 * Gr * N := by rw [one_mul]
        _ ≤ ENNReal.ofReal 2 * Gr * N := by gcongr; norm_num)

private theorem curvedWord_residual_norm
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (y : Torus2)
    (w : List (Fin 2)) {k : ℕ} (hw : w.length = k) (hk : k ≤ 2)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hrate : ∀ i, scalarWordCurvatureRate S act A i y ≤
      4 * ‖act.toContinuousBilinearMap‖ * f i)
    (hrate' : ∀ i, scalarWordCurvatureRate S (oneFormAct act) A i y ≤
      4 * ‖(oneFormAct act).toContinuousBilinearMap‖ * f i) :
    let act' := oneFormAct act
    ‖scalarHeatWordForcing S act' A u w y +
        covariantDerivativeWord act' A (fun z => curvatureHeatPotential S act A z (u z)) w y‖ ≤
      (16 * (‖act.toContinuousBilinearMap‖ + ‖act'.toContinuousBilinearMap‖)) *
        ∑ i ∈ Finset.range (k + 1), f i *
          Real.sqrt (covariantWordEnergy act' A u (k - i) y) := by
  intro act'
  let X (i : ℕ) := Real.sqrt (covariantWordEnergy act' A u (k - i) y)
  let M := ∑ i ∈ Finset.range (k + 1), f i * X i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (Real.sqrt_nonneg _)
  have hpow : (2 : ℝ) ^ k ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
  have hsum (a : 𝔤 →ₗ[ℝ] OneFormVal E →ₗ[ℝ] OneFormVal E)
      (h : ∀ i, scalarWordCurvatureRate S a A i y ≤ 4 * ‖a.toContinuousBilinearMap‖ * f i) :
      (2 : ℝ) ^ k * (∑ i ∈ Finset.range k, scalarWordCurvatureRate S a A i y * X i) ≤
        16 * ‖a.toContinuousBilinearMap‖ * M := by
    have hmono : (∑ i ∈ Finset.range k, scalarWordCurvatureRate S a A i y * X i) ≤
        (4 * ‖a.toContinuousBilinearMap‖) * M := by
      simp only [M, Finset.mul_sum, ← mul_assoc]
      exact (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (h i) (Real.sqrt_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
          (fun i _ _ => mul_nonneg (mul_nonneg (by positivity) (hf i)) (Real.sqrt_nonneg _)))
    calc
      _ ≤ (2 : ℝ) ^ k * ((4 * ‖a.toContinuousBilinearMap‖) * M) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ 4 * ((4 * ‖a.toContinuousBilinearMap‖) * M) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hp := norm_covariantDerivativeWord_curvatureHeatPotential_le S act hact hA hu w y
  rw [hw] at hp
  have hp' : (2 : ℝ) ^ k * (∑ i ∈ Finset.range (k + 1),
      scalarWordCurvatureRate S act A i y * X i) ≤ 16 * ‖act.toContinuousBilinearMap‖ * M := by
    have hmono : (∑ i ∈ Finset.range (k + 1), scalarWordCurvatureRate S act A i y * X i) ≤
        (4 * ‖act.toContinuousBilinearMap‖) * M := by
      simp only [M, Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrate i) (Real.sqrt_nonneg _)
    calc
      _ ≤ (2 : ℝ) ^ k * ((4 * ‖act.toContinuousBilinearMap‖) * M) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ 4 * ((4 * ‖act.toContinuousBilinearMap‖) * M) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hs := (norm_scalarHeatWordForcing_le_curvatureRates_internal S act' A u y w hw).trans
    (hsum act' hrate')
  refine (norm_add_le _ _).trans ((add_le_add hs (hp.trans hp')).trans_eq ?_)
  change _ = (16 * (‖act.toContinuousBilinearMap‖ + ‖act'.toContinuousBilinearMap‖)) * M
  ring

private theorem curvedWord_lower_bound {j : ℕ} (hj : j ≤ 1)
    {s L M R : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {f X : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h₁ : s ^ j * X j ≤ L) (h₂ : X 0 ≤ L)
    (hR : R ≤ M * ∑ i ∈ Finset.range (j + 2), f i * X (j + 1 - i)) :
    R ≤ (M * f 0) * X (j + 1) +
      M * (L * (s * f 1) + (if j = 1 then 1 else 0) * L * (s ^ 2 * f 2)) /
        s ^ (j + 1) := by
  let P := L * (s * f 1) + (if j = 1 then 1 else 0) * L * (s ^ 2 * f 2)
  have hweighted :
      s ^ (j + 1) * (∑ i ∈ Finset.range (j + 2), f i * X (j + 1 - i)) ≤
        s ^ (j + 1) * (f 0 * X (j + 1)) + P := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have h := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hs.le (hf 1))
      norm_num [P, Finset.sum_range_succ]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hs.le (hf 1))
      have h' := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg s) (hf 2))
      norm_num [P, Finset.sum_range_succ] at h ⊢
      linarith only [h, h']
  refine le_of_mul_le_mul_left ?_ (pow_pos hs (j + 1))
  change s ^ (j + 1) * R ≤ s ^ (j + 1) * ((M * f 0) * X (j + 1) + M * P / s ^ (j + 1))
  calc
    _ ≤ s ^ (j + 1) * (M * ∑ i ∈ Finset.range (j + 2), f i * X (j + 1 - i)) :=
      mul_le_mul_of_nonneg_left hR (pow_nonneg hs.le _)
    _ = M * (s ^ (j + 1) * ∑ i ∈ Finset.range (j + 2), f i * X (j + 1 - i)) := by ring
    _ ≤ M * (s ^ (j + 1) * (f 0 * X (j + 1)) + P) := mul_le_mul_of_nonneg_left hweighted hM
    _ = _ := by field_simp [hs.ne']

private theorem curvedWord_scale_work (j : ℕ) {s t M f P₁ P₂ Q E W : ℝ}
    (hs : 0 < s) (ht : s ^ 2 = t)
    (h : W ≤ ((M * f) * Real.sqrt Q + M * (P₁ + P₂) / s ^ (j + 1)) * Real.sqrt E) :
    t ^ (j + 1) * W ≤
      (M * (s * f * Real.sqrt (t ^ j * Q) + P₁ + P₂)) * Real.sqrt (t ^ (j + 1) * E) := by
  subst t
  have hp (i : ℕ) : Real.sqrt ((s ^ 2) ^ i) = s ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hs.le _)]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (sq_nonneg _) _)).trans_eq ?_
  rw [Real.sqrt_mul (pow_nonneg (sq_nonneg _) _), hp, Real.sqrt_mul
    (pow_nonneg (sq_nonneg _) _), hp, ← pow_mul, Nat.mul_comm 2 (j + 1), pow_mul]
  field_simp [hs.ne']
  rw [pow_succ s j]
  ring

private theorem curvedWord_work_at {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : j ≤ 1)
    {K : Torus2 → ℝ} (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y) (hmass : ∫ y, K y = 1)
    {v R : Torus2 → W} (hv : Continuous v) (hR : Continuous R)
    {Q : ℕ → Torus2 → ℝ} (hQc : ∀ i, Continuous (Q i)) (hQn : ∀ i y, 0 ≤ Q i y)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hpoint : ∀ y, Real.sqrt t ^ j * Real.sqrt (Q j y) ≤ L)
    (hzero : ∀ y, Real.sqrt (Q 0 y) ≤ L)
    (hRle : ∀ y, ‖R y‖ ≤ M * ∑ i ∈ Finset.range (j + 2), f i *
      Real.sqrt (Q (j + 1 - i) y)) :
    let s := Real.sqrt t
    let Z := Real.sqrt (t ^ j * ∫ y, K y * Q (j + 1) y)
    let p₁ := L * (s * f 1)
    let p₂ := (if j = 1 then (1 : ℝ) else 0) * L * (t * f 2)
    t ^ (j + 1) * (∫ y, K y * inner ℝ (R y) (v y)) ≤
      (M * (s * f 0 * Z + p₁ + p₂)) *
        Real.sqrt (t ^ (j + 1) * ∫ y, K y * ‖v y‖ ^ 2) := by
  intro s Z p₁ p₂
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hsSq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hLower : 0 ≤ p₁ + p₂ := by
    dsimp only [p₁, p₂]
    have hχ : 0 ≤ (if j = 1 then (1 : ℝ) else 0) := by split <;> norm_num
    have := hf 1
    have := hf 2
    positivity
  let X (i : ℕ) (y : Torus2) := Real.sqrt (Q i y)
  have hnorm (y : Torus2) :
      ‖R y‖ ≤ (M * f 0) * X (j + 1) y + M * (p₁ + p₂) / s ^ (j + 1) := by
    have h := curvedWord_lower_bound (X := fun i => X i y) hj hs hM hf
      (hpoint y) (hzero y) (hRle y)
    simpa only [p₁, p₂, hsSq, X] using h
  have h := forcedWord_row_work_internal (q := X (j + 1)) hK hKn hv hR
    (Real.continuous_sqrt.comp (hQc _)) (mul_nonneg hM (hf 0)) (by positivity) hnorm hmass
  have hQ : (∫ y, K y * X (j + 1) y ^ 2) = ∫ y, K y * Q (j + 1) y := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (K y * ·) (Real.sq_sqrt (hQn _ y))
  rw [hQ] at h
  exact curvedWord_scale_work j hs hsSq h

private theorem curvedWord_residual
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal E}
    {j : ℕ} (hj : j ≤ 1) (w : List (Fin 2))
    (huc : ∀ v : List (Fin 2), Continuous (fun p : Icc a c × Torus2 =>
      covariantDerivativeWord (oneFormAct act) (B p.1) (u p.1) v p.2))
    {R : ℝ → Torus2 → OneFormVal E}
    (hRc : Continuous (fun p : Icc a c × Torus2 => R p.1 p.2))
    {L F : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hprev : heatRowWordEnergy (oneFormAct act) B u a b x j ≤ ENNReal.ofReal L)
    (hpoint : ∀ r ∈ Ioo a c, ∀ y, Real.sqrt (r - a) ^ j *
      Real.sqrt (covariantWordEnergy (oneFormAct act) (B r) (u r) j y) ≤ L)
    (hzero : ∀ r ∈ Ioo a c, ∀ y, Real.sqrt (covariantWordEnergy
      (oneFormAct act) (B r) (u r) 0 y) ≤ L)
    (f : ℕ → ℝ → ℝ) (hfc : ∀ i, Continuous (f i)) (hfn : ∀ i r, 0 ≤ f i r)
    (hRle : ∀ r ∈ Ioo a c, ∀ y, ‖R r y‖ ≤
      (16 * (‖act.toContinuousBilinearMap‖ +
        ‖(oneFormAct act).toContinuousBilinearMap‖)) *
      ∑ i ∈ Finset.range (j + 2), f i r *
        Real.sqrt (covariantWordEnergy (oneFormAct act) (B r) (u r) (j + 1 - i) y))
    (hf₀ : Real.sqrt (∫ r in a..c, (r - a) * f 0 r ^ 2) ≤ F)
    (hf₁ : (∫ r in a..c, Real.sqrt (r - a) * f 1 r) ≤ F)
    (hf₂ : j = 1 → (∫ r in a..c, (r - a) * f 2 r) ≤ F) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let v := fun r => covariantDerivativeWord (oneFormAct act) (B r) (u r) w
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc a c) ∧
      (∀ r ∈ Icc a c, 0 ≤ p r) ∧
      (∫ r in a..c, p r) ≤ (64 * (‖act.toContinuousBilinearMap‖ +
        ‖(oneFormAct act).toContinuousBilinearMap‖)) * F * L ∧
      ∀ r ∈ Ioo a c,
        (r - a) ^ (j + 1) * (∫ y, K r y *
          inner ℝ (R r y) (v r y)) ≤
        p r * Real.sqrt ((r - a) ^ (j + 1) * ∫ y, K r y * ‖v r y‖ ^ 2) := by
  intro K v
  let M := 16 * (‖act.toContinuousBilinearMap‖ + ‖(oneFormAct act).toContinuousBilinearMap‖)
  let Q (r : ℝ) := ∫ y, K r y * covariantWordEnergy (oneFormAct act) (B r) (u r) (j + 1) y
  let s (r : ℝ) := Real.sqrt (r - a)
  let Z (r : ℝ) := Real.sqrt ((r - a) ^ j * Q r)
  let χ : ℝ := if j = 1 then 1 else 0
  -- The top word uses the previous order's dissipation. The other terms use pointwise bounds.
  let p₀ (r : ℝ) := s r * f 0 r * Z r
  let p₁ (r : ℝ) := L * (s r * f 1 r)
  let p₂ (r : ℝ) := χ * L * ((r - a) * f 2 r)
  let p (r : ℝ) := M * (p₀ r + p₁ r + p₂ r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hχ : 0 ≤ χ := by dsimp [χ]; split <;> norm_num
  have hs : Continuous s := Real.continuous_sqrt.comp (continuous_sub_right _)
  have hK := continuous_torusLift_slab (f := K)
    (lateHeatRow_backwardWeight (a := a) hcb x).1.continuousOn
  have hEc (k : ℕ) : Continuous (fun z : Icc a c × Torus2 =>
      covariantWordEnergy (oneFormAct act) (B z.1) (u z.1) k z.2) :=
    backwardWord_continuous_list _ (fun w _ => (huc w).norm.pow 2)
  have hQc : ContinuousOn Q (Icc a c) := forcedWord_integral_continuousOn_internal (hK.mul (hEc _))
  have hZc : ContinuousOn Z (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn (((continuous_sub_right a).pow j).continuousOn.mul hQc)
  have hp₀c : ContinuousOn p₀ (Icc a c) := (hs.mul (hfc 0)).continuousOn.mul hZc
  have hp₁c : Continuous p₁ := (hs.mul (hfc 1)).const_mul _
  have hp₂c : Continuous p₂ := ((continuous_sub_right a).mul (hfc 2)).const_mul _
  have hp₀ : (∫ r in a..c, p₀ r) ≤ 2 * F * L := by
    have h := forcedWord_Cauchy_on_cutoff_internal hac (hs.mul (hfc 0)).continuousOn hZc
      (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (hfn 0 r)) (fun _ _ => Real.sqrt_nonneg _)
    have he₀ : (∫ r in a..c, (s r * f 0 r) ^ 2) = ∫ r in a..c, (r - a) * f 0 r ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hac.le] at hr
      simp only [s, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.1)]
    have he₁ : (∫ r in a..c, Z r ^ 2) = ∫ r in a..c, (r - a) ^ j * Q r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hac.le] at hr
      apply Real.sq_sqrt
      apply mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1) _)
      exact integral_nonneg fun y => mul_nonneg
        (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_lt hcb)) _).le
        (covariantWordEnergy_nonneg _ _ _ _ _)
    simp only [Pi.mul_apply] at h
    rw [he₀, he₁] at h
    exact h.trans ((mul_le_mul hf₀
      (forcedWord_cutoff_aggregate_internal (oneFormAct act) hac hcb x hj hL huc hprev)
      (Real.sqrt_nonneg _) hF).trans_eq (by ring))
  have hp₁ : (∫ r in a..c, p₁ r) ≤ F * L := by
    dsimp only [p₁]
    rw [intervalIntegral.integral_const_mul, mul_comm F]
    exact mul_le_mul_of_nonneg_left hf₁ hL
  have hp₂ : (∫ r in a..c, p₂ r) ≤ F * L := by
    dsimp only [p₂]
    rw [intervalIntegral.integral_const_mul]
    by_cases h : j = 1
    · simpa only [χ, h, ite_true, one_mul, mul_comm F L] using
        mul_le_mul_of_nonneg_left (hf₂ h) hL
    · simpa only [χ, h, ite_false, zero_mul] using mul_nonneg hF hL
  refine ⟨p, ((hp₀c.add hp₁c.continuousOn).add hp₂c.continuousOn).const_mul _,
    fun r hr => ?_, ?_, ?_⟩
  · exact mul_nonneg hM (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hfn 0 r)) (Real.sqrt_nonneg _))
      (mul_nonneg hL (mul_nonneg (Real.sqrt_nonneg _) (hfn 1 r))))
        (mul_nonneg (mul_nonneg hχ hL) (mul_nonneg (sub_nonneg.mpr hr.1) (hfn 2 r))))
  · dsimp only [p]
    have hp₀₁ : ContinuousOn (fun r => p₀ r + p₁ r) (Icc a c) :=
      hp₀c.add hp₁c.continuousOn
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hp₀₁.intervalIntegrable_of_Icc hac.le) (hp₂c.intervalIntegrable a c),
      intervalIntegral.integral_add
        (hp₀c.intervalIntegrable_of_Icc hac.le) (hp₁c.intervalIntegrable a c)]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp₀ hp₁) hp₂) hM).trans_eq
      (by dsimp [M]; ring)
  · intro r hr
    let z (y : Torus2) : Icc a c × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, y)
    have hz : Continuous z := continuous_const.prodMk continuous_id
    have hKn (y : Torus2) : 0 ≤ K r y :=
      (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans hcb)) _).le
    have hmass : ∫ y, K r y = 1 := by
      dsimp only [K]
      rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel (sub_pos.mpr (hr.2.trans hcb))]
    exact curvedWord_work_at (sub_pos.mpr hr.1) hj (hK.comp hz) hKn hmass
      ((huc w).comp hz) (hRc.comp hz) (fun k => (hEc k).comp hz)
      (fun _ _ => covariantWordEnergy_nonneg _ _ _ _ _)
      hL hM (fun i => hfn i r) (hpoint r hr) (hzero r hr) (hRle r hr)

/-- TeX L6070–6084 and L6095–6142. Use curved zeroth-order row energy,
the potential Leibniz expansion and the same single forcing derivative in the
flux at each induction step. Take the moving-row limit at the terminal point. -/
theorem eventually_exists_terminal_flatHeatRow_curvatureForced_covariantWord_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∀ᶠ C₀ : ℝ in atTop, ∀ k : ℕ, k ≤ 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → OneFormVal E},
        IsYMFlowOn S (Icc a b) B →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
          (Icc a b ×ˢ univ) →
        IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u →
        u a = 0 →
        let F := fun r => curvature S (B r)
        terminalForcedWordEstimate (oneFormAct act) B u G a b
          (ENNReal.ofReal C * gronwallFactor C₀ F a b * (1 + curvNorm S B F a b k ^ k)) k := by
  intro hact hskew
  filter_upwards [eventually_ge_atTop (2 * ‖act.toContinuousBilinearMap‖)] with C₀ hC₀
  have hC₀n : 0 ≤ C₀ := (by positivity : 0 ≤ 2 * ‖act.toContinuousBilinearMap‖).trans hC₀
  let act' := oneFormAct act
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, zero_lt_one, ?_⟩
    intro a b _ hab B u G hB hG hu h0
    dsimp only
    rw [pow_zero, ENNReal.ofReal_one, one_mul, one_add_one_eq_two, mul_comm _ (2 : ℝ≥0∞)]
    simpa only [ENNReal.ofReal_ofNat] using
      curvedWord_zero S act hskew hC₀ hab hB.1 hG.continuousOn hu h0
  | succ j ih =>
    intro hj
    have hj₁ : j ≤ 1 := by omega
    obtain ⟨Cj, hCj, hPrev⟩ := ih (by omega)
    let C := max Cj 2
    have hC : 0 < C := hCj.trans_le (le_max_left _ _)
    let P := ‖act.toContinuousBilinearMap‖ + ‖act'.toContinuousBilinearMap‖
    let M : ℝ := 2 + 128 * P
    have hM : 0 < M := by dsimp [M, P]; positivity
    refine ⟨8 * (4 * M * C + 3), by positivity, ?_⟩
    intro a b ha hab B u G hB hG hu h0
    let F := fun r => curvature S (B r)
    let A := curvNorm S B F a b (j + 1)
    let Gr := gronwallFactor C₀ F a b
    let N := terminalForcingNorm act' B G a b (j + 1)
    dsimp only
    intro x
    change _ ≤ ENNReal.ofReal (8 * (4 * M * C + 3)) * Gr * (1 + A ^ (j + 1)) * N ∧
      _ ≤ ENNReal.ofReal (8 * (4 * M * C + 3)) * Gr * (1 + A ^ (j + 1)) * N
    have hGr₁ := one_le_gronwallFactor hC₀n F a b
    by_cases hN : N = ⊤
    · rw [hN, ENNReal.mul_top (mul_ne_zero (mul_ne_zero
        (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
        (ne_of_gt (zero_lt_one.trans_le hGr₁))) (by positivity))]
      exact ⟨le_top, le_top⟩
    obtain ⟨hA, f, hfc, hfn, hfr, _, hF1, hF2⟩ :=
      difference_curvature_profile S hab hB.1 (j + 1)
    change A ≠ ⊤ at hA
    have hGr : Gr ≠ ⊤ := curvedWord_gronwall_ne_top S hab hB.1 C₀
    have hGrReal : 1 ≤ Gr.toReal := by simpa using ENNReal.toReal_mono hGr hGr₁
    let L := C * Gr.toReal * (1 + A.toReal ^ j) * N.toReal
    let T := M * (1 + A.toReal) * L + 3 * (Gr.toReal * N.toReal)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hLcast : ENNReal.ofReal L = ENNReal.ofReal C * Gr * (1 + A ^ j) * N := by
      dsimp only [L]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA,
        ENNReal.ofReal_toReal hGr, ENNReal.ofReal_toReal hN, ENNReal.ofReal_one]
    have hbudget {r : ℝ} (hr : r ≤ b) :
        ENNReal.ofReal Cj * gronwallFactor C₀ F a r * (1 + curvNorm S B F a r j ^ j) *
          terminalForcingNorm act' B G a r j ≤ ENNReal.ofReal L := by
      rw [hLcast]
      gcongr
      · exact le_max_left _ _
      · exact gronwallFactor_mono_interval hC₀n F le_rfl hr
      · exact (curvNorm_mono_interval S B F le_rfl hr j).trans
          (curvNorm_mono_k S B F a b (Nat.le_succ _))
      · exact terminalForcingNorm_mono_right_internal act' B G hr (Nat.le_succ _)
    have hEprev : heatRowWordEnergy act' B u a b x j ≤ ENNReal.ofReal L :=
      ((hPrev ha hab hB hG hu h0 x).1).trans (hbudget le_rfl)
    have hshort {r : ℝ} (hr : r ≤ b) :
        (Icc a r ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ) ∧
          IsYMFlowOn S (Icc a r) B ∧
          IsClassicalSolOn (fun t f y => covLapCurv S act (B t) f y + G t y) (Icc a r) u := by
      have hsub : Icc a r ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
        prod_mono (Icc_subset_Icc_right hr) subset_rfl
      have hIn : interior (Icc a r) ⊆ interior (Icc a b) :=
        interior_mono (Icc_subset_Icc_right hr)
      exact ⟨hsub, ⟨hB.1.mono hsub, fun t ht => hB.2 t (hIn ht)⟩,
        ⟨hu.1.mono hsub, fun t ht => hu.2 t (hIn ht)⟩⟩
    have hpoint (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
        Real.sqrt (r - a) ^ j * Real.sqrt (covariantWordEnergy act' (B r) (u r) j y) ≤ L := by
      obtain ⟨hsub, hBr, hur⟩ := hshort hr.2.le
      have hp := ((hPrev ha hr.1 hBr (hG.mono hsub) hur h0 y).2).trans (hbudget hr.2.le)
      apply le_trans (mul_le_mul_of_nonneg_left
        (forcedWord_sqrt_energy_le_sum_internal act' (B r) (u r) j y) (by positivity))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hr.1.le),
        show (1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) / 2 by ring]
      exact (ENNReal.ofReal_le_ofReal_iff hL).mp hp
    have hpoint₀ (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
        Real.sqrt (covariantWordEnergy act' (B r) (u r) 0 y) ≤ L := by
      obtain ⟨hsub, hBr, hur⟩ := hshort hr.2.le
      have hp := (curvedWord_zero S act hskew hC₀ hr.1 hBr.1
        (hG.continuousOn.mono hsub) hur h0 y).2
      have hle : ENNReal.ofReal 2 * gronwallFactor C₀ F a r *
          terminalForcingNorm act' B G a r 0 ≤ ENNReal.ofReal L := by
        rw [hLcast]
        calc
          _ ≤ ENNReal.ofReal C * Gr * terminalForcingNorm act' B G a r 0 := by
            gcongr
            · exact le_max_right _ _
            · exact gronwallFactor_mono_interval hC₀n F le_rfl hr.2.le
          _ = ENNReal.ofReal C * Gr * 1 * terminalForcingNorm act' B G a r 0 := by rw [mul_one]
          _ ≤ ENNReal.ofReal C * Gr * (1 + A ^ j) * N :=
            mul_le_mul' (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le)
              (terminalForcingNorm_mono_right_internal act' B G hr.2.le (Nat.zero_le _))
      have hp' := (ENNReal.ofReal_le_ofReal_iff hL).mp (hp.trans hle)
      refine (forcedWord_sqrt_energy_le_sum_internal act' (B r) (u r) 0 y).trans ?_
      simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] using hp'
    have hrate (i : ℕ) (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) :
        scalarWordCurvatureRate S act (B r) i y ≤ 4 * ‖act.toContinuousBilinearMap‖ * f i r :=
      (scalarWordCurvatureRate_le_twoFormNorm_sum S act B i r y).trans
        (mul_le_mul_of_nonneg_left (hfr i r hr y) (by positivity))
    have hRrate (a' : 𝔤 →ₗ[ℝ] OneFormVal E →ₗ[ℝ] OneFormVal E) (i : ℕ)
        (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) :
        scalarWordCurvatureRate S a' (B r) i y ≤ 4 * ‖a'.toContinuousBilinearMap‖ * f i r :=
      (scalarWordCurvatureRate_le_twoFormNorm_sum S a' B i r y).trans
        (mul_le_mul_of_nonneg_left (hfr i r hr y) (by positivity))
    have hU (w : List (Fin 2)) :=
      contDiffOn_covariantDerivativeWord act' hab hB.1 hu.1 w
    have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords (j + 1)) :
        let v := fun r => covariantDerivativeWord act' (B r) (u r) w
        ((essSup (fun r => (ENNReal.ofReal ((r - a) ^ (j + 1)) * heatRowSliceSq b x v r) ^
          (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) +
          (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ (j + 1)) * ∑ l : Fin 2,
            heatRowSliceSq b x (fun s => covD act' (B s) l (v s)) r) ^ (1 / 2 : ℝ))
          ≤ ENNReal.ofReal (2 * T)) ∧
          ENNReal.ofReal ((b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) * ‖v b x‖) ≤ ENNReal.ofReal T := by
      have hlen := mem_covariantDerivativeWords_iff.mp hw
      cases w with
      | nil => simp at hlen
      | cons i w =>
        have hw' : w ∈ covariantDerivativeWords j :=
          mem_covariantDerivativeWords_iff.mpr (by simpa using hlen)
        let v := fun r => covariantDerivativeWord act' (B r) (u r) (i :: w)
        let H := fun r => covariantDerivativeWord act' (B r) (G r) w
        let R := fun r y => scalarHeatWordForcing S act' (B r) (u r) (i :: w) y +
          covariantDerivativeWord act' (B r)
            (fun z => curvatureHeatPotential S act (B r) z (u r z)) (i :: w) y
        have ⟨hR, hv⟩ := curvedWord_divergence S act hact hab hB hG hu i w
        have hH := contDiffOn_covariantDerivativeWord act' hab hB.1 hG w
        obtain ⟨g, hgc, hgn, hg, hbg⟩ := exists_terminalForcingNorm_word_profile_internal
          act' hab (Nat.lt_succ_self j) hw' (continuous_torusLift_slab (f := H) hH.continuousOn)
        have hcut (c : ℝ) (hc : c ∈ Ioo a b) :
            Real.sqrt ((c - a) ^ (j + 1) *
              ∫ y, torusHeatKernel (b - c) (x - y) * ‖v c y‖ ^ 2) ≤ T ∧
            Real.sqrt (∫ r in a..c, (r - a) ^ (j + 1) * ∫ y, torusHeatKernel (b - r) (x - y) *
                ∑ l : Fin 2, ‖covD act' (B r) l (v r) y‖ ^ 2) ≤ T := by
          have hsub : Icc a c ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
            prod_mono (Icc_subset_Icc_right hc.2.le) subset_rfl
          have huc (w : List (Fin 2)) :=
            continuous_torusLift_slab (f := fun r => covariantDerivativeWord act' (B r) (u r) w)
              ((hU w).continuousOn.mono hsub)
          have hRc := continuous_torusLift_slab (f := R) (hR.mono hsub)
          have hvc : IsClassicalSolOn (fun r f y => covLap act' (B r) f y + R r y +
              ∑ l, covD act' (B r) l (if l = i then H r else 0) y) (Icc a c) v :=
            ⟨hv.1.mono hsub, fun t ht => hv.2 t (interior_mono (Icc_subset_Icc_right hc.2.le) ht)⟩
          have hQ :=
            (ofReal_sqrt_cutoff_dissipation_le_internal act' hc.1 hc.2 x hw' i (huc _)).trans hEprev
          have hF2c : Real.sqrt (∫ r in a..c, (r - a) * f 0 r ^ 2) ≤ A.toReal :=
            (Real.sqrt_le_sqrt (difference_prefix_le_internal hc.1.le hc.2.le
              (((continuous_sub_right a).mul ((hfc 0).pow 2)).continuousOn)
              (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)))).trans hF2
          have hF1c : (∫ r in a..c, Real.sqrt (r - a) * f 1 r) ≤ A.toReal := by
            refine (difference_prefix_le_internal hc.1.le hc.2.le
              (f := fun r => Real.sqrt (r - a) * f 1 r)
              (((Real.continuous_sqrt.comp (continuous_sub_right a)).mul (hfc 1)).continuousOn)
              (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (hfn 1 r))).trans ?_
            exact (by simpa only [pow_one] using hF1 1 (Nat.succ_le_succ (Nat.zero_le _)))
          have hF2' (hj : j = 1) : (∫ r in a..c, (r - a) * f 2 r) ≤ A.toReal := by
            refine (difference_prefix_le_internal hc.1.le hc.2.le
              (((continuous_sub_right a).mul (hfc 2)).continuousOn)
              (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hfn 2 r))).trans ?_
            have hs := hF1 2 (by omega)
            refine le_trans ?_ hs
            apply le_of_eq
            apply intervalIntegral.integral_congr
            intro r hr
            rw [uIcc_of_le hab.le] at hr
            change (r - a) * f 2 r = Real.sqrt (r - a) ^ 2 * f 2 r
            rw [Real.sq_sqrt (sub_nonneg.mpr hr.1)]
          have hRle (r : ℝ) (hr : r ∈ Ioo a c) (y : Torus2) :
              ‖R r y‖ ≤ (16 * P) * ∑ l ∈ Finset.range (j + 2), f l r *
                Real.sqrt (covariantWordEnergy act' (B r) (u r) (j + 1 - l) y) := by
            have hr' : r ∈ Icc a b := ⟨hr.1.le, (hr.2.trans hc.2).le⟩
            exact curvedWord_residual_norm S act hact
              (contDiff_torusLift_slice (f := B) hB.1 hr')
              (contDiff_torusLift_slice (f := u) hu.1 hr') y (i :: w) hlen hj
              (fun l => f l r) (fun l => hfn l r)
              (fun l => hrate l r hr' y) (fun l => hRrate act' l r hr' y)
          obtain ⟨p, hpc, hpn, hpB, hwork⟩ := curvedWord_residual act hc.1 hc.2 x hj₁
            (i :: w) huc hRc hL ENNReal.toReal_nonneg hEprev
            (fun r hr => hpoint r ⟨hr.1, hr.2.trans hc.2⟩)
            (fun r hr => hpoint₀ r ⟨hr.1, hr.2.trans hc.2⟩)
            f hfc hfn hRle hF2c hF1c hF2'
          have hcut := forcedWord_cutoff_internal act' (oneFormAct_skew act hskew) hc.1 hc.2 x j i
            ((hB.1.of_le (by simp)).mono hsub) (hR.mono hsub)
            ((hH.of_le (by simp)).mono hsub) hvc hgc.continuousOn hpc (fun r _ => hgn r) hpn
            (fun r hr => hg r ⟨hr.1, hr.2.trans hc.2.le⟩) hL ENNReal.toReal_nonneg (by positivity)
            ((ENNReal.ofReal_le_iff_le_toReal hN).mp (hbg c hc).1)
            ((ENNReal.ofReal_le_iff_le_toReal hN).mp (hbg c hc).2) hpB
            ((ENNReal.ofReal_le_ofReal_iff hL).mp hQ) hwork
          have hcoeff : Real.sqrt (j + 1 : ℝ) ≤ 2 := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨by norm_num, ?_⟩
            have : (j : ℝ) ≤ 1 := by exact_mod_cast hj₁
            linarith
          have hm : 0 ≤ P := by dsimp [P]; positivity
          have hNGr : N.toReal ≤ Gr.toReal * N.toReal := le_mul_of_one_le_left
            ENNReal.toReal_nonneg hGrReal
          have ht : Real.sqrt (j + 1 : ℝ) * L + 3 * N.toReal +
              2 * ((64 * P) * A.toReal * L) ≤ T := by
            have h₁ := mul_le_mul_of_nonneg_right hcoeff hL
            have h₂ : 2 + 2 * (64 * P) * A.toReal ≤
                M * (1 + A.toReal) := by
              dsimp only [M]
              have ha : 0 ≤ A.toReal := ENNReal.toReal_nonneg
              nlinarith only [hm, ha, mul_nonneg hm ha]
            have h₃ := mul_le_mul_of_nonneg_right h₂ hL
            dsimp only [T]
            linarith only [h₁, h₃, hNGr]
          exact ⟨hcut.1.trans ht, hcut.2.trans ht⟩
        exact forcedWord_word_bounds_internal act' hab x (j + 1)
          (continuous_torusLift_slab (f := v) (hU _).continuousOn)
          (fun l => continuous_torusLift_slab
            (f := fun r => covariantDerivativeWord act' (B r) (u r) (l :: i :: w))
            (hU _).continuousOn) hT (fun c hc => (hcut c hc).1) (fun c hc => (hcut c hc).2)
    have hcount : (covariantDerivativeWords (j + 1)).length ≤ 4 := by
      rw [forcedWord_count_internal]
      interval_cases j <;> decide
    have hsum {f : List (Fin 2) → ℝ≥0∞} (hf : ∀ w ∈ covariantDerivativeWords (j + 1),
        f w ≤ ENNReal.ofReal (2 * T)) : ((covariantDerivativeWords (j + 1)).map f).sum ≤
          ENNReal.ofReal (8 * T) := by
      refine (List.sum_le_sum hf).trans ?_
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hc : ((covariantDerivativeWords (j + 1)).length : ℝ) ≤ 4 := by exact_mod_cast hcount
      nlinarith [mul_le_mul_of_nonneg_right hc hT]
    have hFin : ENNReal.ofReal (8 * T) ≤
        ENNReal.ofReal (8 * (4 * M * C + 3)) * Gr * (1 + A ^ (j + 1)) * N := by
      have hF : 0 ≤ A.toReal := ENNReal.toReal_nonneg
      have hpoly : (1 + A.toReal) * (1 + A.toReal ^ j) ≤ 4 * (1 + A.toReal ^ (j + 1)) := by
        interval_cases j
        · simp only [pow_zero, zero_add, pow_one]; linarith
        · norm_num; nlinarith [sq_nonneg (A.toReal - 1)]
      have hmain : T ≤ (4 * M * C + 3) * Gr.toReal *
          (1 + A.toReal ^ (j + 1)) * N.toReal := by
        have hprod := mul_le_mul_of_nonneg_right hpoly
          (show 0 ≤ M * C * Gr.toReal * N.toReal by positivity)
        have hs : 3 * (Gr.toReal * N.toReal) ≤
            3 * Gr.toReal * (1 + A.toReal ^ (j + 1)) * N.toReal := by
          nlinarith only [mul_nonneg (pow_nonneg hF (j + 1))
            (show 0 ≤ Gr.toReal * N.toReal by positivity)]
        dsimp only [T, L]
        linarith only [hprod, hs]
      rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hGr, ← ENNReal.ofReal_toReal hA,
        ← ENNReal.ofReal_pow hF,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hmain]
    constructor
    · exact (hsum (fun w hw => (hword w hw).1)).trans hFin
    · refine (le_trans ?_ hFin)
      let W := covariantDerivativeWords (j + 1)
      let q (w : List (Fin 2)) := (b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) *
        ‖covariantDerivativeWord act' (B b) (u b) w x‖
      have hq : ∀ w, 0 ≤ q w := fun _ => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
        (norm_nonneg _)
      have hmap (W' : List (List (Fin 2))) :
          ENNReal.ofReal ((W'.map q).sum) = (W'.map fun w => ENNReal.ofReal (q w)).sum := by
        induction W' with
        | nil => simp
        | cons w W' ih =>
          have hqn : 0 ≤ (W'.map q).sum := List.sum_nonneg (fun z hz => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
            exact hq v)
          simp only [List.map_cons, List.sum_cons]
          rw [ENNReal.ofReal_add (hq w) hqn, ih]
      change ENNReal.ofReal ((b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) *
        (W.map fun w => ‖covariantDerivativeWord act' (B b) (u b) w x‖).sum) ≤ _
      rw [← List.sum_map_mul_left]
      change ENNReal.ofReal ((W.map q).sum) ≤ _
      rw [hmap]
      exact hsum (fun w hw => ((hword w hw).2).trans (ENNReal.ofReal_le_ofReal (by linarith)))

end YangMillsGlobal.Proofs

end
