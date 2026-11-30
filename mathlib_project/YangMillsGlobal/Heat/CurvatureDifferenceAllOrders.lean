/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureDifferencePairEnergy
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantKernelGradients
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.OneFormComponentKernel
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# All-order curvature kernel difference for curvature norm at most one

TeX L4600–4646. The signed Duhamel bound controls the kernel difference at the midpoint.
The scaled pair energy controls every terminal spatial word from that midpoint slice.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem curvatureDifference_integral_sup_le {W : Type*} [NormedAddCommGroup W]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (P : ℝ → Torus2 → W) {K s a b t : ℝ} (hK : 0 ≤ K)
    (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (k : ℕ)
    (hM : curvNorm S B (fun r => curvature S (B r)) s t k ≠ ⊤)
    (hP : ∀ r z, ‖P r z‖ ≤ K * ‖curvature S (B r) z 0 1‖) :
    (∫ r in a..b, ⨆ z : Torus2, ‖P r z‖) ≤
      K * (curvNorm S B (fun r => curvature S (B r)) s t k).toReal := by
  let F (r : ℝ) := curvature S (B r)
  let M := curvNorm S B F s t k
  have hNorm : twoFormL1LinfNorm F a b ≤ M :=
    (twoFormL1LinfNorm_mono hsa hbt).trans (twoFormL1LinfNorm_le_curvNorm S B F s t k)
  have hInt : ENNReal.ofReal (∫ r in a..b, ⨆ z : Torus2, ‖P r z‖) ≤
      ENNReal.ofReal K * twoFormL1LinfNorm F a b := by
    refine (ofReal_intervalIntegral_le_lintegral hab
      (fun r _ => Real.iSup_nonneg fun z : Torus2 => norm_nonneg (P r z))).trans ?_
    rw [twoFormL1LinfNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun r => (ofReal_iSup_le_iSup_ofReal _).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_mono fun z => ?_
    rw [show twoFormNorm (F r z) = ‖curvature S (B r) z 0 1‖ from
      twoFormNorm_curvature_eq_norm S (B r) z, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hP r z)
  have hMul := hInt.trans (mul_le_mul' le_rfl hNorm)
  have hReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)).mp hMul
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, M] using hReal

private theorem curvatureDifference_pair_convolution_le
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d e D J : ℝ}
    (hd : 0 < d) (he : 0 < e)
    {u p : Torus2 → W} (hu : Continuous u) (hp : Continuous p) {scl A : ℝ} (hcl : 0 ≤ scl)
    (x y : Torus2)
    (hU : ∀ z, ‖u z‖ ≤ Real.exp J * torusHeatKernel d (z - y) * A)
    (hP : ∀ z, ‖scl • p z‖ ≤ Real.exp J * torusHeatKernel d (z - y) * A)
    (hSup : ∀ z, torusHeatKernel d z ≤ D) :
    (∫ z, torusHeatKernel e (x - z) * (‖u z‖ ^ 2 + scl ^ 2 * ‖p z‖ ^ 2)) ≤
      2 * ((Real.exp J) ^ 2 * D * A ^ 2 * torusHeatKernel (d + e) (x - y)) := by
  let f (z : Torus2) := torusHeatKernel e (x - z)
  have hf : Continuous f :=
    (continuous_torusHeatKernel he).comp (continuous_const.sub continuous_id)
  have hpc : Continuous (fun z => scl • p z) := hp.const_smul scl
  have hiU : Integrable (fun z => f z * ‖u z‖ ^ 2) :=
    (hf.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiP : Integrable (fun z => f z * ‖scl • p z‖ ^ 2) :=
    (hf.mul (hpc.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = (∫ z, f z * ‖u z‖ ^ 2) + ∫ z, f z * ‖scl • p z‖ ^ 2 := by
      rw [← integral_add hiU hiP]
      congr 1
      funext z
      rw [norm_smul, Real.norm_of_nonneg hcl, mul_pow, mul_add]
    _ ≤ ((Real.exp J) ^ 2 * D * A ^ 2 * torusHeatKernel (d + e) (x - y)) +
        ((Real.exp J) ^ 2 * D * A ^ 2 * torusHeatKernel (d + e) (x - y)) :=
      add_le_add (terminalWord_convolution_sq_le hd he hu x y hU hSup)
        (terminalWord_convolution_sq_le hd he hpc x y hP hSup)
    _ = _ := (two_mul _).symm

/-- Internal (B3). TeX L4350–4359, L4600–4645, case `𝓕_{[s,t],k} ≤ 1` (the source's second case,
L4643–4645). Internal case lemma; never reported as the source result. -/
theorem exists_eventually_norm_curvatureKernelDifference_word_le_gaussian_of_le_one
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernel (oneFormAct act) T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
        curvNorm S B (fun r => curvature S (B r)) s t k ≤ 1 →
        ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
            (fun z => q s y t z - p s y t z) w x‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) s t *
            curvNorm S B (fun r => curvature S (B r)) s t k *
            ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
              Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let L := 1 + 4 * ‖act.toContinuousBilinearMap‖
  have hL : 0 < L := by dsimp [L]; positivity
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL₂ : 2 * ‖act.toContinuousBilinearMap‖ ≤ L := by
    dsimp [L]
    linarith [norm_nonneg act.toContinuousBilinearMap]
  have hL₄ : 4 * ‖act.toContinuousBilinearMap‖ ≤ L := by dsimp [L]; linarith
  refine ⟨1 / 16, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * ‖act.toContinuousBilinearMap‖)] with C₀ hC₀
  have hC₀₀ : 0 ≤ C₀ := (by positivity : 0 ≤ 2 * ‖act.toContinuousBilinearMap‖).trans hC₀
  refine ⟨hC₀₀, fun k => ?_⟩
  obtain ⟨C₂, hC₂, hPair⟩ := exists_pairWordEnergy_curvatureDifference_le_flat S act hLie hSkew k
  let P := C₂ * (1 + L) ^ (2 * k) * Real.exp (C₂ * L)
  have hP : 0 < P := by dsimp [P]; positivity
  let C := Real.sqrt (P * (4 * D ^ 2) * L ^ 2 * (2 : ℝ) ^ k)
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨C, hC, ?_⟩
  intro T s t B hB q hq p hp hs hst ht hlag y x w hw hM₁
  let a := (s + t) / 2
  let d := t - s
  let F (r : ℝ) := curvature S (B r)
  let M := curvNorm S B F s t k
  let m := M.toReal
  let J := ∫ r in s..a, curvatureKernelPotentialSup S act B r
  let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
  let N := scalarTerminalWordCurvatureControl S act B s t (k + 1)
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  let G := Q / Real.sqrt d ^ (k + 2)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm₁ : m ≤ 1 := by simpa [m] using ENNReal.toReal_mono ENNReal.one_ne_top hM₁
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM₁
  have hd : 0 < d := sub_pos.mpr hst
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hds : a - s = d / 2 := by dsimp [a, d]; ring
  have hdt : t - a = d / 2 := by dsimp [a, d]; ring
  have hsum : a - s + (t - a) = d := by dsimp [d]; ring
  have he : 0 < a - s := sub_pos.mpr hsa
  have hf : 0 < t - a := sub_pos.mpr hat
  have hG : 0 ≤ G := by dsimp [G, Q]; positivity
  have hJ₀ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall hsa.le
    (fun _ => Real.iSup_nonneg fun _ => ContinuousLinearMap.opNorm_nonneg _)
  have hJ : J ≤ L * m := (curvatureDifference_integral_sup_le S B
    (fun r z => curvatureHeatPotential S act (B r) z) (by positivity : 0 ≤ 2 *
      ‖act.toContinuousBilinearMap‖) le_rfl hsa.le hat.le k hM
    (fun r z => norm_curvatureHeatPotential_le_component S act (B r) z)).trans
      (mul_le_mul_of_nonneg_right hL₂ hm)
  have hI : I ≤ L * m := (curvatureDifference_integral_sup_le S B
    (fun r z => scalarWordCurvatureRate S act (B r) 0 z) (by positivity : 0 ≤ 4 *
      ‖act.toContinuousBilinearMap‖) hsa.le hat.le le_rfl k hM (fun r z => by
      simp only [scalarWordCurvatureRate, covariantWordEnergy, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        covariantDerivativeWord, Real.sqrt_sq_eq_abs, abs_norm]
      rw [Real.norm_of_nonneg (by positivity)])).trans (mul_le_mul_of_nonneg_right hL₄ hm)
  have hN₀ : 0 ≤ N :=
    (exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht (k + 1)).1
  have hN : N ≤ L * m := by
    have h := ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
      S act hB hs hst ht (k + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)).mp h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hL₄ hm)
  have hJGr : ENNReal.ofReal (Real.exp J) ≤ gronwallFactor C₀ F s t := by
    have h := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B
      (c := 1) (by norm_num) hsa.le
    rw [one_mul, one_mul] at h
    exact h.trans ((gronwallFactor_mono_const hC₀ F s a).trans
      (gronwallFactor_mono_interval hC₀₀ F le_rfl hat.le))
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × (Fin 2 → ℝ) => B r.1 (torusProj r.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (prod_mono (fun _ hr => ⟨(hs.trans hsa).trans_le hr.1, hr.2⟩) subset_rfl)
  obtain ⟨p₀, hp₀⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction act hSkew hB.1).1
  have hMidDiff (z : Torus2) :
      ‖q s y a z - p s y a z‖ ≤ J * Real.exp J * torusHeatKernel (a - s) (z - y) := by
    rw [eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct act hSkew hB.1 hp₀ hp
      hs hsa (hat.le.trans ht) y z]
    exact norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le S act hSkew hs hsa
      (hat.le.trans ht) hB hp₀ hq y z
  have hMidFlat (z : Torus2) : ‖p s y a z‖ ≤ torusHeatKernel (a - s) (z - y) :=
    norm_isCovHeatKernel_le_torusHeatKernel_of_skew (oneFormAct act) (oneFormAct_skew act hSkew)
      hp hs hsa (hat.le.trans ht)
      (fun r hr => (contDiff_torusLift_slice (f := B) hB.1
        ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩).of_le (by simp)) y z
  have hSup (z : Torus2) : torusHeatKernel (a - s) z ≤ 2 * D / d := calc
    _ ≤ D * Real.exp (-‖z‖ ^ 2 / (8 * (a - s))) / (a - s) := hFlat he (by linarith) z
    _ ≤ D / (a - s) := by
      have hExp : Real.exp (-‖z‖ ^ 2 / (8 * (a - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hD.le hExp) he.le
    _ = _ := by rw [hds]; field_simp
  have hGauss : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [show Q ^ 2 = _ from terminalWord_gaussian_sq hd x y]
    exact hFlat hd hlag (x - y)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hSlices {K : OperatorKernel (OneFormVal E)} (hK : IsPositiveGapSmooth K T) :
      ContDiff ℝ (⊤ : ℕ∞) (K s y t ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hK.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  have hNorm : ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
      (fun z => q s y t z - p s y t z) w x‖ ≤ C * Real.exp J * m * G := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [covariantDerivativeKernelWord_apply_of_contDiff _ hA
      ((hSlices hq.1).sub (hSlices hp.1))]
    let pv (r : ℝ) (z : Torus2) := p s y r z v
    let qv (r : ℝ) (z : Torus2) := q s y r z v
    let u (r : ℝ) (z : Torus2) := qv r z - pv r z
    let U := ‖covariantDerivativeWord (oneFormAct act) (B t) (u t) w x‖
    change U ≤ (C * Real.exp J * m * G) * ‖v‖
    have hpv : IsClassicalSolOn (fun r => covLap (oneFormAct act) (B r)) (Icc a t) pv :=
      isClassicalSolOn_isCovHeatKernel_column (oneFormAct act) (oneFormAct_skew act hSkew)
        hs hsa hat ht hBa hp y v
    have hqv : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) qv :=
      isClassicalSolOn_isCovHeatKernelCurv_column S act hSkew hs hsa hat ht hBa hq y v
    have hpvC : Continuous (pv a) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := pv) hpv.1 (left_mem_Icc.mpr hat.le)).continuous
    have hqvC : Continuous (qv a) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := qv) hqv.1 (left_mem_Icc.mpr hat.le)).continuous
    have hScaled (scl : ℝ) (hcl : 0 < scl) (hcl₁ : scl ≤ 1) (hmcl : m ≤ scl) :
        U ≤ (C * Real.exp J * scl * G) * ‖v‖ := by
      let A := L * scl * ‖v‖
      have hA₀ : 0 ≤ A := by dsimp [A]; positivity
      have hU (z : Torus2) : ‖u a z‖ ≤ Real.exp J * torusHeatKernel (a - s) (z - y) * A := by
        have hJcl := hJ.trans (mul_le_mul_of_nonneg_left hmcl hL.le)
        calc
          _ ≤ ‖q s y a z - p s y a z‖ * ‖v‖ := (q s y a z - p s y a z).le_opNorm v
          _ ≤ (L * scl * Real.exp J * torusHeatKernel (a - s) (z - y)) * ‖v‖ := by
            have := (torusHeatKernel_pos he (z - y)).le
            exact mul_le_mul_of_nonneg_right ((hMidDiff z).trans (by gcongr)) (norm_nonneg _)
          _ = _ := by dsimp only [A]; ring
      have hV (z : Torus2) : ‖scl • pv a z‖ ≤
          Real.exp J * torusHeatKernel (a - s) (z - y) * A := by
        have hv := ((p s y a z).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hMidFlat z) (norm_nonneg _))
        have hExp : 1 ≤ Real.exp J := Real.one_le_exp hJ₀
        have hHeat := (torusHeatKernel_pos he (z - y)).le
        calc
          _ ≤ scl * (torusHeatKernel (a - s) (z - y) * ‖v‖) := by
            rw [norm_smul, Real.norm_of_nonneg hcl.le]
            exact mul_le_mul_of_nonneg_left hv hcl.le
          _ = 1 * torusHeatKernel (a - s) (z - y) * (1 * scl * ‖v‖) := by ring
          _ ≤ _ := by dsimp only [A]; gcongr
      let H := ∫ z, torusHeatKernel (t - a) (x - z) *
        (‖u a z‖ ^ 2 + scl ^ 2 * ‖pv a z‖ ^ 2)
      have hH₀ : 0 ≤ H := integral_nonneg fun z =>
        mul_nonneg (torusHeatKernel_pos hf _).le
          (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      have hH : H ≤ 2 * ((Real.exp J) ^ 2 * (2 * D / d) * A ^ 2 * (D * Q ^ 2 / d)) := by
        have h := curvatureDifference_pair_convolution_le he hf
          (hqvC.sub hpvC) hpvC hcl.le x y hU hV hSup
        rw [hsum] at h
        exact h.trans (by gcongr)
      have hNcl : N / scl ≤ L := (div_le_iff₀ hcl).mpr
        (hN.trans (mul_le_mul_of_nonneg_left hmcl hL.le))
      have hIcl : C₂ * I / scl ≤ C₂ * L := (div_le_iff₀ hcl).mpr (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hI.trans (mul_le_mul_of_nonneg_left hmcl hL.le)) hC₂.le)
      have hCoef : C₂ * (1 + N / scl) ^ (2 * k) * Real.exp (C₂ * I / scl) ≤ P := by
        dsimp only [P]
        gcongr
      have hWord := norm_sq_covariantDerivativeWord_le_energy (oneFormAct act) (B t) (u t) x w
      rw [hw] at hWord
      have hE : (t - a) ^ k * U ^ 2 ≤ P * H := calc
        _ ≤ (t - a) ^ k *
            (covariantWordEnergy (oneFormAct act) (B t) (u t) k x +
              scl ^ 2 * covariantWordEnergy (oneFormAct act) (B t) (pv t) k x) := by
          refine mul_le_mul_of_nonneg_left (hWord.trans (le_add_of_nonneg_right ?_))
            (pow_nonneg hf.le _)
          exact mul_nonneg (sq_nonneg _) (covariantWordEnergy_nonneg _ _ _ _ _)
        _ ≤ C₂ * (1 + N / scl) ^ (2 * k) * Real.exp (C₂ * I / scl) * H :=
          hPair hs hsa hat ht hB hpv hqv hcl hcl₁ x
        _ ≤ _ := mul_le_mul_of_nonneg_right hCoef hH₀
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      apply le_of_mul_le_mul_left _ (pow_pos hf k)
      refine (hE.trans (mul_le_mul_of_nonneg_left hH hP.le)).trans_eq ?_
      have hCsq : C ^ 2 = P * (4 * D ^ 2) * L ^ 2 * (2 : ℝ) ^ k :=
        Real.sq_sqrt (by positivity)
      have hRoot : (Real.sqrt d ^ (k + 2)) ^ 2 = d ^ (k + 2) := by
        rw [← pow_mul, Nat.mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt hd.le]
      rw [hdt]
      dsimp only [G, A]
      simp only [mul_pow, div_pow, hCsq, hRoot, pow_add d k 2]
      field_simp [hd.ne']
      ring
    rcases hm.eq_or_lt with hm₀ | hmpos
    · have hCont : Continuous (fun scl : ℝ => (C * Real.exp J * scl * G) * ‖v‖) := by
        fun_prop
      have hLim : Tendsto (fun scl : ℝ => (C * Real.exp J * scl * G) * ‖v‖)
          (𝓝[>] 0) (𝓝 ((C * Real.exp J * m * G) * ‖v‖)) := by
        rw [← hm₀]
        exact hCont.continuousAt.continuousWithinAt
      have hNear : ∀ᶠ scl in 𝓝[>] (0 : ℝ), scl ∈ Ioc (0 : ℝ) 1 :=
        Ioc_mem_nhdsGT (by norm_num)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim
        (hNear.mono fun scl hcl => hScaled scl hcl.1 hcl.2 (hm₀ ▸ hcl.1.le))
    · exact hScaled m hmpos hm₁ le_rfl
  have hGexpr : G = (t - s) ^ (-((k : ℝ) + 2) / 2) *
      Real.exp (-((1 / 16 : ℝ) * dist x y ^ 2 / (t - s))) := by
    have hpw : -((k : ℝ) + 2) / 2 = -((1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    have harg : -((1 / 16 : ℝ) * dist x y ^ 2 / d) = -(dist x y) ^ 2 / (16 * d) := by ring_nf
    change Real.exp _ / Real.sqrt d ^ (k + 2) = d ^ (-((k : ℝ) + 2) / 2) * Real.exp _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le, hpw, Real.rpow_neg hd.le, harg,
      div_eq_mul_inv, mul_comm]
  rw [← hGexpr]
  calc
    _ ≤ ENNReal.ofReal (C * Real.exp J * m * G) := ENNReal.ofReal_le_ofReal hNorm
    _ = ENNReal.ofReal C * ENNReal.ofReal (Real.exp J) * M * ENNReal.ofReal G := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp J * m),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp J), ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_toReal hM]
    _ ≤ _ := by gcongr

end YangMillsGlobal.Proofs

end
