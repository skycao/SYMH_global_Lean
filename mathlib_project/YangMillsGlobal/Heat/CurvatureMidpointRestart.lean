/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CurvatureHeatEvolution
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Curvature smoothing from a positive restart time -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Terminal curvature derivatives are bounded by applying the differentiated adjoint
heat kernel to the earlier curvature slice (TeX L4458–4465). -/
theorem exists_sqrt_pow_mul_norm_covariantDerivativeWord_curvature_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {s t T : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
        Real.sqrt (t - s) ^ k * ‖covariantDerivativeWord S.bracket (B t)
            (fun z => curvature S (B t) z 0 1) w x‖ ≤
          C * (1 + scalarTerminalWordCurvatureControl S S.bracket B s t k ^ k) *
            ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖ := by
  obtain ⟨C, hC, hKernel⟩ :=
    Proofs.exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian
      (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n) k
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  intro S s t T B hB hs hst ht hlag w hw x
  have hBt : IsYMFlowOn S (Ioc 0 t) B :=
    ⟨hB.1.mono (prod_mono (Ioc_subset_Ioc_right ht) Subset.rfl),
      fun r hr z => hB.2 r (interior_mono (Ioc_subset_Ioc_right ht) hr) z⟩
  obtain ⟨p, hp, hRep⟩ := exists_isCovHeatKernel_bracket_curvature_eq_integral S hs hst hBt
  let Fs : Torus2 → 𝔤 := fun y => curvature S (B s) y 0 1
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice hB.1 ⟨hs.trans hst, ht⟩
  have hSub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hFs : ContDiff ℝ (⊤ : ℕ∞) (Fs ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r z => curvature S (B r) z 0 1)
      (contDiffOn_curvature S hst (m := (⊤ : ℕ∞)) (hB.1.mono (prod_mono hSub Subset.rfl)))
      (left_mem_Icc.mpr hst.le)
  have hLift : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (s, q.1, t, q.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hK₂ : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj q.1) t (torusProj q.2)) :=
    hp.1.comp_contDiff hLift (fun _ => ⟨hs, hst, le_rfl⟩)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj q.1) t (torusProj q.2) (Fs (torusProj q.1))) :=
    hK₂.clm_apply (hFs.comp contDiff_fst)
  have hWord : covariantDerivativeWord S.bracket (B t)
      (fun z => curvature S (B t) z 0 1) w x =
      ∫ y, covariantDerivativeKernelWord S.bracket (B t) (p s y t) w x (Fs y) := by
    rw [show (fun z => curvature S (B t) z 0 1) = (fun z => ∫ y, p s y t z (Fs y))
      from funext (hRep t ⟨hst, le_rfl⟩)]
    rw [covariantDerivativeWord_integral_of_joint_contDiff S.bracket hA hF w x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have hKy : ContDiff ℝ (⊤ : ℕ∞) (p s (torusProj η) t ∘ torusProj) :=
      hK₂.comp (contDiff_const.prodMk contDiff_id)
    exact (Proofs.covariantDerivativeKernelWord_apply_of_contDiff S.bracket hA hKy w x
      (Fs (torusProj η))).symm
  let g : C(Torus2, 𝔤) := ⟨Fs, continuous_of_continuous_comp_torusProj hFs.continuous⟩
  let d := t - s
  let N := scalarTerminalWordCurvatureControl S S.bracket B s t k
  let D := C * (1 + N ^ k) * ‖g‖ / Real.sqrt d ^ (k + 2)
  let η (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S S.bracket hBt hs hst le_rfl k).1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hη : Continuous η :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hPoint (y : Torus2) :
      ‖covariantDerivativeKernelWord S.bracket (B t) (p s y t) w x (Fs y)‖ ≤ D * η y := by
    have hKy := hKernel S S.bracket S.bracket_act S.inner_bracket_left hBt hp hs hst le_rfl
      hlag y x w hw
    calc
      _ ≤ ‖covariantDerivativeKernelWord S.bracket (B t) (p s y t) w x‖ * ‖Fs y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (1 + N ^ k) * η y / Real.sqrt d ^ (k + 2)) * ‖g‖ :=
        mul_le_mul hKy (g.norm_coe_le_norm y) (norm_nonneg _) ((norm_nonneg _).trans hKy)
      _ = _ := by dsimp only [D]; ring
  have hNorm : ‖∫ y, covariantDerivativeKernelWord S.bracket (B t) (p s y t) w x (Fs y)‖ ≤
      D * (32 * Real.pi * d) := calc
    _ ≤ ∫ y, D * η y :=
      norm_integral_le_of_norm_le
        ((hη.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ hPoint)
    _ = D * ∫ y, η y := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD
  have hg : ‖g‖ = ⨆ y : Torus2, ‖Fs y‖ := ContinuousMap.norm_eq_iSup_norm g
  change Real.sqrt d ^ k * ‖covariantDerivativeWord S.bracket (B t)
    (fun z => curvature S (B t) z 0 1) w x‖ ≤ 32 * Real.pi * C * (1 + N ^ k) * _
  rw [hWord, ← hg]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  calc
    _ ≤ Real.sqrt d ^ k * (D * (32 * Real.pi * d)) :=
      mul_le_mul_of_nonneg_left hNorm (pow_nonneg hsd.le _)
    _ = _ := by
      rw [show 32 * Real.pi * d = 32 * Real.pi * Real.sqrt d ^ 2 by
        rw [Real.sq_sqrt hd.le]]
      dsimp only [D]
      field_simp [hsd.ne']
      ring

/-- Midpoint curvature smoothing with the lower-order norm on the full horizon.
The weight is the same for every word of a fixed length (TeX L4462–4465). -/
theorem exists_ofReal_sqrt_pow_mul_twoFormNorm_curvature_midpoint_le
    (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B → ∀ t ∈ Ioc 0 T,
      ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
      ENNReal.ofReal (Real.sqrt t ^ k * twoFormNorm
          (twoFormDerivativeWord S B (fun r => curvature S (B r)) w t x)) ≤
        ENNReal.ofReal C *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (k - 1) ^ k) *
          ENNReal.ofReal (⨆ y : Torus2, ‖curvature S (B (t / 2)) y 0 1‖) := by
  obtain ⟨C, hC, hMid⟩ := exists_sqrt_pow_mul_norm_covariantDerivativeWord_curvature_le
    (n := n) (𝔤 := 𝔤) (V := V) k
  let A := Real.sqrt 2 ^ k * C
  let c := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let D := max 1 (c ^ k)
  have hA : 0 < A := mul_pos (pow_pos (Real.sqrt_pos.2 two_pos) _) hC
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  intro T B hT hB t ht w hw x
  have hs : 0 < t / 2 := half_pos ht.1
  have hst : t / 2 < t := half_lt_self ht.1
  have hLag : t - t / 2 ≤ 1 := by linarith [ht.2.trans hT]
  let M := curvNorm S B (fun r => curvature S (B r)) 0 T (k - 1)
  let N := scalarTerminalWordCurvatureControl S S.bracket B (t / 2) t k
  let f := ⨆ y : Torus2, ‖curvature S (B (t / 2)) y 0 1‖
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S S.bracket hB hs hst ht.2 k).1
  have hf : 0 ≤ f := Real.iSup_nonneg fun _ => norm_nonneg _
  have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal c * M :=
    (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
      S S.bracket hB hs hst ht.2 k).trans
        (mul_le_mul_right (curvNorm_mono_interval S B (fun r => curvature S (B r))
          hs.le ht.2 (k - 1)) _)
  have hRoot : Real.sqrt t = Real.sqrt 2 * Real.sqrt (t - t / 2) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  have hReal : Real.sqrt t ^ k * twoFormNorm
      (twoFormDerivativeWord S B (fun r => curvature S (B r)) w t x) ≤
      A * (1 + N ^ k) * f := by
    rw [twoFormNorm_twoFormDerivativeWord_curvature, hRoot, mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hMid S hB hs hst ht.2 hLag w hw x)
      (by positivity)).trans_eq ?_
    dsimp only [A, N, f]
    ring
  have hRaw := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_mul (mul_nonneg hA.le (by positivity)), ENNReal.ofReal_mul hA.le,
    ENNReal.ofReal_add zero_le_one (pow_nonneg hN _), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hN] at hRaw
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 (c ^ k))
  have hPow : ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * M ^ k := by
    calc
      _ ≤ (ENNReal.ofReal c * M) ^ k := pow_le_pow_left' hControl k
      _ = ENNReal.ofReal (c ^ k) * M ^ k := by rw [mul_pow, ENNReal.ofReal_pow hc]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 (c ^ k))) _
  have hGain : 1 + ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * (1 + M ^ k) := by
    rw [mul_add, mul_one]
    exact add_le_add hOne hPow
  calc
    _ ≤ ENNReal.ofReal A * (1 + ENNReal.ofReal N ^ k) * ENNReal.ofReal f := hRaw
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal D * (1 + M ^ k)) * ENNReal.ofReal f := by gcongr
    _ = _ := by rw [← mul_assoc (ENNReal.ofReal A), ← ENNReal.ofReal_mul hA.le]

private theorem continuousOn_comp_half {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Ioc 0 T)) :
    ContinuousOn (fun t => f (t / 2)) (Ioc 0 T) :=
  hf.comp (continuous_id.div_const 2).continuousOn fun _t ht =>
    ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩

/-- Change variables from the terminal time to the midpoint and enlarge the integration interval. -/
private theorem lintegral_half_le (f : ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, f (t / 2)) ≤ 2 * ∫⁻ t in Ioc 0 T, f t := by
  have hc : (2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  have hMe : MeasurableEmbedding (fun t : ℝ => t * (2 : ℝ)⁻¹) :=
    (Homeomorph.mulRight₀ _ hc).isClosedEmbedding.measurableEmbedding
  have hSet : (fun t : ℝ => t * (2 : ℝ)⁻¹) ⁻¹' Ioc 0 (T / 2) = Ioc 0 T := by
    ext t
    simp only [mem_preimage, ← div_eq_mul_inv, mem_Ioc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (T / 2), f t ∂Measure.map (· * (2 : ℝ)⁻¹) volume := by
      rw [Measure.restrict_map hMe.measurable measurableSet_Ioc, hMe.lintegral_map, hSet]
      simp only [div_eq_mul_inv]
    _ = 2 * ∫⁻ t in Ioc 0 (T / 2), f t := by
      rw [Real.map_volume_mul_right hc, setLIntegral_smul_measure, inv_inv,
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, smul_eq_mul]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_right (half_le_self hT))) 2

private theorem continuousOn_curvature_sup_and_bound (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    ContinuousOn (fun t => ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ‖curvature S (B t) x 0 1‖ ≤ ⨆ z : Torus2, ‖curvature S (B t) z 0 1‖ := by
  let f (t : ℝ) := ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖
  have hLocal (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ContinuousWithinAt f (Ioc 0 T) t ∧ ∀ x : Torus2, ‖curvature S (B t) x 0 1‖ ≤ f t := by
    have hs : 0 < t / 2 := half_pos ht.1
    have hst : t / 2 < t := half_lt_self ht.1
    have hSub : Icc (t / 2) T ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2⟩
    let Q : C(Icc (t / 2) T × Torus2, 𝔤) :=
      ⟨_, continuous_torusLift_slab (f := fun r x => curvature S (B r) x 0 1)
        (contDiffOn_curvature S (hst.trans_le ht.2) (m := (⊤ : ℕ∞))
          (hB.1.mono (prod_mono hSub Subset.rfl))).continuousOn⟩
    have hF (r : Icc (t / 2) T) : ‖Q.curry r‖ = f r :=
      ContinuousMap.norm_eq_iSup_norm (Q.curry r)
    have hC : ContinuousOn f (Icc (t / 2) T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact Q.curry.continuous.norm.congr hF
    refine ⟨(hC t ⟨hst.le, ht.2⟩).mono_of_mem_nhdsWithin ?_, fun x => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hst)] with r hr hr'
      exact ⟨hr', hr.2⟩
    · let r : Icc (t / 2) T := ⟨t, hst.le, ht.2⟩
      rw [← hF r]
      exact (Q.curry r).norm_coe_le_norm x
  exact ⟨fun t ht => (hLocal t ht).1, fun t ht => (hLocal t ht).2⟩

/-- Each additional derivative level in the frozen curvature norm is controlled by
the previous norm and the order-zero norm (TeX L4467–4471). -/
theorem exists_curvNorm_curvature_succ_le (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      let G := fun t => curvature S (B t)
      curvNorm S B G 0 T (k + 1) ≤
        curvNorm S B G 0 T k +
          ENNReal.ofReal C * (1 + curvNorm S B G 0 T k ^ (k + 1)) * curvNorm S B G 0 T 0 := by
  obtain ⟨C, hC, hMid⟩ := exists_ofReal_sqrt_pow_mul_twoFormNorm_curvature_midpoint_le S (k + 1)
  let L := covariantDerivativeWords (k + 1)
  let R : ℝ := (L.length : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨R * (2 * C), by positivity, ?_⟩
  intro T B hT hT₁ hB G
  let W (w : List (Fin 2)) (p : ℝ) := weightedTwoFormSup S B G w p 0
  let f (t : ℝ) := ⨆ x : Torus2, ‖G t x 0 1‖
  let f₂ (t : ℝ) := t * f t ^ 2
  let K := ENNReal.ofReal C * (1 + curvNorm S B G 0 T k ^ (k + 1))
  let V₀ := ∫⁻ t in Ioc 0 T, W [] (1 / 2) t ^ (2 : ℝ)
  let U₀ := V₀ ^ (1 / 2 : ℝ)
  let L₀ := ∫⁻ t in Ioc 0 T, W [] 0 t
  have hZ : U₀ + L₀ = curvNorm S B G 0 T 0 := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  have hf : ContinuousOn f (Ioc 0 T) := (continuousOn_curvature_sup_and_bound S hB).1
  have hf₂ : ContinuousOn f₂ (Ioc 0 T) := continuousOn_id.mul (hf.pow 2)
  have h0 (t : ℝ) : 0 ≤ f t := Real.iSup_nonneg fun _ => norm_nonneg _
  have hMeas {a : ℝ → ℝ} (ha : ContinuousOn a (Ioc 0 T)) :
      AEMeasurable (fun t => ENNReal.ofReal (a (t / 2))) (volume.restrict (Ioc 0 T)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_comp_half ha)).aemeasurable measurableSet_Ioc
  have hSup (t : ℝ) : ENNReal.ofReal (f t) ≤ W [] 0 t := by
    simp only [W, G, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    exact ofReal_iSup_le_iSup_ofReal (fun x : Torus2 => ‖G t x 0 1‖)
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) : ENNReal.ofReal (f₂ t) ≤ W [] (1 / 2) t ^ (2 : ℝ) := by
    have hM : ENNReal.ofReal (Real.sqrt t) * ENNReal.ofReal (f t) ≤ W [] (1 / 2) t := by
      have h := mul_le_mul_right (hSup t) (ENNReal.ofReal (Real.sqrt t))
      simpa only [W, weightedTwoFormSup, sub_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        Real.sqrt_eq_rpow] using h
    rw [ENNReal.rpow_two]
    calc
      _ = (ENNReal.ofReal (Real.sqrt t) * ENNReal.ofReal (f t)) ^ 2 := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg t),
          ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg t) (h0 t)),
          mul_pow, Real.sq_sqrt ht.1.le]
      _ ≤ _ := pow_le_pow_left' hM 2
  have hProxy₁ : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (f (t / 2))) ≤ 2 * L₀ := by
    refine (lintegral_half_le (fun r => ENNReal.ofReal (f r)) hT.le).trans ?_
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t _ => hSup t) 2
  have hProxy₂ : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (f₂ (t / 2))) ≤ 2 * V₀ := by
    refine (lintegral_half_le (fun r => ENNReal.ofReal (f₂ r)) hT.le).trans ?_
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hU) 2
  let d : ℝ := ((k + 1 : ℕ) : ℝ) / 2
  let d₂ : ℝ := (((k + 1 : ℕ) : ℝ) + 1) / 2
  have hWeight (t : ℝ) (ht : t ∈ Ioc 0 T) : t ^ d = Real.sqrt t ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.1.le]
    congr 1
    dsimp only [d]
    ring
  have hWeight₁ (w : List (Fin 2)) (hw : w ∈ L) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      W w d t ≤ K * ENNReal.ofReal (f (t / 2)) := by
    have hlen : w.length = k + 1 := Proofs.mem_covariantDerivativeWords_iff.mp hw
    dsimp only [W, weightedTwoFormSup]
    rw [sub_zero, hWeight t ht, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg t) _)]
    exact hMid hT₁ hB t ht w hlen x
  have hWeight₂ (w : List (Fin 2)) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      W w d₂ t = ENNReal.ofReal (Real.sqrt t) * W w d t := by
    have hD : d₂ = 1 / 2 + d := by dsimp only [d, d₂]; ring
    simp only [W, weightedTwoFormSup, sub_zero, hD, Real.rpow_add ht.1,
      ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (Real.sqrt_nonneg t), mul_assoc]
  have hSq (w : List (Fin 2)) (hw : w ∈ L) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      W w d₂ t ^ (2 : ℝ) ≤ 2 * K ^ 2 * ENNReal.ofReal (f₂ (t / 2)) := by
    rw [hWeight₂ w t ht, ENNReal.rpow_two]
    calc
      _ ≤ (ENNReal.ofReal (Real.sqrt t) * (K * ENNReal.ofReal (f (t / 2)))) ^ 2 :=
        pow_le_pow_left' (mul_le_mul_right (hWeight₁ w hw t ht) _) 2
      _ = K ^ 2 * ENNReal.ofReal (t * f (t / 2) ^ 2) := by
        rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht.1.le,
          ← ENNReal.ofReal_pow (h0 (t / 2)), ENNReal.ofReal_mul ht.1.le]
        ac_rfl
      _ = _ := by
        rw [show t * f (t / 2) ^ 2 = 2 * f₂ (t / 2) by dsimp only [f₂]; ring,
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
        ring
  let term (w : List (Fin 2)) : ℝ≥0∞ :=
    (∫⁻ t in Ioc 0 T, W w d₂ t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + ∫⁻ t in Ioc 0 T, W w d t
  have hTerm (w : List (Fin 2)) (hw : w ∈ L) :
      term w ≤ 2 * K * curvNorm S B G 0 T 0 := by
    have hI₁ : (∫⁻ t in Ioc 0 T, W w d t) ≤ (2 * K) * L₀ := calc
      _ ≤ ∫⁻ t in Ioc 0 T, K * ENNReal.ofReal (f (t / 2)) :=
        setLIntegral_mono' measurableSet_Ioc (hWeight₁ w hw)
      _ = K * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (f (t / 2)) :=
        lintegral_const_mul'' K (hMeas hf)
      _ ≤ K * (2 * L₀) := mul_le_mul_right hProxy₁ K
      _ = _ := by ac_rfl
    have hI₂ : (∫⁻ t in Ioc 0 T, W w d₂ t ^ (2 : ℝ)) ≤ (2 * K) ^ 2 * V₀ := calc
      _ ≤ ∫⁻ t in Ioc 0 T, (2 * K ^ 2) * ENNReal.ofReal (f₂ (t / 2)) :=
        setLIntegral_mono' measurableSet_Ioc (hSq w hw)
      _ = (2 * K ^ 2) * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (f₂ (t / 2)) :=
        lintegral_const_mul'' (2 * K ^ 2) (hMeas hf₂)
      _ ≤ (2 * K ^ 2) * (2 * V₀) := mul_le_mul_right hProxy₂ (2 * K ^ 2)
      _ = _ := by ring
    have hRoot : ((2 * K) ^ 2 * V₀) ^ (1 / 2 : ℝ) = (2 * K) * U₀ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
      norm_num [U₀]
    calc
      _ ≤ ((2 * K) ^ 2 * V₀) ^ (1 / 2 : ℝ) + (2 * K) * L₀ :=
        add_le_add (ENNReal.rpow_le_rpow hI₂ (by norm_num)) hI₁
      _ = _ := by rw [hRoot, ← mul_add, hZ]
  have hList : (L.map term).sum ≤
      ENNReal.ofReal (R * (2 * C)) * (1 + curvNorm S B G 0 T k ^ (k + 1)) *
        curvNorm S B G 0 T 0 := by
    have hSum := List.sum_le_length_nsmul (L.map term) (2 * K * curvNorm S B G 0 T 0)
      (fun a ha => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha; exact hTerm w hw)
    rw [List.length_map, nsmul_eq_mul] at hSum
    have hLen : (L.length : ℝ≥0∞) ≤ ENNReal.ofReal R := by
      dsimp only [R]
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
      exact le_self_add
    calc
      _ ≤ (L.length : ℝ≥0∞) * (2 * K * curvNorm S B G 0 T 0) := hSum
      _ ≤ ENNReal.ofReal R * (2 * K * curvNorm S B G 0 T 0) := mul_le_mul_left hLen _
      _ = _ := by
        rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ENNReal.ofReal_ofNat]
        dsimp only [K]
        ring
  rw [curvNorm_eq_Ioc S B G 0 T (k + 1), Finset.sum_range_succ,
    ← curvNorm_eq_Ioc S B G 0 T k]
  exact add_le_add_right hList _

private theorem exists_curvNorm_curvature_le_mul_pow (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      let G := fun t => curvature S (B t)
      let x := curvNorm S B G 0 T 0
      curvNorm S B G 0 T k ≤ ENNReal.ofReal D * x * (1 + x) ^ ((k + 1).factorial - 1) := by
  induction k with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro T B _ _ _ G x
    simp [x]
  | succ k ih =>
    obtain ⟨D, hD, hPrev⟩ := ih
    obtain ⟨C, hC, hSucc⟩ := exists_curvNorm_curvature_succ_le S k
    refine ⟨D + C * (1 + D ^ (k + 1)), by positivity, ?_⟩
    intro T B hT hT₁ hB G x
    let X := curvNorm S B G 0 T k
    let b := 1 + x
    let p := (k + 1).factorial
    let q := (k + 2).factorial - 1
    have hb : 1 ≤ b := le_self_add
    have hp : 0 < p := Nat.factorial_pos _
    have hFact : (k + 2).factorial = (k + 2) * p := Nat.factorial_succ (k + 1)
    have hq : p * (k + 1) ≤ q := by
      dsimp only [q]
      rw [hFact, show (k + 2) * p = p * (k + 1) + p by ring]
      omega
    have hPrevExp : p - 1 ≤ q := by
      calc
        _ ≤ p := Nat.sub_le _ _
        _ = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ q := hq
    have hX : X ≤ ENNReal.ofReal D * x * b ^ (p - 1) := hPrev hT hT₁ hB
    have hXq : X ≤ ENNReal.ofReal D * x * b ^ q :=
      hX.trans (mul_le_mul_right (pow_le_pow_right₀ hb hPrevExp) _)
    have hXb : X ≤ ENNReal.ofReal D * b ^ p := by
      calc
        _ ≤ ENNReal.ofReal D * x * b ^ (p - 1) := hX
        _ ≤ ENNReal.ofReal D * b * b ^ (p - 1) :=
          mul_le_mul_left (mul_le_mul_right (le_add_self : x ≤ 1 + x) _) _
        _ = ENNReal.ofReal D * b ^ (p - 1 + 1) := by rw [pow_succ]; ring
        _ = _ := by rw [Nat.sub_add_cancel hp]
    have hPow : 1 + X ^ (k + 1) ≤ (1 + ENNReal.ofReal D ^ (k + 1)) * b ^ q := by
      have hXp : X ^ (k + 1) ≤ ENNReal.ofReal D ^ (k + 1) * b ^ q := calc
        _ ≤ (ENNReal.ofReal D * b ^ p) ^ (k + 1) := pow_le_pow_left' hXb _
        _ = ENNReal.ofReal D ^ (k + 1) * b ^ (p * (k + 1)) := by rw [mul_pow, pow_mul]
        _ ≤ _ := mul_le_mul_right (pow_le_pow_right₀ hb hq) _
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ hb) hXp
    refine (hSucc hT hT₁ hB).trans ?_
    change X + ENNReal.ofReal C * (1 + X ^ (k + 1)) * x ≤ _
    calc
      _ ≤ ENNReal.ofReal D * x * b ^ q +
          ENNReal.ofReal C * ((1 + ENNReal.ofReal D ^ (k + 1)) * b ^ q) * x :=
        add_le_add hXq (mul_le_mul_left (mul_le_mul_right hPow _) _)
      _ = _ := by
        change _ = ENNReal.ofReal (D + C * (1 + D ^ (k + 1))) * x * b ^ q
        rw [ENNReal.ofReal_add hD.le (by positivity), ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_pow hD.le]
        ring

/-- Every frozen curvature norm of a two-dimensional flow smooth at positive times is bounded by
the order-zero norm plus its factorial power (TeX L4445–4484). -/
theorem exists_curvNorm_curvature_le_factorial (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      let G := fun t => curvature S (B t)
      let x := curvNorm S B G 0 T 0
      curvNorm S B G 0 T k ≤ ENNReal.ofReal C * (x + x ^ (k + 1).factorial) := by
  obtain ⟨D, hD, hEst⟩ := exists_curvNorm_curvature_le_mul_pow S k
  let p := (k + 1).factorial
  refine ⟨D * 2 ^ (p - 1), by positivity, ?_⟩
  intro T B hT hT₁ hB G x
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.factorial_pos _)
  have hBound : x * (1 + x) ^ (p - 1) ≤ (2 : ℝ≥0∞) ^ (p - 1) * (x + x ^ p) := by
    rcases le_total x 1 with hx | hx
    · have hTwo : 1 + x ≤ (2 : ℝ≥0∞) := by
        simpa only [one_add_one_eq_two] using add_le_add_right hx 1
      calc
        _ ≤ x * (2 : ℝ≥0∞) ^ (p - 1) := mul_le_mul_right (pow_le_pow_left' hTwo _) _
        _ ≤ _ := by rw [mul_comm x]; exact mul_le_mul_right le_self_add _
    · have hTwo : 1 + x ≤ 2 * x := by rw [two_mul]; exact add_le_add_left hx _
      calc
        _ ≤ x * (2 * x) ^ (p - 1) := mul_le_mul_right (pow_le_pow_left' hTwo _) _
        _ = (2 : ℝ≥0∞) ^ (p - 1) * x ^ p := by
          have hPow : x ^ p = x ^ (p - 1) * x := by
            simpa only [hp] using pow_succ x (p - 1)
          rw [mul_pow, hPow]
          ring
        _ ≤ _ := mul_le_mul_right le_add_self _
  refine (hEst hT hT₁ hB).trans ?_
  change ENNReal.ofReal D * x * (1 + x) ^ (p - 1) ≤ ENNReal.ofReal (D * 2 ^ (p - 1)) * _
  rw [mul_assoc, ENNReal.ofReal_mul hD.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, mul_assoc]
  exact mul_le_mul_right hBound _

private theorem covariantDerivativeWord_const_smul {𝔨 E : Type*} [NormedAddCommGroup 𝔨]
    [InnerProductSpace ℝ 𝔨] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (c : ℝ) (u : Torus2 → E)
    (word : List (Fin 2)) :
    covariantDerivativeWord act A (fun z => c • u z) word =
      fun z => c • covariantDerivativeWord act A u word z := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    funext x
    simp only [covariantDerivativeWord, ih, covD, torusPartial,
      deriv_fun_const_smul_field, map_smul, smul_add]

private theorem twoFormNorm_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (Q : Fin 2 → Fin 2 → E) :
    twoFormNorm (fun i j => c • Q i j) = |c| * twoFormNorm Q := by
  have h : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ‖c • Q i j‖ ^ 2 =
      |c| ^ 2 * ((1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Q i j‖ ^ 2) := by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, Fin.sum_univ_two]
    ring
  rw [twoFormNorm, twoFormNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- A scalar time weight factors out of the frozen spatial supremum. -/
theorem weightedTwoFormSup_rpow_smul_curvature (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ) (word : List (Fin 2)) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    weightedTwoFormSup S B (fun t x i j => t ^ p • curvature S (B t) x i j) word c 0 t =
      ENNReal.ofReal (t ^ p) *
        weightedTwoFormSup S B (fun t => curvature S (B t)) word c 0 t := by
  have hp : 0 ≤ t ^ p := Real.rpow_nonneg ht p
  have hword (x : Torus2) :
      twoFormDerivativeWord S B (fun t x i j => t ^ p • curvature S (B t) x i j) word t x =
        fun i j => t ^ p • twoFormDerivativeWord S B (fun t => curvature S (B t)) word t x i j := by
    funext i j
    exact congrFun (covariantDerivativeWord_const_smul S.bracket (B t) (t ^ p)
      (fun z => curvature S (B t) z i j) word) x
  simp only [weightedTwoFormSup, hword, twoFormNorm_const_smul, abs_of_nonneg hp,
    ENNReal.ofReal_mul hp, ENNReal.mul_iSup]
  ac_rfl

private theorem lintegral_Ioc_sq_rpow_weight {w T : ℝ} (hw : 0 < w) (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 - w) / 2)) ^ (2 : ℝ)) =
      ENNReal.ofReal (T ^ w / w) := by
  have hp : -1 < w - 1 := by linarith
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T,
      ENNReal.ofReal (t ^ (-(1 - w) / 2)) ^ (2 : ℝ) = ENNReal.ofReal (t ^ (w - 1)) := by
    intro t ht
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_mul_natCast ht.1.le]
    congr 2
    push_cast
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hp).1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hT, integral_rpow (Or.inl hp),
    show w - 1 + 1 = w by ring, Real.zero_rpow hw.ne', sub_zero]

/-- Integrate the two time weights of one curvature word against its spatial profile. -/
private theorem weightedProfile_pair_le {T w : ℝ} (hT : 0 < T) (hw : 0 < w)
    {f u v : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioc 0 T))) (K : ℝ≥0∞)
    (hu : ∀ t ∈ Ioc 0 T, u t ≤ K * (ENNReal.ofReal (t ^ (-(1 - w) / 2)) * f t))
    (hv : ∀ t ∈ Ioc 0 T, v t ≤ K * (ENNReal.ofReal (T ^ (w / 2)) * f t)) :
    (∫⁻ t in Ioc 0 T, v t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + ∫⁻ t in Ioc 0 T, u t ≤
      K * (ENNReal.ofReal (T ^ (w / 2)) + ENNReal.ofReal (Real.sqrt (T ^ w / w))) *
        (∫⁻ t in Ioc 0 T, f t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let A := ENNReal.ofReal (T ^ (w / 2))
  let R := ENNReal.ofReal (Real.sqrt (T ^ w / w))
  let V := ∫⁻ t in Ioc 0 T, f t ^ (2 : ℝ)
  let Z := V ^ (1 / 2 : ℝ)
  let q (t : ℝ) := ENNReal.ofReal (t ^ (-(1 - w) / 2))
  have hq : Measurable q := (measurable_id.pow_const _).ennreal_ofReal
  have hR : (∫⁻ t in Ioc 0 T, q t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = R := by
    rw [lintegral_Ioc_sq_rpow_weight hw hT.le]
    dsimp only [R]
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (Real.rpow_nonneg hT.le _) hw.le) (by norm_num)]
  have h₁ : (∫⁻ t in Ioc 0 T, u t) ≤ K * R * Z := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 T, K * (q t * f t) := setLIntegral_mono' measurableSet_Ioc hu
      _ = K * ∫⁻ t in Ioc 0 T, q t * f t :=
        lintegral_const_mul'' K (hq.aemeasurable.mul hf)
      _ ≤ K * ((∫⁻ t in Ioc 0 T, q t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * Z) :=
        mul_le_mul_right
          (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            hq.aemeasurable hf) K
      _ = _ := by rw [hR, mul_assoc]
  have h₂raw : (∫⁻ t in Ioc 0 T, v t ^ (2 : ℝ)) ≤ (K * A) ^ 2 * V := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 T, (K * A) ^ 2 * f t ^ (2 : ℝ) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        simpa only [ENNReal.rpow_two, ← mul_assoc, mul_pow] using pow_le_pow_left' (hv t ht) 2
      _ = _ := lintegral_const_mul'' _ (by simpa only [ENNReal.rpow_two] using hf.pow_const 2)
  have h₂ : (∫⁻ t in Ioc 0 T, v t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ K * A * Z := by
    refine (ENNReal.rpow_le_rpow h₂raw (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
    norm_num [Z]
  exact (add_le_add h₂ h₁).trans_eq (by change _ = K * (A + R) * Z; ring)

/-- The time-weighted order-one curvature norm is controlled by the unweighted
curvature profile and order-zero curvature norm (TeX L13335–13351). -/
theorem exists_rpow_mul_curvNorm_weighted_curvature_one_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < w → 0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      ENNReal.ofReal (T ^ ((1 - w) / 2)) *
          curvNorm S B (fun t x i j => (t ^ (-(1 - w) / 2)) • curvature S (B t) x i j) 0 T 1 ≤
        ENNReal.ofReal ((1 + (Real.sqrt w)⁻¹) * C) *
          (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 0) *
          ENNReal.ofReal (Real.sqrt T) *
          (∫⁻ t in Ioc 0 T, ENNReal.ofReal (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^
            (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hMid⟩ := exists_ofReal_sqrt_pow_mul_twoFormNorm_curvature_midpoint_le S 1
  let C := 1 + 2 * C₁ * Real.sqrt 2
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro w T B hw hT hT₁ hB
  let G := fun t => curvature S (B t)
  let p := -(1 - w) / 2
  let G' := fun t x i j => t ^ p • G t x i j
  let W (word : List (Fin 2)) (c : ℝ) := weightedTwoFormSup S B G word c 0
  let W' (word : List (Fin 2)) (c : ℝ) := weightedTwoFormSup S B G' word c 0
  let f (t : ℝ) : ℝ := ⨆ x : Torus2, ‖G t x 0 1‖
  let g (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (f t)
  let q (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ p)
  let A := ENNReal.ofReal (T ^ (w / 2))
  let R := ENNReal.ofReal (Real.sqrt (T ^ w / w))
  let Z := (∫⁻ t in Ioc 0 T, g t ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let X := curvNorm S B G 0 T 0
  let K := ENNReal.ofReal C₁ * (1 + X)
  obtain ⟨hf, hfBound⟩ := continuousOn_curvature_sup_and_bound S hB
  have hg : AEMeasurable g (volume.restrict (Ioc 0 T)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable measurableSet_Ioc
  have hgHalf : AEMeasurable (fun t => g (t / 2)) (volume.restrict (Ioc 0 T)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_comp_half hf)).aemeasurable measurableSet_Ioc
  have hScalePt (t : ℝ) (ht : t ∈ Ioc 0 T) :
      q t * ENNReal.ofReal (t ^ (1 / 2 : ℝ)) ≤ A := by
    dsimp only [q, A]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← Real.rpow_add ht.1,
      show p + 1 / 2 = w / 2 by dsimp only [p]; ring]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2 (by positivity))
  have hHalfWeight (word : List (Fin 2)) (c : ℝ) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      W word (1 / 2 + c) t = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * W word c t := by
    simp only [W, weightedTwoFormSup, sub_zero, Real.rpow_add ht.1,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
  let term (word : List (Fin 2)) (c : ℝ) : ℝ≥0∞ :=
    (∫⁻ t in Ioc 0 T, W' word (1 / 2 + c) t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      ∫⁻ t in Ioc 0 T, W' word c t
  have hWord (word : List (Fin 2)) (c : ℝ) {F : ℝ → ℝ≥0∞}
      (hF : AEMeasurable F (volume.restrict (Ioc 0 T))) (D : ℝ≥0∞)
      (hPoint : ∀ t ∈ Ioc 0 T, W word c t ≤ D * F t) :
      term word c ≤ D * (A + R) * (∫⁻ t in Ioc 0 T, F t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    apply weightedProfile_pair_le hT hw hF D
    · intro t ht
      change W' word c t ≤ D * (q t * F t)
      rw [show W' word c t = q t * W word c t from
        weightedTwoFormSup_rpow_smul_curvature S B p word c ht.1.le]
      exact (mul_le_mul_right (hPoint t ht) _).trans_eq (by ring)
    · intro t ht
      change W' word (1 / 2 + c) t ≤ D * (A * F t)
      rw [show W' word (1 / 2 + c) t = q t * W word (1 / 2 + c) t from
        weightedTwoFormSup_rpow_smul_curvature S B p word _ ht.1.le, hHalfWeight word c t ht]
      calc
        _ ≤ q t * (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * (D * F t)) := by
          gcongr
          exact hPoint t ht
        _ = (q t * ENNReal.ofReal (t ^ (1 / 2 : ℝ))) * (D * F t) := by ring
        _ ≤ A * (D * F t) := mul_le_mul_left (hScalePt t ht) _
        _ = _ := by ring
  have hZeroWord : term [] 0 ≤ (A + R) * Z := by
    have hPoint (t : ℝ) (ht : t ∈ Ioc 0 T) : W [] 0 t ≤ 1 * g t := by
      simp only [W, G, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
      exact iSup_le fun z => ENNReal.ofReal_le_ofReal (hfBound t ht z)
    simpa only [one_mul, Z] using hWord [] 0 hg 1 hPoint
  have hSqrtTwo : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 2) := by
    calc
      _ = ENNReal.ofReal (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [ENNReal.ofReal_ofNat]
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_eq_rpow]
  have hHalf : (∫⁻ t in Ioc 0 T, g (t / 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt 2) * Z := by
    refine (ENNReal.rpow_le_rpow
      (lintegral_half_le (fun r => g r ^ (2 : ℝ)) hT.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hSqrtTwo]
  have hFirstWord (i : Fin 2) : term [i] (1 / 2) ≤
      K * (A + R) * (ENNReal.ofReal (Real.sqrt 2) * Z) := by
    have hPoint (t : ℝ) (ht : t ∈ Ioc 0 T) : W [i] (1 / 2) t ≤ K * g (t / 2) := by
      dsimp only [W, weightedTwoFormSup]
      rw [sub_zero, ← Real.sqrt_eq_rpow, ENNReal.mul_iSup]
      refine iSup_le fun x => ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
      simpa only [pow_one, Nat.sub_self] using hMid hT₁ hB t ht [i] rfl x
    exact (hWord [i] (1 / 2) hgHalf K hPoint).trans (mul_le_mul_right hHalf _)
  have hExpand : curvNorm S B G' 0 T 1 = term [] 0 + (term [0] (1 / 2) + term [1] (1 / 2)) := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      zero_div,
      covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, term, W', show (1 + 1 : ℝ) / 2 = 1 by norm_num,
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  have hNorm : curvNorm S B G' 0 T 1 ≤ ENNReal.ofReal C * (1 + X) * (A + R) * Z := by
    rw [hExpand]
    have hOne : (1 : ℝ≥0∞) ≤ 1 + X := le_self_add
    calc
      _ ≤ (A + R) * Z +
          (K * (A + R) * (ENNReal.ofReal (Real.sqrt 2) * Z) +
            K * (A + R) * (ENNReal.ofReal (Real.sqrt 2) * Z)) :=
        add_le_add hZeroWord (add_le_add (hFirstWord 0) (hFirstWord 1))
      _ ≤ (1 + X) * (A + R) * Z +
          (K * (A + R) * (ENNReal.ofReal (Real.sqrt 2) * Z) +
            K * (A + R) * (ENNReal.ofReal (Real.sqrt 2) * Z)) := by
        gcongr
        simpa only [one_mul] using mul_le_mul_left hOne (A + R)
      _ = _ := by
        dsimp only [C, K]
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
        ring
  let a := ENNReal.ofReal (T ^ ((1 - w) / 2))
  have hTimeScale : a * (A + R) =
      ENNReal.ofReal (1 + (Real.sqrt w)⁻¹) * ENNReal.ofReal (Real.sqrt T) := by
    have hRoot : Real.sqrt (T ^ w) = T ^ (w / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
      congr 1
      ring
    have hTmul : T ^ ((1 - w) / 2) * T ^ (w / 2) = Real.sqrt T := by
      rw [← Real.rpow_add hT, Real.sqrt_eq_rpow]
      congr 1
      ring
    dsimp only [a, A, R]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div (Real.rpow_nonneg hT.le _) w, hRoot, mul_add,
      div_eq_mul_inv (T ^ (w / 2)) (Real.sqrt w),
      ← mul_assoc, hTmul]
    ring
  change a * curvNorm S B G' 0 T 1 ≤ _
  refine (mul_le_mul_right hNorm a).trans_eq ?_
  rw [show a * (ENNReal.ofReal C * (1 + X) * (A + R) * Z) =
    ENNReal.ofReal C * (1 + X) * (a * (A + R)) * Z by ring, hTimeScale,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + (Real.sqrt w)⁻¹)]
  ring

end YangMillsGlobal
