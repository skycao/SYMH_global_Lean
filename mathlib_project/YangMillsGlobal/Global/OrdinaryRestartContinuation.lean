/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Continuation of the background for the ordinary lifetime estimates -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

private theorem IsFundamentalSolOn.congr_on_positiveSlab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L L' : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hL : EqOn L L' (Ioc 0 T)) (hp : IsFundamentalSolOn L T p) :
    IsFundamentalSolOn L' T p := by
  refine ⟨hp.1, fun s hs φs hφs => ?_⟩
  obtain ⟨φ, hφ, hValue, hRep⟩ := hp.2 s hs φs hφs
  refine ⟨φ, ⟨hφ.1, fun t ht x => ?_⟩, hValue, hRep⟩
  have ht' := interior_subset ht
  have htPos : t ∈ Ioc (0 : ℝ) T := ⟨hs.1.trans_le ht'.1, ht'.2⟩
  simpa only [hL htPos] using hφ.2 t ht x

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continue an initial-class background while preserving both heat kernels
on the original positive-time domain, as needed in the lifetime tail proof
at TeX L13484–13488. -/
theorem IsInitialClassFlow.exists_extend_with_kernel_agreement (S : YMHSetting n 𝔤 V)
    {κ T U : ℝ} (hκ : 0 < κ) {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsInitialClassFlow S κ T A₀ B) (hTU : T ≤ U) :
    ∃ B' : ℝ → Torus2 → OneFormVal 𝔤,
      IsInitialClassFlow S κ U A₀ B' ∧ EqOn B' B (Ioc 0 T) ∧
      (∀ {p p' : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B' p' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          p s y t x = p' s y t x) ∧
      (∀ {q q' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernelCurv S S.bracket U B' q' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          q s y t x = q' s y t x) := by
  obtain ⟨B', hB', hAgree⟩ := hB.exists_extend S hκ hTU
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  refine ⟨B', hB', hAgree, ?_, ?_⟩
  · intro p p' hp hp'
    have hpShort : IsCovHeatKernel act T B' p' := IsFundamentalSolOn.mono_horizon hTU hp'
    have hpAgree : IsCovHeatKernel act T B p' :=
      IsFundamentalSolOn.congr_on_positiveSlab
        (fun _ ht => congrArg (covLap act) (hAgree ht)) hpShort
    exact (existsUnique_isCovHeatKernel_of_liftedEvolution S hB.1.1 hB.1.2.1).2 p p' hp hpAgree
  · intro q q' hq hq'
    have hqShort := IsCovHeatKernelCurv.mono_horizon S S.bracket hTU hq'
    have hqAgree : IsCovHeatKernelCurv S S.bracket T B q' :=
      IsFundamentalSolOn.congr_on_positiveSlab
        (fun _ ht => congrArg (covLapCurv S S.bracket) (hAgree ht)) hqShort
    exact (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hB.1.1 hB.1.2.1).2 q q' hq hqAgree

private theorem setLIntegral_Ioc_adjacent_le_of_antitoneOn {T U : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 2 * T) {f : ℝ → ℝ≥0∞}
    (hf : AntitoneOn f (Ioc 0 U)) :
    (∫⁻ t in Ioc T U, f t) ≤ ∫⁻ t in Ioc 0 T, f t := by
  have hTmem : T ∈ Ioc (0 : ℝ) U := ⟨hT, hTU⟩
  calc
    (∫⁻ t in Ioc T U, f t) ≤ ∫⁻ _ in Ioc T U, f T :=
      setLIntegral_mono' measurableSet_Ioc fun t ht =>
        hf hTmem ⟨hT.trans ht.1, ht.2⟩ ht.1.le
    _ = f T * ENNReal.ofReal (U - T) := by rw [setLIntegral_const, Real.volume_Ioc]
    _ ≤ f T * ENNReal.ofReal T :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ∫⁻ _ in Ioc (0 : ℝ) T, f T := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht =>
      hf ⟨ht.1, ht.2.trans hTU⟩ hTmem ht.2

private theorem gronwallFactor_congr_on_restart_horizon (S : YMHSetting n 𝔤 V)
    {T C₀ : ℝ} {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hAgree : EqOn B' B (Ioc 0 T)) :
    gronwallFactor C₀ (fun t => curvature S (B' t)) 0 T =
      gronwallFactor C₀ (fun t => curvature S (B t)) 0 T := by
  apply congrArg (ennrealExpMul C₀)
  rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hAgree ht]

/-- On a continuation of length at most the original horizon, curvature
monotonicity bounds the new Gronwall factor by the square of the old one. -/
theorem gronwallFactor_le_sq_of_restart_continuation (S : YMHSetting n 𝔤 V)
    {T U C₀ : ℝ} (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 2 * T) (hC₀ : 0 ≤ C₀)
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hB' : IsYMFlowOn S (Ioc 0 U) B')
    (hAgree : EqOn B' B (Ioc 0 T)) :
    gronwallFactor C₀ (fun t => curvature S (B' t)) 0 U ≤
      gronwallFactor C₀ (fun t => curvature S (B t)) 0 T ^ 2 := by
  let F (t : ℝ) := curvature S (B t)
  let F' (t : ℝ) := curvature S (B' t)
  have hLate : twoFormL1LinfNorm F' T U ≤ twoFormL1LinfNorm F' 0 T := by
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
    exact setLIntegral_Ioc_adjacent_le_of_antitoneOn hT hTU hU
      (Proofs.antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn S hB')
  have hOldGr : gronwallFactor C₀ F' 0 T = gronwallFactor C₀ F 0 T :=
    gronwallFactor_congr_on_restart_horizon S hAgree
  change gronwallFactor C₀ F' 0 U ≤ gronwallFactor C₀ F 0 T ^ 2
  rw [← gronwallFactor_mul_split C₀ F' hT.le hTU, ← hOldGr, pow_two]
  exact mul_le_mul' le_rfl (ennrealExpMul_mono_right hC₀ hLate)

private theorem curvNorm_congr_on_Ioc (S : YMHSetting n 𝔤 V)
    {s₀ T : ℝ} {B B' : ℝ → Torus2 → OneFormVal 𝔤}
    {G G' : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤} {k : ℕ}
    (hB : EqOn B' B (Ioc s₀ T)) (hG : EqOn G' G (Ioc s₀ T)) :
    curvNorm S B' G' s₀ T k = curvNorm S B G s₀ T k := by
  have hSup (t : ℝ) (ht : t ∈ Ioc s₀ T) (w : List (Fin 2)) (c : ℝ) :
      weightedTwoFormSup S B' G' w c s₀ t = weightedTwoFormSup S B G w c s₀ t := by
    have hWord (x : Torus2) :
        twoFormDerivativeWord S B' G' w t x = twoFormDerivativeWord S B G w t x := by
      funext i k
      change covariantDerivativeWord S.bracket (B' t) (fun z => G' t z i k) w x =
        covariantDerivativeWord S.bracket (B t) (fun z => G t z i k) w x
      rw [hB ht, hG ht]
    simp only [weightedTwoFormSup, hWord]
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  refine congrArg₂ (· + ·) (congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) ?_) ?_
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hSup t ht]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hSup t ht w _

/-- The loss factor on the original horizon is preserved by a background continuation. -/
theorem lossFactor_congr_on_restart_horizon (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hAgree : EqOn B' B (Ioc 0 T)) :
    lossFactor S C₀ ϰ T B' = lossFactor S C₀ ϰ T B := by
  unfold lossFactor
  rw [gronwallFactor_congr_on_restart_horizon S hAgree (C₀ := C₀),
    curvNorm_congr_on_Ioc S hAgree (fun t ht => by rw [hAgree ht]) (k := 100),
    curvNorm_congr_on_Ioc S hAgree (fun t ht => by rw [hAgree ht]) (k := 1)]

private theorem setLIntegral_Ioc_comp_half_le (f : ℝ → ℝ≥0∞) {T U : ℝ} (hU : U ≤ 2 * T) :
    (∫⁻ t in Ioc 0 U, f (t / 2)) ≤ 2 * ∫⁻ t in Ioc 0 T, f t := by
  have hc : (2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  have hMe : MeasurableEmbedding (fun t : ℝ => t * (2 : ℝ)⁻¹) :=
    (Homeomorph.mulRight₀ _ hc).isClosedEmbedding.measurableEmbedding
  have hSet : (fun t : ℝ => t * (2 : ℝ)⁻¹) ⁻¹' Ioc 0 (U / 2) = Ioc 0 U := by
    ext t
    simp only [mem_preimage, ← div_eq_mul_inv, mem_Ioc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (U / 2), f t ∂Measure.map (· * (2 : ℝ)⁻¹) volume := by
      rw [Measure.restrict_map hMe.measurable measurableSet_Ioc, hMe.lintegral_map, hSet]
      simp only [div_eq_mul_inv]
    _ = 2 * ∫⁻ t in Ioc 0 (U / 2), f t := by
      rw [Real.map_volume_mul_right hc, setLIntegral_smul_measure, inv_inv,
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, smul_eq_mul]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_right (by linarith)))

private theorem sq_weight_le_two_mul_at_half {U : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AntitoneOn f (Ioc 0 U)) {t : ℝ} (ht : t ∈ Ioc 0 U) :
    (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * f t) ^ (2 : ℝ) ≤
      2 * (ENNReal.ofReal ((t / 2) ^ (1 / 2 : ℝ)) * f (t / 2)) ^ (2 : ℝ) := by
  have hhalf : t / 2 ∈ Ioc 0 U := ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩
  have ofReal_sq (s : ℝ) (hs : 0 ≤ s) (a : ℝ≥0∞) :
      (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * a) ^ (2 : ℝ) = ENNReal.ofReal s * a ^ 2 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs _) (by norm_num),
      ← Real.rpow_mul hs, ENNReal.rpow_two]
    norm_num
  rw [ofReal_sq _ ht.1.le, ofReal_sq _ hhalf.1.le, ← mul_assoc, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (t / 2) = t by ring]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (hf hhalf ht (half_le_self ht.1.le)) 2)

/-- The order-zero curvature norm at most doubles when the horizon at most doubles. -/
theorem curvNorm_curvature_zero_le_two_mul_of_restart_window (S : YMHSetting n 𝔤 V)
    {T U : ℝ} (hU : U ≤ 2 * T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 U) B) :
    curvNorm S B (fun t => curvature S (B t)) 0 U 0 ≤
      2 * curvNorm S B (fun t => curvature S (B t)) 0 T 0 := by
  let f (t : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B t) x))
  let g (t : ℝ) := (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * f t) ^ (2 : ℝ)
  have hf : AntitoneOn f (Ioc 0 U) :=
    Proofs.antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn S hB
  have hNorm (s : ℝ) : curvNorm S B (fun t => curvature S (B t)) 0 s 0 =
      (∫⁻ t in Ioc 0 s, g t) ^ (1 / 2 : ℝ) + ∫⁻ t in Ioc 0 s, f t := by
    have hWords : covariantDerivativeWords 0 = [[]] := rfl
    rw [curvNorm_eq_Ioc, Finset.sum_range_one, hWords]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      zero_add, zero_div, weightedTwoFormSup, sub_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  rw [hNorm, hNorm, mul_add]
  refine add_le_add ?_ ?_
  · have hInt : (∫⁻ t in Ioc 0 U, g t) ≤ 4 * ∫⁻ t in Ioc 0 T, g t := calc
        _ ≤ ∫⁻ t in Ioc 0 U, 2 * g (t / 2) :=
          setLIntegral_mono' measurableSet_Ioc fun _ ht => sq_weight_le_two_mul_at_half hf ht
        _ = 2 * ∫⁻ t in Ioc 0 U, g (t / 2) :=
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
        _ ≤ 2 * (2 * ∫⁻ t in Ioc 0 T, g t) :=
          mul_le_mul' le_rfl (setLIntegral_Ioc_comp_half_le g hU)
        _ = _ := by rw [← mul_assoc]; norm_num
    refine (ENNReal.rpow_le_rpow hInt (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hRoot : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num,
        ← ENNReal.rpow_mul]
      norm_num
    rw [hRoot]
  · refine (setLIntegral_mono' measurableSet_Ioc fun t (ht : t ∈ Ioc (0 : ℝ) U) =>
      hf ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩ ht (half_le_self ht.1.le)).trans ?_
    exact setLIntegral_Ioc_comp_half_le f hU

private theorem setLIntegral_Ioc_le_prior_add_mul {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {f g : ℝ → ℝ≥0∞}
    (hcmp : ∀ t ∈ Ioc T U, f t ≤ c * g t) :
    (∫⁻ t in Ioc 0 U, f t) ≤ (∫⁻ t in Ioc 0 T, f t) + c * ∫⁻ t in Ioc 0 U, g t := by
  have hd : Disjoint (Ioc (0 : ℝ) T) (Ioc T U) :=
    Set.disjoint_left.mpr fun _ ht ht' => not_le.mpr ht'.1 ht.2
  have hSplit : (∫⁻ t in Ioc 0 U, f t) =
      (∫⁻ t in Ioc 0 T, f t) + ∫⁻ t in Ioc T U, f t := by
    rw [← Ioc_union_Ioc_eq_Ioc hT hTU, lintegral_union measurableSet_Ioc hd]
  rw [hSplit]
  refine add_le_add le_rfl ?_
  calc
    (∫⁻ t in Ioc T U, f t) ≤ ∫⁻ t in Ioc T U, c * g t :=
      setLIntegral_mono' measurableSet_Ioc hcmp
    _ = c * ∫⁻ t in Ioc T U, g t := lintegral_const_mul' _ _ hc
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_left hT))

/-- Split the curvature norm at a restart time, retaining the original time weights. -/
theorem curvNorm_le_prior_add_mul_of_restart_window (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (G H : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)
    {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcmp : ∀ (w : List (Fin 2)) (p : ℝ) (t : ℝ), t ∈ Ioc T U →
      weightedTwoFormSup S B G w p 0 t ≤ c * weightedTwoFormSup S B H w p 0 t)
    (k : ℕ) : curvNorm S B G 0 U k ≤ curvNorm S B G 0 T k + c * curvNorm S B H 0 U k := by
  let term (J : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s : ℝ) (j : ℕ) (w : List (Fin 2)) :=
    (∫⁻ t in Ioc 0 s, weightedTwoFormSup S B J w (((j : ℝ) + 1) / 2) 0 t ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) + ∫⁻ t in Ioc 0 s, weightedTwoFormSup S B J w ((j : ℝ) / 2) 0 t
  have hWord (j : ℕ) (w : List (Fin 2)) :
      term G U j w ≤ term G T j w + c * term H U j w := by
    let f (t : ℝ) := weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) 0 t
    let g (t : ℝ) := weightedTwoFormSup S B H w (((j : ℝ) + 1) / 2) 0 t
    have hSq (t : ℝ) (ht : t ∈ Ioc T U) : f t ^ (2 : ℝ) ≤ c ^ (2 : ℝ) * g t ^ (2 : ℝ) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.rpow_le_rpow (hcmp w _ t ht) (by norm_num)
    have hL2 := setLIntegral_Ioc_le_prior_add_mul hT hTU
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc) hSq
    have hRoot := (ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hRoot
    have hL1 := setLIntegral_Ioc_le_prior_add_mul hT hTU hc (hcmp w ((j : ℝ) / 2))
    dsimp only [term]
    rw [mul_add, ← add_add_add_comm]
    exact add_le_add hRoot hL1
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc, curvNorm_eq_Ioc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((covariantDerivativeWords j).map (term G U j)).sum ≤
      ((covariantDerivativeWords j).map fun w => term G T j w + c * term H U j w).sum :=
    List.sum_le_sum fun w _ => hWord j w
  simpa only [List.sum_map_add, List.sum_map_mul_left, term] using hj

private theorem weightedCurvatureNorm_le_of_restart_window (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {e T U : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 2 * T) :
    let F := fun t => curvature S (B t)
    let G := fun (t : ℝ) x i j => t ^ (-e) • F t x i j
    ENNReal.ofReal (U ^ e) * curvNorm S B G 0 U 1 ≤
      2 * (ENNReal.ofReal (T ^ e) * curvNorm S B G 0 T 1) + 2 * curvNorm S B F 0 U 1 := by
  intro F G
  have hSplit : curvNorm S B G 0 U 1 ≤
      curvNorm S B G 0 T 1 + ENNReal.ofReal (T ^ (-e)) * curvNorm S B F 0 U 1 := by
    refine curvNorm_le_prior_add_mul_of_restart_window S B G F hT.le hTU
      ENNReal.ofReal_ne_top (fun w p t ht => ?_) 1
    change weightedTwoFormSup S B (fun t x i j => t ^ (-e) • curvature S (B t) x i j)
      w p 0 t ≤ _
    rw [weightedTwoFormSup_rpow_smul_curvature S B _ w p (hT.trans ht.1).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hT ht.1.le (neg_nonpos.mpr he))) le_rfl
  have hScale : ENNReal.ofReal (U ^ e) ≤ 2 * ENNReal.ofReal (T ^ e) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      U ^ e ≤ (2 * T) ^ e := Real.rpow_le_rpow (hT.le.trans hTU) hU he
      _ = (2 : ℝ) ^ e * T ^ e := Real.mul_rpow (by norm_num) hT.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) he₁) (Real.rpow_nonneg hT.le _)
  have hWeight : ENNReal.ofReal (U ^ e) * ENNReal.ofReal (T ^ (-e)) ≤ 2 := by
    refine (mul_le_mul' hScale le_rfl).trans_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), Real.rpow_neg hT.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hT e).ne', ENNReal.ofReal_one, mul_one]
  refine (mul_le_mul' le_rfl hSplit).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul' hScale le_rfl) (mul_le_mul' hWeight le_rfl)

private theorem restartLoss_le_of_polynomial_curvature {m : ℕ} (hm : 1 ≤ m) {D : ℝ} (hD : 0 ≤ D)
    {L p x y v grT grU : ℝ≥0∞} (hp : 1 ≤ p) (hy : y ≤ p) (hgr : 1 ≤ grT)
    (hOld : grT * p ^ 100 ≤ L) (hGr : grU ≤ grT ^ 2)
    (hX : x ≤ ENNReal.ofReal D * p ^ m) (hY : v ≤ 2 * y + 2 * x) :
    grU * (1 + x + v) ^ 100 ≤ ENNReal.ofReal ((3 + 3 * D) ^ 100) * L ^ (m + 2) := by
  let K := 3 + 3 * D
  have hK : 0 ≤ K := by positivity
  have hK' : ENNReal.ofReal K = 3 + 3 * ENNReal.ofReal D := by
    dsimp only [K]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have hPm : p ≤ p ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hp hm
  have hNew : 1 + x + v ≤ ENNReal.ofReal K * p ^ m := by
    calc
      _ ≤ 1 + x + (2 * y + 2 * x) := add_le_add le_rfl hY
      _ ≤ p ^ m + ENNReal.ofReal D * p ^ m +
          (2 * p ^ m + 2 * (ENNReal.ofReal D * p ^ m)) :=
        add_le_add (add_le_add (one_le_pow₀ hp) hX)
          (add_le_add (mul_le_mul' le_rfl (hy.trans hPm)) (mul_le_mul' le_rfl hX))
      _ = _ := by rw [hK']; ring
  have hGrL : grT ≤ L := calc
    _ ≤ grT * p ^ 100 := le_mul_of_one_le_right' (one_le_pow₀ hp)
    _ ≤ L := hOld
  have hPL : p ^ 100 ≤ L := calc
    _ ≤ grT * p ^ 100 := le_mul_of_one_le_left' hgr
    _ ≤ L := hOld
  have hPower : (1 + x + v) ^ 100 ≤ (ENNReal.ofReal K) ^ 100 * L ^ m := by
    calc
      _ ≤ (ENNReal.ofReal K * p ^ m) ^ 100 := pow_le_pow_left' hNew _
      _ = (ENNReal.ofReal K) ^ 100 * (p ^ 100) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 100]
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hPL _)
  calc
    _ ≤ L ^ 2 * ((ENNReal.ofReal K) ^ 100 * L ^ m) :=
      mul_le_mul' (hGr.trans (pow_le_pow_left' hGrL 2)) hPower
    _ = (ENNReal.ofReal K) ^ 100 * L ^ (m + 2) := by rw [pow_add]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_pow hK]

private theorem exists_lossFactor_le_rpow_neg_mul_of_curvature_bound (S : YMHSetting n 𝔤 V)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C)
    (hCurv : ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < U → U ≤ 1 → IsYMFlowOn S (Ioc 0 U) B →
      let F := fun t => curvature S (B t)
      let x := curvNorm S B F 0 U 0
      curvNorm S B F 0 U 100 ≤ ENNReal.ofReal C * (x + x ^ m)) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {C₀ ϰ δ T U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        0 ≤ C₀ → roughDataWeightOf ϰ ≤ 1 → 0 < T → T ≤ U → U ≤ 2 * T → U ≤ 1 →
        IsYMFlowOn S (Ioc 0 U) B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-δ)) →
        lossFactor S C₀ ϰ U B ≤ ENNReal.ofReal (K * T ^ (-(((m + 2 : ℕ) : ℝ) * δ))) := by
  let D : ℝ := C * (2 + (2 : ℝ) ^ m)
  let K : ℝ := 3 + 3 * D
  have hD : 0 ≤ D := by positivity
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 3).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hD))
  refine ⟨K ^ 100, one_le_pow₀ hK, ?_⟩
  intro C₀ ϰ δ T U B hC₀ hWeight hT hTU hU hU₁ hB hLoss
  let F := fun t => curvature S (B t)
  let e := (1 - roughDataWeightOf ϰ) / 2
  let G := fun (t : ℝ) x i j => t ^ (-e) • F t x i j
  let X (s : ℝ) := curvNorm S B F 0 s 100
  let Y (s : ℝ) := ENNReal.ofReal (s ^ e) * curvNorm S B G 0 s 1
  let P (s : ℝ) := 1 + X s + Y s
  let Gr (s : ℝ) := gronwallFactor C₀ F 0 s
  let L := ENNReal.ofReal (T ^ (-δ))
  have he : 0 ≤ e := by dsimp only [e]; linarith
  have he₁ : e ≤ 1 := by
    have hw : 0 ≤ roughDataWeightOf ϰ := by
      rw [roughDataWeightOf, kappaOf]
      exact mul_nonneg (by norm_num) ((by decide : Even (64 : ℕ)).pow_nonneg ϰ)
    dsimp only [e]
    linarith
  rw [lossFactor, neg_div] at hLoss ⊢
  change Gr T * (P T) ^ 100 ≤ L at hLoss
  change Gr U * (P U) ^ 100 ≤ _
  have hP : 1 ≤ P T := by dsimp only [P]; rw [add_assoc]; exact le_self_add
  have hPm : P T ≤ (P T) ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hP hm
  have hXT : X T ≤ P T := by dsimp only [P]; exact le_add_right (le_add_left le_rfl)
  have hYT : Y T ≤ P T := by dsimp only [P]; exact le_add_left le_rfl
  have hx : curvNorm S B F 0 U 0 ≤ 2 * P T :=
    (curvNorm_curvature_zero_le_two_mul_of_restart_window S hU hB).trans
      (mul_le_mul' le_rfl ((curvNorm_mono_k S B F 0 T (Nat.zero_le 100)).trans hXT))
  have hX : X U ≤ ENNReal.ofReal D * (P T) ^ m := by
    have hD' : ENNReal.ofReal D = ENNReal.ofReal C * (2 + (2 : ℝ≥0∞) ^ m) := by
      dsimp only [D]
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_pow (by norm_num) m, ENNReal.ofReal_ofNat]
    calc
      X U ≤ ENNReal.ofReal C * (curvNorm S B F 0 U 0 + (curvNorm S B F 0 U 0) ^ m) :=
        hCurv (hT.trans_le hTU) hU₁ hB
      _ ≤ ENNReal.ofReal C * (2 * (P T) ^ m + (2 * P T) ^ m) :=
        mul_le_mul' le_rfl (add_le_add (hx.trans (mul_le_mul' le_rfl hPm)) (pow_le_pow_left' hx m))
      _ = _ := by rw [hD', mul_pow, mul_assoc, add_mul]
  have hY : Y U ≤ 2 * Y T + 2 * X U :=
    (weightedCurvatureNorm_le_of_restart_window S B he he₁ hT hTU hU).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (curvNorm_mono_k S B F 0 U (by decide))))
  have hGr : 1 ≤ Gr T := one_le_gronwallFactor hC₀ _ _ _
  have hGrU : Gr U ≤ (Gr T) ^ 2 :=
    gronwallFactor_le_sq_of_restart_continuation S hT hTU hU hC₀ hB fun _ _ => rfl
  have hExp : L ^ (m + 2) = ENNReal.ofReal (T ^ (-(((m + 2 : ℕ) : ℝ) * δ))) := by
    dsimp only [L]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hT.le _) (m + 2),
      ← Real.rpow_mul_natCast hT.le]
    congr 2
    ring
  calc
    Gr U * (P U) ^ 100 ≤ ENNReal.ofReal (K ^ 100) * L ^ (m + 2) :=
      restartLoss_le_of_polynomial_curvature hm hD hP hYT hGr hLoss hGrU hX hY
    _ = _ := by rw [hExp, ← ENNReal.ofReal_mul (by positivity)]

/-- Extending the background up to twice its original horizon increases the loss bound
by a uniform factor and a fixed multiple of the loss exponent (TeX L13484–13488). -/
theorem exists_lossFactor_le_rpow_neg_mul_of_restart_window (S : YMHSetting n 𝔤 V) :
    ∃ A : ℕ, 0 < A ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ {C₀ ϰ δ T U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        0 ≤ C₀ → roughDataWeightOf ϰ ≤ 1 → 0 < T → T ≤ U → U ≤ 2 * T → U ≤ 1 →
        IsYMFlowOn S (Ioc 0 U) B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-δ)) →
        lossFactor S C₀ ϰ U B ≤ ENNReal.ofReal (K * T ^ (-((A : ℝ) * δ))) := by
  obtain ⟨C, hC, hCurv⟩ := exists_curvNorm_curvature_le_factorial S 100
  exact ⟨(100 + 1).factorial + 2, Nat.succ_pos _,
    exists_lossFactor_le_rpow_neg_mul_of_curvature_bound S (Nat.factorial_pos _) hC hCurv⟩

private theorem rpow_neg_mul_le_of_restart_window {A : ℕ} {δ T U : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hU : 0 < U) (hUT : U ≤ 2 * T) :
    T ^ (-((A : ℝ) * δ)) ≤ (2 : ℝ) ^ A * U ^ (-((A : ℝ) * δ)) := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hδA : (A : ℝ) * δ ≤ A := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁ hA
  calc
    T ^ (-((A : ℝ) * δ)) ≤ (U / 2) ^ (-((A : ℝ) * δ)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hU) (by linarith) (neg_nonpos.mpr (mul_nonneg hA hδ))
    _ = U ^ (-((A : ℝ) * δ)) / (2 : ℝ) ^ (-((A : ℝ) * δ)) :=
      Real.div_rpow hU.le (by norm_num : (0 : ℝ) ≤ 2) _
    _ = (2 : ℝ) ^ ((A : ℝ) * δ) * U ^ (-((A : ℝ) * δ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδA)
      (Real.rpow_nonneg hU.le _)

/-- The loss bound at the enlarged horizon holds for any continuation of the original
background, including the one used for kernel agreement. -/
theorem exists_lossFactor_bound_of_restart_continuation (S : YMHSetting n 𝔤 V) :
    ∃ A : ℕ, 0 < A ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ {C₀ ϰ δ T U : ℝ} {B B' : ℝ → Torus2 → OneFormVal 𝔤},
        0 ≤ C₀ → roughDataWeightOf ϰ ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 < T → T ≤ U →
        U ≤ 2 * T → U ≤ 1 → IsYMFlowOn S (Ioc 0 U) B' → EqOn B' B (Ioc 0 T) →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-δ)) →
        lossFactor S C₀ ϰ U B' ≤ ENNReal.ofReal (K * U ^ (-((A : ℝ) * δ))) := by
  obtain ⟨A, hA, K, hK, hBound⟩ := exists_lossFactor_le_rpow_neg_mul_of_restart_window S
  refine ⟨A, hA, K * (2 : ℝ) ^ A,
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)), ?_⟩
  intro C₀ ϰ δ T U B B' hC₀ hϰ hδ hδ₁ hT hTU hU hU₁ hB' hAgree hLoss
  have hOld : lossFactor S C₀ ϰ T B' ≤ ENNReal.ofReal (T ^ (-δ)) := by
    rw [lossFactor_congr_on_restart_horizon S hAgree]
    exact hLoss
  refine (hBound hC₀ hϰ hT hTU hU hU₁ hB' hOld).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_neg_mul_le_of_restart_window hδ hδ₁ (hT.trans_le hTU) hU)
    (zero_le_one.trans hK)

/-- A fixed increase of the loss exponent preserves its smallness relative to `κ`. -/
theorem eventually_mul_deltaLossOf_lt_mul_kappaOf (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), (A : ℝ) * deltaLossOf ϰ < c * kappaOf ϰ := by
  let f (ϰ : ℝ) := (A : ℝ) * ϰ ^ (192 : ℕ)
  have hCont : ContinuousAt f 0 := by fun_prop
  have hSmall : ∀ᶠ ϰ in 𝓝 (0 : ℝ), f ϰ < c :=
    hCont.tendsto (Iio_mem_nhds (by simpa [f] using hc))
  filter_upwards [self_mem_nhdsWithin, hSmall.filter_mono nhdsWithin_le_nhds] with ϰ hϰ hϰSmall
  have hϰPos : 0 < ϰ := hϰ
  rw [deltaLossOf, kappaOf]
  calc
    _ = f ϰ * ϰ ^ (64 : ℕ) := by
      change (A : ℝ) * ϰ ^ (256 : ℕ) = ((A : ℝ) * ϰ ^ (192 : ℕ)) * ϰ ^ (64 : ℕ)
      rw [mul_assoc, ← pow_add]
    _ < _ := mul_lt_mul_of_pos_right hϰSmall (pow_pos hϰPos _)

end YangMillsGlobal

end
