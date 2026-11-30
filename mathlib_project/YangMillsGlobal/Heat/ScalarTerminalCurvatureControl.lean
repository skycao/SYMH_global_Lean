/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureNormTransfer
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Scalar terminal kernel control in the frozen curvature norm

The terminal-word energy estimate uses the independent curvature component
in dimension two. The source bound at L4339–4346 measures the ordered
derivatives in the two-form norm. The closed-source terminal-word Gaussian
estimate extends this bound to the smooth source trace (L4333–4346 and L4859).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem sqrt_list_sum_sq_le_sum {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt ((L.map fun i => f i ^ 2).sum) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hL : 0 ≤ (L.map f).sum := List.sum_nonneg fun _ hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hf j
    simp only [List.map_cons, List.sum_cons]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hf i) hL, ?_⟩
    nlinarith [(Real.sqrt_le_iff.mp ih).2, mul_nonneg (hf i) hL]

private theorem ofReal_list_sum_map {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (L.map f).sum = (L.map fun i => ENNReal.ofReal (f i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hL : 0 ≤ (L.map f).sum := List.sum_nonneg fun _ hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hf j
    simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf i) hL, ih]

variable {n : ℕ} {𝔨 E V : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar curvature rate at an ordered derivative level is bounded by
the corresponding sum of two-form norms used in `curvNorm`. -/
theorem scalarWordCurvatureRate_le_twoFormNorm_sum
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (i : ℕ) (r : ℝ) (z : Torus2) :
    scalarWordCurvatureRate S act (B r) i z ≤
      (4 * ‖act.toContinuousBilinearMap‖) *
        ((covariantDerivativeWords i).map fun w =>
          twoFormNorm (twoFormDerivativeWord S B (fun u => curvature S (B u)) w r z)).sum := by
  simp only [scalarWordCurvatureRate, covariantWordEnergy,
    twoFormNorm_twoFormDerivativeWord_curvature]
  exact mul_le_mul_of_nonneg_left
    (sqrt_list_sum_sq_le_sum _ _ (fun _ => norm_nonneg _)) (by positivity)

private theorem ofReal_mul_scalarWordCurvatureSup_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (i : ℕ) (c : ℝ) {s r : ℝ} (hsr : s ≤ r) :
    ENNReal.ofReal ((r - s) ^ c * scalarWordCurvatureSup S act B i r) ≤
      ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
        ((covariantDerivativeWords i).map fun w =>
          weightedTwoFormSup S B (fun u => curvature S (B u)) w c s r).sum := by
  let C := 4 * ‖act.toContinuousBilinearMap‖
  let Q (w : List (Fin 2)) (z : Torus2) :=
    twoFormNorm (twoFormDerivativeWord S B (fun u => curvature S (B u)) w r z)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ (w : List (Fin 2)) (z : Torus2) : 0 ≤ Q w z := Real.sqrt_nonneg _
  have hSup : ENNReal.ofReal (scalarWordCurvatureSup S act B i r) ≤
      ENNReal.ofReal C * ((covariantDerivativeWords i).map fun w =>
        ⨆ z, ENNReal.ofReal (Q w z)).sum := by
    unfold scalarWordCurvatureSup
    refine (ofReal_iSup_le_iSup_ofReal _).trans (iSup_le fun z => ?_)
    rw [Real.norm_of_nonneg (by unfold scalarWordCurvatureRate; positivity)]
    have hRate := ENNReal.ofReal_le_ofReal
      (scalarWordCurvatureRate_le_twoFormNorm_sum S act B i r z)
    refine hRate.trans ?_
    change ENNReal.ofReal (C * ((covariantDerivativeWords i).map fun w => Q w z).sum) ≤ _
    rw [ENNReal.ofReal_mul hC, ofReal_list_sum_map _ _ (fun w => hQ w z)]
    exact mul_le_mul_of_nonneg_left
      (List.sum_le_sum fun w _ => le_iSup (fun x : Torus2 => ENNReal.ofReal (Q w x)) z)
      zero_le
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hsr) _)]
  refine (mul_le_mul_of_nonneg_left hSup (zero_le : 0 ≤ ENNReal.ofReal ((r - s) ^ c))).trans_eq ?_
  simp only [weightedTwoFormSup, List.sum_map_mul_left, Q, C]
  ac_rfl

private theorem lintegral_list_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (l : List ι) {f : ι → α → ℝ≥0∞} (hf : ∀ w ∈ l, AEMeasurable (f w) μ) :
    ∫⁻ x, (l.map fun w => f w x).sum ∂μ ≤ (l.map fun w => ∫⁻ x, f w x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [lintegral_add_left' (hf a List.mem_cons_self)]
    exact add_le_add le_rfl (ih fun w hw => hf w (List.mem_cons_of_mem _ hw))

private theorem list_sum_map_le_add_left {ι : Type*} (l : List ι) (X Y : ι → ℝ≥0∞) :
    (l.map Y).sum ≤ (l.map fun w => X w + Y w).sum :=
  List.sum_le_sum fun _ _ => le_add_self

private theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    Real.sqrt x ^ i = x ^ ((i : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
  congr 1
  ring

private theorem scalarWordCurvatureSup_nonneg (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (i : ℕ) (r : ℝ) :
    0 ≤ scalarWordCurvatureSup S act B i r := by
  unfold scalarWordCurvatureSup
  exact Real.iSup_nonneg fun _ => norm_nonneg _

/-- Order `i` (weighted `L¹`), any weight exponent `c`; one measurability hypothesis per word. -/
private theorem ofReal_integral_rpow_mul_scalarWordCurvatureSup_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨)
    (i : ℕ) {c s t : ℝ} (hst : s ≤ t)
    (hm : ∀ w ∈ covariantDerivativeWords i, AEMeasurable
      (fun r => weightedTwoFormSup S B (fun t => curvature S (B t)) w c s r)
      (volume.restrict (Icc s t))) :
    ENNReal.ofReal (∫ r in s..t, (r - s) ^ c * scalarWordCurvatureSup S act B i r) ≤
      ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
        ((covariantDerivativeWords i).map fun w =>
          ∫⁻ r in Icc s t, weightedTwoFormSup S B (fun t => curvature S (B t)) w c s r).sum := by
  refine (ofReal_intervalIntegral_le_lintegral hst fun r hr =>
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 hr.1.le) c)
      (scalarWordCurvatureSup_nonneg S act B i r)).trans ?_
  refine (setLIntegral_mono' measurableSet_Icc fun r hr =>
    ofReal_mul_scalarWordCurvatureSup_le S act B i c hr.1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (lintegral_list_sum_le _ hm) zero_le

/-- Order zero (weighted `L²`): the single word `[]`, so no measurability is needed. -/
private theorem ofReal_sqrt_integral_scalarWordCurvatureSup_zero_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨)
    {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal (Real.sqrt (∫ r in s..t, (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2)) ≤
      ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
        (∫⁻ r in Icc s t, weightedTwoFormSup S B (fun t => curvature S (B t)) [] (1 / 2) s r ^
          (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hI0 : 0 ≤ ∫ r in s..t, (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2 :=
    intervalIntegral.integral_nonneg hst fun r hr => mul_nonneg (sub_nonneg.2 hr.1) (sq_nonneg _)
  have hpt : ∀ r ∈ Icc s t,
      ENNReal.ofReal ((r - s) * scalarWordCurvatureSup S act B 0 r ^ 2) ≤
        ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) ^ (2 : ℝ) *
          weightedTwoFormSup S B (fun t => curvature S (B t)) [] (1 / 2) s r ^ (2 : ℝ) := by
    intro r hr
    have h1 := ofReal_mul_scalarWordCurvatureSup_le S act B 0 (1 / 2) hr.1
    simp only [covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h1
    have hw0 : 0 ≤ (r - s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.2 hr.1) _
    have heq : (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2 =
        ((r - s) ^ (1 / 2 : ℝ) * scalarWordCurvatureSup S act B 0 r) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (sub_nonneg.2 hr.1)]
    rw [heq, ← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hw0 (scalarWordCurvatureSup_nonneg S act B 0 r)) (by norm_num),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  calc ENNReal.ofReal (Real.sqrt (∫ r in s..t, (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2))
      = ENNReal.ofReal (∫ r in s..t, (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2) ^
          (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num)]
    _ ≤ (∫⁻ r in Icc s t, ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) ^ (2 : ℝ) *
          weightedTwoFormSup S B (fun t => curvature S (B t)) [] (1 / 2) s r ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow ((ofReal_intervalIntegral_le_lintegral hst fun r hr =>
          mul_nonneg (sub_nonneg.2 hr.1.le) (sq_nonneg _)).trans
            (setLIntegral_mono' measurableSet_Icc hpt)) (by norm_num)
    _ = _ := by
        rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- Integrated comparison: `N_k ≤ 4‖act‖ · 𝓕_{[s,t],k-1}(F_B)` in `[0, ∞]`. -/
private theorem ofReal_scalarTerminalWordCurvatureControl_le_curvNorm
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨)
    {s t : ℝ} (hst : s ≤ t) (k : ℕ)
    (hm : ∀ i ∈ Finset.Ico 1 k, ∀ w ∈ covariantDerivativeWords i, AEMeasurable
      (fun r => weightedTwoFormSup S B (fun t => curvature S (B t)) w ((i : ℝ) / 2) s r)
      (volume.restrict (Icc s t))) :
    ENNReal.ofReal (scalarTerminalWordCurvatureControl S act B s t k) ≤
      ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
        curvNorm S B (fun t => curvature S (B t)) s t (k - 1) := by
  have hnn (i : ℕ) :
      0 ≤ ∫ r in s..t, Real.sqrt (r - s) ^ i * scalarWordCurvatureSup S act B i r :=
    intervalIntegral.integral_nonneg hst fun r _ =>
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (scalarWordCurvatureSup_nonneg S act B i r)
  have hTi : ∀ i ∈ Finset.Ico 1 k,
      ENNReal.ofReal (∫ r in s..t, Real.sqrt (r - s) ^ i * scalarWordCurvatureSup S act B i r) ≤
        ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
          ((covariantDerivativeWords i).map fun w => ∫⁻ r in Icc s t,
            weightedTwoFormSup S B (fun t => curvature S (B t)) w ((i : ℝ) / 2) s r).sum := by
    intro i hi
    have hcongr : (∫ r in s..t, Real.sqrt (r - s) ^ i * scalarWordCurvatureSup S act B i r) =
        ∫ r in s..t, (r - s) ^ ((i : ℝ) / 2) * scalarWordCurvatureSup S act B i r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hst] at hr
      rw [sqrt_pow_eq_rpow (sub_nonneg.2 hr.1)]
    rw [hcongr]
    exact ofReal_integral_rpow_mul_scalarWordCurvatureSup_le S act B i hst (hm i hi)
  unfold scalarTerminalWordCurvatureControl
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => hnn i),
    ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i]
  refine (add_le_add (ofReal_sqrt_integral_scalarWordCurvatureSup_zero_le S act B hst)
    (Finset.sum_le_sum hTi)).trans ?_
  rw [← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hsub : Finset.Ico 1 k ⊆ Finset.Ico (0 + 1) (k - 1 + 1) :=
    Finset.Ico_subset_Ico (by norm_num) (by omega)
  rw [curvNorm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k - 1 + 1)]
  refine add_le_add ?_ (le_trans ?_ (Finset.sum_le_sum_of_subset hsub))
  · simp only [covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_zero, zero_add, zero_div]
    exact le_self_add
  · exact Finset.sum_le_sum fun i _ => list_sum_map_le_add_left _ _ _

/-- Measurability of every word profile on a positive-time slab of a YM flow. -/
private theorem aemeasurable_weightedTwoFormSup_curvature_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (htT : t ≤ T)
    (w : List (Fin 2)) (c : ℝ) :
    AEMeasurable (fun r => weightedTwoFormSup S B (fun t => curvature S (B t)) w c s r)
      (volume.restrict (Icc s t)) := by
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc s t ×ˢ univ) :=
    hB.1.mono (prod_mono (fun r hr => ⟨hs.trans_le hr.1, hr.2.trans htT⟩) subset_rfl)
  have hF := Proofs.contDiffOn_curvature_torusLift S hst (m := (⊤ : ℕ∞)) (by simpa using hB') 0 1
  have hW := Proofs.contDiffOn_covariantDerivativeWord S.bracket hst hB'
    (u := fun r z => curvature S (B r) z 0 1) hF w
  refine aemeasurable_weightedTwoFormSup_of_continuousOn fun x => ?_
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  simp only [twoFormNorm_twoFormDerivativeWord_curvature]
  exact (hW.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun r hr => ⟨hr, mem_univ _⟩).norm

/-- On a positive smooth slab, the terminal word control is bounded by the
frozen curvature norm of order `k - 1`, with the bilinear action factor. -/
theorem ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s t T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (htT : t ≤ T) (k : ℕ) :
    ENNReal.ofReal (scalarTerminalWordCurvatureControl S act B s t k) ≤
      ENNReal.ofReal (4 * ‖act.toContinuousBilinearMap‖) *
        curvNorm S B (fun t => curvature S (B t)) s t (k - 1) :=
  ofReal_scalarTerminalWordCurvatureControl_le_curvNorm S act B hst.le k
    fun _ _ w _ => aemeasurable_weightedTwoFormSup_curvature_of_isYMFlowOn S hB hs hst htT w _

/-- The all-orders terminal Gaussian bound for the actual scalar kernel,
with the curvature loss measured by the frozen norm (L4339–4346). -/
theorem exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ((∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
      ENNReal.ofReal ‖covariantDerivativeKernelWord act (B t) (p s y t) w x‖ ≤
        ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) s t (k - 1) ^ k) *
          ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
            Real.sqrt (t - s) ^ (k + 2))) := by
  obtain ⟨C, hC, hK⟩ := Proofs.exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔨) (E := E) (V := V) (n := n) k
  let c := 4 * ‖act.toContinuousBilinearMap‖
  let D := max 1 (c ^ k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro hLie hSkew s t T B hB p hp hs hst ht hlag y x w hw
  let M := curvNorm S B (fun r => curvature S (B r)) s t (k - 1)
  let N := scalarTerminalWordCurvatureControl S act B s t k
  let G := Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / Real.sqrt (t - s) ^ (k + 2)
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k).1
  have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal c * M :=
    ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn S act hB hs hst ht k
  have hBound : ‖covariantDerivativeKernelWord act (B t) (p s y t) w x‖ ≤ C * (1 + N ^ k) * G := by
    simpa only [N, G, mul_div_assoc] using hK S act hLie hSkew hB hp hs hst ht hlag y x w hw
  have hBoundENN := ENNReal.ofReal_le_ofReal hBound
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le (by positivity)), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_add zero_le_one (pow_nonneg hN _), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hN] at hBoundENN
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 (c ^ k))
  have hPow : ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * M ^ k := by
    calc
      _ ≤ (ENNReal.ofReal c * M) ^ k := pow_le_pow_left' hControl k
      _ = ENNReal.ofReal (c ^ k) * M ^ k := by rw [mul_pow, ENNReal.ofReal_pow hc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right 1 (c ^ k)))
        zero_le
  have hGain : 1 + ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * (1 + M ^ k) := by
    rw [mul_add, mul_one]
    exact add_le_add hOne hPow
  calc
    _ ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal N ^ k) * ENNReal.ofReal G := hBoundENN
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal D * (1 + M ^ k)) *
        ENNReal.ofReal G := by gcongr
    _ = _ := by rw [← mul_assoc (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le]

namespace Proofs

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

private theorem continuousOn_scalarClosedSource_terminalKernelWord
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a : ℝ} (ha : 0 < a)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {K : ℝ → Torus2 → Torus2 → E →L[ℝ] E}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => K q.1 (torusProj q.2.1) (torusProj q.2.2))
      (Icc 0 a ×ˢ univ)) (y x : Torus2) (w : List (Fin 2)) :
    ContinuousOn (fun r => covariantDerivativeKernelWord act A (K r y) w x) (Icc 0 a) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj η) (torusProj q.2)) (Icc 0 a ×ˢ univ) :=
    hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      (fun _ hq => ⟨hq.1, mem_univ _⟩)
  have hBackground : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => A (torusProj q.2)) (Icc 0 a ×ˢ univ) :=
    (hA.comp contDiff_snd).contDiffOn
  apply continuousOn_clm_apply.mpr
  intro v
  let u (r : ℝ) (z : Torus2) := K r (torusProj η) z v
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc 0 a ×ˢ univ) := hSlice.clm_apply contDiffOn_const
  have hWord := contDiffOn_covariantDerivativeWord act ha (B := fun _ => A) (u := u)
    hBackground hu w
  refine (hWord.continuousOn.comp (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
    (fun _ hr => ⟨hr, mem_univ _⟩)).congr ?_
  intro r hr
  exact covariantDerivativeKernelWord_apply_of_contDiff act hA
    (contDiff_torusLift_slice (f := fun r => K r (torusProj η)) hSlice hr) w (torusProj ξ) v

/-- Internal (L4333–4346 and L4859). Use `exists_covHeatKernel_closed_source_joint`
and pass the positive-source Gaussian to the trace of each smooth terminal word.
Compare the curvature norms by `curvNorm_mono_interval` before the limit. -/
theorem exists_covHeatKernel_closed_source_terminalWord_gaussian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b T : ℝ}, 0 < a → a < b → b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
        ∀ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K q.1 (torusProj q.2.1) (torusProj q.2.2)) (Icc 0 a ×ˢ univ) →
          (∀ r ∈ Ioc 0 a, ∀ y x, K r y x = p r y b x) →
          ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
            ENNReal.ofReal ‖covariantDerivativeKernelWord act (B b) (K 0 y) w x‖ ≤
              ENNReal.ofReal C *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 b (k - 1) ^ k) *
                ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (16 * b)) /
                  Real.sqrt b ^ (k + 2)) := by
  obtain ⟨C, hC, hBound⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act k
  refine ⟨C, hC, ?_⟩
  intro a b T ha hab hbT hb₁ B hB p hp K hK hAgree y x w hw
  have hb : 0 < b := ha.trans hab
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self subset_rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B b ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hb.le, hbT⟩
  have hWord := continuousOn_scalarClosedSource_terminalKernelWord act ha hA hK y x w
  have hLeft := (hWord 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
    (nhdsWithin_mono _ Ioc_subset_Icc_self)
  let G (d : ℝ) := Real.exp (-(dist x y) ^ 2 / (16 * d)) / Real.sqrt d ^ (k + 2)
  let M := ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) 0 b (k - 1) ^ k)
  have hLag : Tendsto (fun r : ℝ => b - r) (𝓝[Ioc 0 a] 0) (𝓝 b) := by
    have h : Continuous (fun r : ℝ => b - r) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (h.continuousAt (x := 0)).continuousWithinAt.tendsto
  have hG : ContinuousAt G b := by
    have hDenom : ContinuousAt (fun d : ℝ => 16 * d) b := continuousAt_const.mul continuousAt_id
    exact (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div hDenom (by positivity))).div
      (Real.continuous_sqrt.continuousAt.pow _) (by positivity)
  have hGpos : 0 < G b := div_pos (Real.exp_pos _) (pow_pos (Real.sqrt_pos.2 hb) _)
  have hRight := ENNReal.Tendsto.const_mul (a := M)
    ((ENNReal.continuous_ofReal.tendsto (G b)).comp (hG.tendsto.comp hLag))
    (Or.inl (ENNReal.ofReal_pos.mpr hGpos).ne')
  have hNear : NeBot (𝓝[Ioc 0 a] (0 : ℝ)) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT ha]
    infer_instance
  change _ ≤ M * ENNReal.ofReal (G b)
  refine le_of_tendsto_of_tendsto
    ((ENNReal.continuous_ofReal.tendsto _).comp hLeft.norm) hRight ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 a)] with r hr
  change ENNReal.ofReal ‖covariantDerivativeKernelWord act (B b) (K r y) w x‖ ≤
    M * ENNReal.ofReal (G (b - r))
  rw [show K r y = p r y b from funext (hAgree r hr y)]
  have hCurv := curvNorm_mono_interval S B (fun r => curvature S (B r)) hr.1.le (le_refl b) (k - 1)
  refine (hBound hLie hskew hB' hp hr.1 (hr.2.trans_lt hab) hbT
    ((sub_le_self b hr.1.le).trans hb₁) y x w hw).trans ?_
  exact mul_le_mul' (mul_le_mul' le_rfl (add_le_add le_rfl (pow_le_pow_left' hCurv k))) le_rfl

end Proofs

end YangMillsGlobal

end
