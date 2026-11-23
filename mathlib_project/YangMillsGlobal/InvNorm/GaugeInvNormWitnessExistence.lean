module

public import YangMillsGlobal.Frozen.InvNorm.IsGaugeInvNormWitness

import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of the time-one gauge-invariant norm witness -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Interval

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem weightedCurvature01L2Sq_half_le_sq
    (S : YMHSetting n 𝔤 V) {κ T M : ℝ} (hκ : κ ≤ 1) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hF : ∀ t ∈ Ioc 0 T, ∀ x, t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ M)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    weightedCurvature01L2Sq S B (t / 2) t ≤ M ^ 2 := by
  let s := t / 2
  let F (r : ℝ) := ⨆ x : Torus2, ‖curvature S (B r) x 0 1‖
  have hs : 0 < s := half_pos ht.1
  have hst : s < t := half_lt_self ht.1
  have hSub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht.2⟩
  have hBc := hB.1.mono (prod_mono_left hSub)
  have hFc : ContinuousOn F (Icc s t) :=
    continuousOn_iSup_norm_of_torusSlab
      (F := fun r x => curvature S (B r) x 0 1)
      (continuous_torusLift_slab (f := fun r x => curvature S (B r) x 0 1) (I := Icc s t)
        (Proofs.contDiffOn_curvature_torusLift S hst
          (m := 0) (hBc.of_le (by simp)) 0 1).continuousOn)
  have hSup (r : ℝ) (hr : r ∈ Icc s t) : F r ≤ M / s := by
    refine ciSup_le fun x => (le_div_iff₀ hs).2 ?_
    have hPos := (hSub hr).1
    have hPow : r ≤ r ^ ((1 + κ) / 2) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos
        ((hSub hr).2.trans hT₁) (show (1 + κ) / 2 ≤ (1 : ℝ) by linarith)
    have h := hF r (hSub hr) x
    rw [twoFormNorm_curvature_eq_norm] at h
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hr.1.trans hPow) (norm_nonneg _)).trans h
  change (∫ r in s..t, (r - s) * F r ^ 2) ≤ M ^ 2
  calc
    _ ≤ ∫ _ in s..t, s * (M / s) ^ 2 := by
      apply intervalIntegral.integral_mono_on hst.le
      · exact ((continuousOn_id.sub continuousOn_const).mul
          (hFc.pow 2)).intervalIntegrable_of_Icc hst.le
      · exact intervalIntegrable_const
      · intro r hr
        have hLag : r - s ≤ s := by dsimp only [s]; linarith only [hr.2]
        exact mul_le_mul hLag (pow_le_pow_left₀
          (Real.iSup_nonneg fun _ => norm_nonneg _) (hSup r hr) 2) (sq_nonneg _) hs.le
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hLag : t - s = s := by dsimp only [s]; ring
      rw [hLag]
      field_simp [hs.ne']

private theorem scalarPropagation_eq_kernelIntegral_of_pos
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    v t = fun z => ∫ y, p s y t z (v s y) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hsT : s < T := hst.trans_le ht
  have hSub : Icc s T ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hsmooth := contDiff_torusLift_slice hv.1.1 ⟨hs, hsT.le⟩
  obtain ⟨w, hw, hw₀, hwp⟩ := hp.2 s ⟨hs, hsT⟩ (v s) hsmooth
  have hv' : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s T) v :=
    ⟨hv.1.1.mono (prod_mono_left hSub), fun r hr y => hv.1.2 r (interior_mono hSub hr) y⟩
  have hEq := eqOn_isClassicalSolOn_covLap act S.inner_rhoStar_left hsT
    (hB.1.mono (prod_mono_left hSub)) hv' hw hw₀.symm
  exact (hEq ⟨hst.le, ht⟩).trans (funext (hwp t ⟨hst, ht⟩))

private theorem scalar_covHolderNormOf_lt_top_of_weighted_value_derivative
    (S : YMHSetting n 𝔤 V) {κ T A D : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V}
    (hval : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ A)
    (hgrad : ∀ t ∈ Ioc 0 T, ∀ x i, t ^ ((1 + κ) / 2) *
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) i (v t) x‖ ≤ D) :
    covHolderNormOf (fun s i => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) i)
      (-κ) T v < ⊤ := by
  have hSup {t e K : ℝ} (ht : 0 < t) {f : Torus2 → V} (hf : ∀ x, t ^ e * ‖f x‖ ≤ K) :
      ENNReal.ofReal (min (t ^ e) 1) * (⨆ x, ‖f x‖ₑ) ≤ ENNReal.ofReal K := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (le_min (Real.rpow_nonneg ht.le _) zero_le_one)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hf x))
  have hFin : max (ENNReal.ofReal A) (ENNReal.ofReal D + ENNReal.ofReal D) < ⊤ :=
    max_lt ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  refine lt_of_le_of_lt ?_ hFin
  unfold covHolderNormOf
  apply max_le_max
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg]
    exact hSup ht.1 (hval t ht)
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg, add_comm κ, Fin.sum_univ_two, mul_add]
    exact add_le_add (hSup ht.1 fun x => hgrad t ht x 0) (hSup ht.1 fun x => hgrad t ht x 1)

/-- A little negative Hölder Higgs datum has a scalar propagation with
finite covariant Hölder norm on an initial-class connection. -/
theorem IsInitialClassFlow.exists_scalarPropagation_covHolderNorm_lt_top
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1)
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) {Φ₀ : TestDual V}
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) :
    ∃ Φ : ℝ → Torus2 → V,
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ₀ Φ ∧
      covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B Φ₀ < ⊤ := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨⟨hT, hYM, W, hW, _, hRep⟩, ⟨M, hM⟩, hDF⟩ := hB
  have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
  have hM₀ : 0 ≤ M :=
    (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _)).trans (hM T ⟨hT, le_rfl⟩ 0)
  obtain ⟨Φ, hΦ⟩ := (existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' hT hYM
    ⟨W, hW, hRep⟩ ⟨M, hM⟩ hDF hΦ₀).1
  obtain ⟨A, hA⟩ := hΦ.2.2
  have hA₀ : 0 ≤ A := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hA T ⟨hT, le_rfl⟩ 0)
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hYM).1
  obtain ⟨C, hC, hGrad⟩ :=
    exists_norm_covariantGradient_integral_covHeatKernel_le (n := n) (𝔤 := 𝔤) (V := V) (E := V)
  let P := C * (1 + 2 * ‖act.toContinuousBilinearMap‖ * M)
  let e := (1 + κ) / 2
  let D := (2 : ℝ) ^ e * P * A
  have hP : 0 ≤ P := by positivity
  have hDpt (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ e * ‖covariantGradient act (B t) (Φ t) x‖ ≤ D := by
    let s := t / 2
    have hs : 0 < s := half_pos ht.1
    have hst : s < t := half_lt_self ht.1
    have hsT : s ∈ Ioc 0 T := ⟨hs, hst.le.trans ht.2⟩
    have hLag : t - s = s := by dsimp only [s]; ring
    have hLag₁ := (sub_le_self t hs.le).trans (ht.2.trans hT₁)
    have hCont := (contDiff_torusLift_slice hΦ.1.1 hsT).continuous
    let g : C(Torus2, V) := ⟨Φ s, continuous_of_continuous_comp_torusProj hCont⟩
    have hPowPos : 0 < s ^ (κ / 2) := Real.rpow_pos_of_pos hs _
    have hSize : ‖g‖ ≤ A / s ^ (κ / 2) :=
      (ContinuousMap.norm_le g (div_nonneg hA₀ hPowPos.le)).2
        fun y => by
          change ‖Φ s y‖ ≤ A / s ^ (κ / 2)
          apply (le_div_iff₀ hPowPos).2
          rw [mul_comm]
          exact hA s hsT y
    have hFp := weightedCurvature01L2Sq_half_le_sq S hκ₁.le hT₁ hYM hM ht
    have hSqrt : Real.sqrt (weightedCurvature01L2Sq S B s t) ≤ M := by
      simpa only [Real.sqrt_sq hM₀] using Real.sqrt_le_sqrt hFp
    have hG := hGrad S act S.ρStar_act S.inner_rhoStar_left hYM hp hs hst ht.2 hLag₁ g x
    have hEq := scalarPropagation_eq_kernelIntegral_of_pos S hYM hΦ hp hs hst ht.2
    change ‖covariantGradient act (B t) (fun z => ∫ y, p s y t z (Φ s y)) x‖ ≤ _ at hG
    rw [← hEq, hLag] at hG
    have hFactor : C * (1 + 2 * ‖act.toContinuousBilinearMap‖ *
        Real.sqrt (weightedCurvature01L2Sq S B s t)) ≤ P := by
      dsimp only [P]
      gcongr
    have hBound : ‖covariantGradient act (B t) (Φ t) x‖ ≤ P * (A / s ^ (κ / 2)) / Real.sqrt s :=
      hG.trans (div_le_div_of_nonneg_right
        (mul_le_mul hFactor hSize (norm_nonneg _) hP) (Real.sqrt_nonneg _))
    have hDen : s ^ (κ / 2) * Real.sqrt s = s ^ e := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]
      congr 1
      dsimp only [e]
      ring
    have hPower : t ^ e = (2 : ℝ) ^ e * s ^ e := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
      congr 1
      dsimp only [s]
      ring
    calc
      _ ≤ t ^ e * (P * (A / s ^ (κ / 2)) / Real.sqrt s) :=
        mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg ht.1.le _)
      _ = P * A * (t ^ e / (s ^ (κ / 2) * Real.sqrt s)) := by
        field_simp [hPowPos.ne', (Real.sqrt_pos.2 hs).ne']
      _ = _ := by
        rw [hDen, hPower]
        dsimp only [D]
        field_simp [(Real.rpow_pos_of_pos hs e).ne']
  have hNorm := scalar_covHolderNormOf_lt_top_of_weighted_value_derivative S hA
    (fun t ht x i => (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (covariantGradient act (B t) (Φ t) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans (hDpt t ht x))
  refine ⟨Φ, hΦ, ?_⟩
  unfold covHolderNorm
  exact lt_of_le_of_lt (iInf_le_of_le Φ (iInf_le_of_le hΦ le_rfl)) hNorm

/-- Arbitrary little negative Hölder connection and Higgs data have a
time-one witness for the frozen gauge-invariant norm. -/
theorem YMHSetting.exists_gaugeInvNormWitness
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-κ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) :
    ∃ g A Φ B Ψ, IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ := by
  obtain ⟨g, A, B, hg, hgA, hB⟩ := S.exists_isInitialClassFlow_one_after_gauge hκ hκ' hA₀
  obtain ⟨Φ, hgΦ, hΦ⟩ := exists_isGaugeActionHiggs_and_mem_negHolderSpace S hg hΦ₀
  obtain ⟨Ψ, hΨ, hNorm⟩ := hB.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' le_rfl hΦ
  have hA : A ∈ negHolderSpace (-κ) := by
    obtain ⟨hT, _, W, hW, hW₀, _⟩ := hB.1
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, hT.le⟩
  exact ⟨g, A, Φ, B, Ψ, hgA, hgΦ, ⟨hA, hΦ, B, hB, hNorm⟩, hB, hΨ⟩

end YangMillsGlobal

end
