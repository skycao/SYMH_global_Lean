/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Short-time \(L^1\) smoothing estimates for the flat and covariant heat evolution -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private noncomputable abbrev CirclePeriod := 2 * Real.pi

private theorem circlePeriod_pos : 0 < CirclePeriod := mul_pos (by norm_num) Real.pi_pos

private theorem norm_sub_le_intervalIntegral_norm_deriv {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) {L x y : ℝ}
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    ‖g x - g y‖ ≤ ∫ r in 0..L, ‖deriv g r‖ := by
  suffices ∀ {s t}, s ∈ Icc 0 L → t ∈ Icc 0 L → s ≤ t →
      ‖g t - g s‖ ≤ ∫ r in 0..L, ‖deriv g r‖ by
    rcases le_total y x with h | h
    · exact this hy hx h
    · rw [norm_sub_rev]
      exact this hx hy h
  intro s t hs ht hst
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    hg.continuous.continuousOn (fun r _ => (hg r).hasDerivAt) (hg'.intervalIntegrable _ _)
  rw [← hFTC]
  exact (intervalIntegral.norm_integral_le_integral_norm hst).trans
    (intervalIntegral.integral_mono_interval hs.1 hst ht.2
      (Eventually.of_forall fun r => norm_nonneg _) (hg'.norm.intervalIntegrable _ _))

/-- On a cell of length \(L\), the supremum is bounded by the average of the
absolute value plus the integral of the absolute derivative. -/
theorem norm_le_intervalAverage_add_integral_norm_deriv {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) {L x : ℝ}
    (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    ‖g x‖ ≤ (∫ r in 0..L, ‖g r‖) / L + ∫ r in 0..L, ‖deriv g r‖ := by
  let M := ∫ r in 0..L, ‖deriv g r‖
  have hPoint (y : ℝ) (hy : y ∈ Icc 0 L) : ‖g x‖ ≤ ‖g y‖ + M := by
    calc
      _ ≤ ‖g y‖ + ‖g x - g y‖ := by
        calc
          ‖g x‖ = ‖(g x - g y) + g y‖ := by rw [sub_add_cancel]
          _ ≤ ‖g y‖ + ‖g x - g y‖ := (norm_add_le _ _).trans_eq (add_comm _ _)
      _ ≤ _ := add_le_add le_rfl (norm_sub_le_intervalIntegral_norm_deriv hg hg' hx hy)
  have hNorm : IntervalIntegrable (fun y => ‖g y‖) volume 0 L :=
    hg.continuous.norm.intervalIntegrable _ _
  have hM : IntervalIntegrable (fun _ : ℝ => M) volume 0 L := intervalIntegrable_const
  have hInt := intervalIntegral.integral_mono_on hL.le
    intervalIntegrable_const (hNorm.add hM) hPoint
  rw [intervalIntegral.integral_add hNorm hM, intervalIntegral.integral_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at hInt
  calc
    _ ≤ ((∫ r in 0..L, ‖g r‖) + L * M) / L := (le_div_iff₀ hL).mpr (by
      simpa only [mul_comm ‖g x‖ L] using hInt)
    _ = _ := by field_simp; ring

private theorem contDiff_circleHeatKernel_spatial {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => circleHeatKernel t (x : AddCircle CirclePeriod)) := by
  have ht' : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (contDiffOn_circleHeatKernel_lift.comp ht'.contDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩))

/-- Circle heat kernel derivative bounds on the fundamental cell, from the two
consecutive derivative \(L^1\) bounds. -/
theorem exists_norm_iteratedDeriv_circleHeatKernel_lift_le_on_cell (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ x ∈ Icc 0 (2 * Real.pi),
        ‖iteratedDeriv n (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x‖ ≤
          C * t ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨A, hA, h₀⟩ := exists_integral_norm_iteratedDeriv_circleHeatKernel_le n
  obtain ⟨B, hB, h₁⟩ := exists_integral_norm_iteratedDeriv_circleHeatKernel_le (n + 1)
  refine ⟨A / CirclePeriod + B, add_nonneg (div_nonneg hA circlePeriod_pos.le) hB,
    fun t ht ht₁ x hx => ?_⟩
  let f (y : ℝ) := circleHeatKernel t (y : AddCircle CirclePeriod)
  let g := iteratedDeriv n f
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_circleHeatKernel_spatial ht
  have hg : Differentiable ℝ g :=
    hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have hg' : Continuous (deriv g) := by
    change Continuous (deriv (iteratedDeriv n f))
    rw [← iteratedDeriv_succ]
    exact hf.continuous_iteratedDeriv (n + 1) (by simp)
  have hPower : t ^ (-(n : ℝ) / 2) ≤ t ^ (-((n : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
  have hI₀ : (∫ y in 0..CirclePeriod, ‖g y‖) ≤ A * t ^ (-((n : ℝ) + 1) / 2) :=
    (h₀ t ht).trans (mul_le_mul_of_nonneg_left hPower hA)
  have hI₁ : (∫ y in 0..CirclePeriod, ‖deriv g y‖) ≤ B * t ^ (-((n : ℝ) + 1) / 2) := by
    change (∫ y in 0..CirclePeriod, ‖deriv (iteratedDeriv n f) y‖) ≤ _
    rw [← iteratedDeriv_succ]
    simpa only [Nat.cast_add, Nat.cast_one] using h₁ t ht
  calc
    ‖g x‖ ≤ (∫ y in 0..CirclePeriod, ‖g y‖) / CirclePeriod +
        ∫ y in 0..CirclePeriod, ‖deriv g y‖ :=
      norm_le_intervalAverage_add_integral_norm_deriv hg hg' circlePeriod_pos hx
    _ ≤ (A * t ^ (-((n : ℝ) + 1) / 2)) / CirclePeriod +
        B * t ^ (-((n : ℝ) + 1) / 2) :=
      add_le_add (div_le_div_of_nonneg_right hI₀ circlePeriod_pos.le) hI₁
    _ = _ := by ring

private theorem contDiff_torusHeatKernel_spatial {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (torusHeatKernel t ∘ torusProj) := by
  exact contDiffOn_univ.mp (contDiffOn_torusHeatKernel_lift.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht, mem_univ _⟩))

private theorem torusHeatKernel_cell_partial_zero {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    torusPartial 0 (torusHeatKernel t) (torusProj ![x, y]) =
      iteratedDeriv 1 (fun u => iteratedDeriv 0
        (fun v => torusHeatKernel t (torusProj ![u, v])) y) x := by
  have h := (contDiff_torusHeatKernel_spatial ht).differentiable (by simp) (![x, y])
  have hCurve : HasDerivAt (fun u : ℝ => ![u, y]) (Pi.single (0 : Fin 2) (1 : ℝ)) x := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y
  have hDer := h.hasFDerivAt.comp_hasDerivAt x hCurve
  rw [← torusPartial_torusProj h 0] at hDer
  simpa only [iteratedDeriv_one, iteratedDeriv_zero, Function.comp_def] using hDer.deriv.symm

private theorem torusHeatKernel_cell_partial_one {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    torusPartial 1 (torusHeatKernel t) (torusProj ![x, y]) =
      iteratedDeriv 0 (fun u => iteratedDeriv 1
        (fun v => torusHeatKernel t (torusProj ![u, v])) y) x := by
  have h := (contDiff_torusHeatKernel_spatial ht).differentiable (by simp) (![x, y])
  have hCurve : HasDerivAt (fun v : ℝ => ![x, v]) (Pi.single (1 : Fin 2) (1 : ℝ)) y := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  have hDer := h.hasFDerivAt.comp_hasDerivAt y hCurve
  rw [← torusPartial_torusProj h 1] at hDer
  simpa only [iteratedDeriv_one, iteratedDeriv_zero, Function.comp_def] using hDer.deriv.symm

private theorem exists_torusProj_periodCell (z : Torus2) :
    ∃ x y : ℝ, x ∈ Icc 0 CirclePeriod ∧ y ∈ Icc 0 CirclePeriod ∧ torusProj ![x, y] = z := by
  obtain ⟨x, hx, hxz⟩ := AddCircle.eq_coe_Ico (z 0)
  obtain ⟨y, hy, hyz⟩ := AddCircle.eq_coe_Ico (z 1)
  refine ⟨x, y, ⟨hx.1, hx.2.le⟩, ⟨hy.1, hy.2.le⟩, ?_⟩
  ext j
  fin_cases j
  · exact hxz
  · exact hyz

private theorem exists_norm_torusHeatKernel_lift_le_on_cell (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ x ∈ Icc 0 CirclePeriod, ∀ y ∈ Icc 0 CirclePeriod,
        ‖iteratedDeriv m (fun u => iteratedDeriv n
          (fun v => torusHeatKernel t (torusProj ![u, v])) y) x‖ ≤
            C * t ^ (-((m : ℝ) + (n : ℝ) + 2) / 2) := by
  obtain ⟨A, hA, h0⟩ := exists_norm_iteratedDeriv_circleHeatKernel_lift_le_on_cell m
  obtain ⟨B, hB, h1⟩ := exists_norm_iteratedDeriv_circleHeatKernel_lift_le_on_cell n
  refine ⟨A * B, mul_nonneg hA hB, fun t ht ht₁ x hx y hy => ?_⟩
  rw [iteratedDeriv_torusHeatKernel_lift, norm_mul]
  refine (mul_le_mul (h0 t ht ht₁ x hx) (h1 t ht ht₁ y hy) (norm_nonneg _)
    (mul_nonneg hA (Real.rpow_nonneg ht.le _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add ht]
  congr 2
  ring

/-- The flat two-torus kernel has an inverse-time supremum bound at short delays. -/
theorem exists_norm_torusHeatKernel_le_small :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ z : Torus2,
      ‖torusHeatKernel t z‖ ≤ C * t⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_norm_torusHeatKernel_lift_le_on_cell 0 0
  refine ⟨C, hC, fun t ht ht₁ z => ?_⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_torusProj_periodCell z
  have he : -((0 : ℝ) + 0 + 2) / 2 = -1 := by norm_num
  simpa only [iteratedDeriv_zero, Nat.cast_zero, he, Real.rpow_neg_one] using h t ht ht₁ x hx y hy

/-- A first torus derivative has the \(t^{-3/2}\) supremum bound at short delays. -/
theorem exists_norm_torusPartial_torusHeatKernel_le_small (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ z : Torus2,
      ‖torusPartial j (torusHeatKernel t) z‖ ≤ C * t ^ (-(3 / 2 : ℝ)) := by
  fin_cases j
  · obtain ⟨C, hC, h⟩ := exists_norm_torusHeatKernel_lift_le_on_cell 1 0
    refine ⟨C, hC, fun t ht ht₁ z => ?_⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_torusProj_periodCell z
    change ‖torusPartial 0 (torusHeatKernel t) (torusProj ![x,y])‖ ≤ _
    rw [torusHeatKernel_cell_partial_zero ht]
    have he : -((1 : ℝ) + 0 + 2) / 2 = -(3 / 2) := by ring
    simpa only [Nat.cast_one, Nat.cast_zero, he] using h t ht ht₁ x hx y hy
  · obtain ⟨C, hC, h⟩ := exists_norm_torusHeatKernel_lift_le_on_cell 0 1
    refine ⟨C, hC, fun t ht ht₁ z => ?_⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_torusProj_periodCell z
    change ‖torusPartial 1 (torusHeatKernel t) (torusProj ![x,y])‖ ≤ _
    rw [torusHeatKernel_cell_partial_one ht]
    have he : -((0 : ℝ) + 1 + 2) / 2 = -(3 / 2) := by ring
    simpa only [Nat.cast_one, Nat.cast_zero, he] using h t ht ht₁ x hx y hy

section FlatEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral norm of a continuous field in the unnormalized torus volume. -/
@[expose] noncomputable def torusFieldL1Norm (f : C(Torus2, E)) : ℝ :=
  ∫ x : Torus2, ‖f x‖

omit [NormedSpace ℝ E] in
theorem torusFieldL1Norm_nonneg (f : C(Torus2, E)) : 0 ≤ torusFieldL1Norm f :=
  integral_nonneg fun _ => norm_nonneg _

omit [NormedSpace ℝ E] in
private theorem integrable_torus_field_norm (f : C(Torus2, E)) :
    Integrable (fun x : Torus2 => ‖f x‖) volume :=
  f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_integral_kernel_smul_le_L1 (k : Torus2 → ℝ) (f : C(Torus2, E)) {C : ℝ}
    (hC : ∀ y, ‖k y‖ ≤ C) :
    ‖∫ y : Torus2, k y • f y‖ ≤ C * torusFieldL1Norm f := by
  rw [torusFieldL1Norm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_torus_field_norm f).const_mul C)
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

/-- Short-delay flat heat smoothing from the integral norm to the supremum norm. -/
theorem exists_norm_flatHeatEvolution_le_L1_small :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ f : C(Torus2, E),
      ‖flatHeatEvolution (Real.toNNReal r) f‖ ≤ (C * r⁻¹) * torusFieldL1Norm f := by
  obtain ⟨C, hC, h⟩ := exists_norm_torusHeatKernel_le_small
  refine ⟨C, hC, fun r hr hr₁ f => ?_⟩
  have hp : (0 : ℝ) < (Real.toNNReal r : ℝ) := by
    rw [Real.coe_toNNReal', max_eq_left hr.le]
    exact hr
  refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hr.le))
    (torusFieldL1Norm_nonneg f))).mpr fun x => ?_
  rw [flatHeatEvolution_apply_pos_kernel_sub hp, Real.coe_toNNReal', max_eq_left hr.le]
  exact norm_integral_kernel_smul_le_L1 _ f (fun y => h r hr hr₁ (x - y))

/-- The differentiated flat convolution maps the integral norm to the supremum
norm with the \(r^{-3/2}\) short-delay bound. -/
theorem exists_norm_flatHeatEvolutionPartial_le_L1_small (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ f : C(Torus2, E),
      ‖flatHeatEvolutionPartial j r f‖ ≤ (C * r ^ (-(3 / 2 : ℝ))) * torusFieldL1Norm f := by
  obtain ⟨C, hC, h⟩ := exists_norm_torusPartial_torusHeatKernel_le_small j
  refine ⟨C, hC, fun r hr hr₁ f => ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hr.le _))
    (torusFieldL1Norm_nonneg f))).mpr fun x => ?_
  rw [flatHeatEvolutionPartial_apply_pos j hr]
  exact norm_integral_kernel_smul_le_L1 _ f (fun y => h r hr hr₁ (x - y))

private theorem inv_mul_sqrt_eq_rpow {r : ℝ} (hr : 0 < r) :
    (r * Real.sqrt r)⁻¹ = r ^ (-(3 / 2 : ℝ)) := by
  rw [Real.rpow_neg hr.le]
  congr 1
  calc
    r * Real.sqrt r = r ^ ((1 : ℝ) + 1 / 2) := by
      rw [Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by norm_num

private noncomputable def smallHeatTerm (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem smallHeatTerm_none :
    smallHeatTerm (E := E) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem smallHeatTerm_some (j : Fin 2) :
    smallHeatTerm (E := E) (some j) = flatHeatEvolutionPartial j := rfl

private theorem smallHeatTerm_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => smallHeatTerm i z.1 z.2) := by
  cases i with
  | none =>
      have ht : Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => Real.toNNReal (z.1 : ℝ)) :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
      exact (continuous_flatHeatEvolution_apply (E := E)).comp (ht.prodMk continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartial_apply (E := E) j

private theorem exists_smallHeatTerm_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option (Fin 2)) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ f : C(Torus2, E),
        ‖smallHeatTerm i r f‖ ≤ (C * (r * Real.sqrt r)⁻¹) * torusFieldL1Norm f) ∧
      ‖smallHeatTerm (E := E) i r‖ ≤ C * (Real.sqrt r)⁻¹ := by
  obtain ⟨C₀, hC₀, hF⟩ := exists_norm_flatHeatEvolution_le_L1_small (E := E)
  choose A hA hFA using exists_norm_flatHeatEvolutionPartial_le_L1_small (E := E)
  choose B hB hFB using exists_norm_flatHeatEvolutionPartial_le (E := E)
  let CA := ∑ j : Fin 2, A j
  let CB := ∑ j : Fin 2, B j
  let C := 1 + C₀ + CA + CB
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun j _ => hA j
  have hCB : 0 ≤ CB := Finset.sum_nonneg fun j _ => hB j
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCA, hCB, hC₀]
  have hC₀' : C₀ ≤ C := by dsimp only [C]; linarith only [hCA, hCB]
  have hA' (j : Fin 2) : A j ≤ C :=
    (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ j)).trans
      (by dsimp only [C]; linarith only [hC₀, hCB])
  have hB' (j : Fin 2) : B j ≤ C :=
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j)).trans
      (by dsimp only [C]; linarith only [hC₀, hCA])
  refine ⟨C, zero_le_one.trans hC, fun i r hr hr₁ => ?_⟩
  have hs : 0 < Real.sqrt r := Real.sqrt_pos_of_pos hr
  have hs₁ : Real.sqrt r ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr₁
  have hInv : 0 ≤ (r * Real.sqrt r)⁻¹ := inv_nonneg.mpr (mul_nonneg hr.le hs.le)
  cases i with
  | none =>
      have hInv' : r⁻¹ ≤ (r * Real.sqrt r)⁻¹ :=
        (inv_le_inv₀ hr (mul_pos hr hs)).mpr (mul_le_of_le_one_right hr.le hs₁)
      constructor
      · intro f
        exact (hF r hr hr₁ f).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul hC₀' hInv' (inv_nonneg.mpr hr.le)
            (zero_le_one.trans hC)) (torusFieldL1Norm_nonneg f))
      · have h1 : 1 ≤ (Real.sqrt r)⁻¹ := (one_le_inv₀ hs).mpr hs₁
        refine (norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)).trans ?_
        simpa only [one_mul] using mul_le_mul hC h1 zero_le_one (zero_le_one.trans hC)
  | some j =>
      constructor
      · intro f
        rw [smallHeatTerm_some, inv_mul_sqrt_eq_rpow hr]
        exact (hFA j r hr hr₁ f).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hA' j) (Real.rpow_nonneg hr.le _))
          (torusFieldL1Norm_nonneg f))
      · rw [smallHeatTerm_some, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
        exact (hFB j r hr).trans
          (mul_le_mul_of_nonneg_right (hB' j) (Real.rpow_nonneg hr.le _))

end FlatEstimates

section Midpoint

private theorem intervalIntegrable_invSqrt (d : ℝ) (hd : 0 ≤ d) :
    IntervalIntegrable (fun r : ℝ => (Real.sqrt r)⁻¹) volume 0 d := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).congr
  intro r hr
  rw [uIoc_of_le hd] at hr
  dsimp only
  rw [Real.rpow_neg hr.1.le, Real.sqrt_eq_rpow]

private theorem integral_invSqrt (d : ℝ) (hd : 0 ≤ d) :
    (∫ r in 0..d, (Real.sqrt r)⁻¹) = 2 * Real.sqrt d := by
  calc
    _ = ∫ r in 0..d, r ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hd] at hr
      dsimp only
      rw [Real.rpow_neg hr.1, Real.sqrt_eq_rpow]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num)),
        show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
      ring

private theorem intervalIntegrable_invSqrt_delay {a t : ℝ} (hat : a ≤ t) :
    IntervalIntegrable (fun r : ℝ => (Real.sqrt (t - r))⁻¹) volume a t := by
  simpa only [sub_zero, sub_sub_cancel] using
    ((intervalIntegrable_invSqrt (t - a) (sub_nonneg.mpr hat)).comp_sub_left t).symm

private theorem integral_invSqrt_delay {a t : ℝ} (hat : a ≤ t) :
    (∫ r in a..t, (Real.sqrt (t - r))⁻¹) = 2 * Real.sqrt (t - a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r => (Real.sqrt r)⁻¹), sub_self]
  exact integral_invSqrt _ (sub_nonneg.mpr hat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Internal midpoint estimate. On the early half use the integral norm, and on
the late half use the initial-time-weighted supremum norm. -/
private theorem norm_midpoint_heatVolterra_le
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) {C M N a t : ℝ}
    (hC : 0 ≤ C) (hat : a < t) (ht : t - a ≤ 1)
    (hL : ∀ r, 0 < r → r ≤ 1 → ∀ g : C(Torus2, E),
      ‖K r g‖ ≤ (C * (r * Real.sqrt r)⁻¹) * torusFieldL1Norm g)
    (hK : ∀ r, 0 < r → r ≤ 1 → ‖K r‖ ≤ C * (Real.sqrt r)⁻¹)
    (g : ℝ → C(Torus2, E))
    (hI : IntervalIntegrable (fun s => K (t - s) (g s)) volume a t)
    (hgL : ∀ s ∈ Icc a t, torusFieldL1Norm (g s) ≤ M)
    (hgN : ∀ s ∈ Icc a t, (s - a) * ‖g s‖ ≤ N) :
    (t - a) * ‖weightedHeatVolterraIntegral K 0 a g t‖ ≤
      2 * C * M * Real.sqrt ((t - a) / 2) + 4 * C * N * Real.sqrt ((t - a) / 2) := by
  let d := t - a
  let l := d / 2
  let m := a + l
  let S := Real.sqrt l
  let p (s : ℝ) := K (t - s) (g s)
  have hd : 0 < d := sub_pos.mpr hat
  have hl : 0 < l := half_pos hd
  have hS : 0 < S := Real.sqrt_pos_of_pos hl
  have ham : a ≤ m := le_add_of_nonneg_right hl.le
  have hmt : m ≤ t := by dsimp [m, l, d]; linarith only [hat]
  have hma : m - a = l := by dsimp only [m]; ring
  have htm : t - m = l := by dsimp only [m, l, d]; ring
  have hdl : d = 2 * l := by dsimp only [l]; ring
  have hE (s : ℝ) (hs : s ∈ uIoc a m) : ‖p s‖ ≤ (C * (l * S)⁻¹) * M := by
    rw [uIoc_of_le ham] at hs
    have hlr : l ≤ t - s := htm ▸ sub_le_sub_left hs.2 t
    have hr : 0 < t - s := hl.trans_le hlr
    have hr₁ : t - s ≤ 1 := (sub_le_sub_left hs.1.le t).trans ht
    have hInv : ((t - s) * Real.sqrt (t - s))⁻¹ ≤ (l * S)⁻¹ :=
      (inv_le_inv₀ (mul_pos hr (Real.sqrt_pos_of_pos hr)) (mul_pos hl hS)).mpr
        (mul_le_mul hlr (Real.sqrt_le_sqrt hlr) hS.le hr.le)
    exact (hL (t - s) hr hr₁ (g s)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hInv hC)
        (hgL s ⟨hs.1.le, hs.2.trans hmt⟩) (torusFieldL1Norm_nonneg _)
        (mul_nonneg hC (inv_nonneg.mpr (mul_nonneg hl.le hS.le))))
  have hEarly : ‖∫ s in a..m, p s‖ ≤ ((C * (l * S)⁻¹) * M) * l := by
    simpa only [hma, abs_of_nonneg hl.le]
      using intervalIntegral.norm_integral_le_of_norm_le_const hE
  have hEarly' : d * ‖∫ s in a..m, p s‖ ≤ 2 * C * M * S := by
    refine (mul_le_mul_of_nonneg_left hEarly hd.le).trans_eq ?_
    have hInv : (l * S)⁻¹ * l = S⁻¹ := by field_simp [hl.ne', hS.ne']
    have hS' : l * S⁻¹ = S := by
      rw [← div_eq_mul_inv, div_eq_iff hS.ne']
      exact (Real.mul_self_sqrt hl.le).symm
    calc
      _ = (2 * C * M) * (l * ((l * S)⁻¹ * l)) := by rw [hdl]; ring
      _ = _ := by rw [hInv, hS']
  let B (s : ℝ) := (C * (N / l)) * (Real.sqrt (t - s))⁻¹
  have hIB : IntervalIntegrable B volume m t :=
    (intervalIntegrable_invSqrt_delay hmt).const_mul _
  have hLateDom : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc m t → ‖p s‖ ≤ B s := by
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hs hmem
    have hr : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hmem.2 hs)
    have hr₁ : t - s ≤ 1 := (sub_le_sub_left (ham.trans hmem.1.le) t).trans ht
    have hsl : l ≤ s - a := hma ▸ sub_le_sub_right hmem.1.le a
    have hSize : ‖g s‖ ≤ N / l := (le_div_iff₀ hl).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hsl (norm_nonneg _)).trans
        (hgN s ⟨ham.trans hmem.1.le, hmem.2⟩))
    have hNonneg : 0 ≤ C * (Real.sqrt (t - s))⁻¹ :=
      mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc
      ‖p s‖ ≤ ‖K (t - s)‖ * ‖g s‖ := (K (t - s)).le_opNorm (g s)
      _ ≤ (C * (Real.sqrt (t - s))⁻¹) * (N / l) :=
        mul_le_mul (hK (t - s) hr hr₁) hSize (norm_nonneg _) hNonneg
      _ = B s := mul_right_comm _ _ _
  have hLate : d * ‖∫ s in m..t, p s‖ ≤ 4 * C * N * S := by
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le
      hmt hLateDom hIB) hd.le).trans_eq ?_
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul, integral_invSqrt_delay hmt, htm, hdl]
    change 2 * l * (C * (N / l) * (2 * S)) = _
    field_simp [hl.ne']
    ring
  have hI₀ := hI.mono_set (c := a) (d := m) (by
    rw [uIcc_of_le ham, uIcc_of_le hat.le]
    exact Icc_subset_Icc le_rfl hmt)
  have hI₁ := hI.mono_set (c := m) (d := t) (by
    rw [uIcc_of_le hmt, uIcc_of_le hat.le]
    exact Icc_subset_Icc ham le_rfl)
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans (by
    rw [mul_add]
    exact add_le_add hEarly' hLate)

end Midpoint

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem intervalIntegrable_smallHeatTerm {a b : ℝ} (hab : a ≤ b)
    (i : Option (Fin 2)) (g : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    IntervalIntegrable (fun s => smallHeatTerm i ((t : ℝ) - s) (IccExtend hab g s)) volume a t := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ‖smallHeatTerm (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
    cases i with
    | none =>
        refine ⟨1, zero_le_one, fun r hr => ?_⟩
        rw [smallHeatTerm_none, one_mul]
        exact (norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
    | some j =>
        obtain ⟨C, hC, hB⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
        refine ⟨C, hC, fun r hr => ?_⟩
        rw [smallHeatTerm_some]
        exact (hB r hr).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)
  obtain ⟨C, hC, hB⟩ := h
  have hSize (s : ℝ) (hs : s ∈ Ioo a (t : ℝ)) :
      Real.sqrt (s - a) * ‖IccExtend hab g s‖ ≤ Real.sqrt ((t : ℝ) - a) * ‖g‖ :=
    mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hs.2.le a))
      (g.norm_coe_le_norm (projIcc a b hab s)) (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (sqrtWeight_heatVolterraIntegral_le (smallHeatTerm_continuous (E := E) i) hC
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)) t.property.1 hB
    g.continuous.Icc_extend' hSize).1

omit [CompleteSpace E] in
private theorem norm_heatSlabCoefficient_apply_le {a b : ℝ}
    (B : C(Icc a b × Torus2, E →L[ℝ] E)) (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    ‖heatSlabCoefficientCLM B u t‖ ≤ ‖B‖ * ‖u t‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg (u t)))).mpr fun x => ?_
  rw [heatSlabCoefficientCLM_apply]
  exact ((B (t, x)).le_opNorm _).trans
    (mul_le_mul (B.norm_coe_le_norm (t, x)) ((u t).norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace E] in
private theorem torusFieldL1Norm_heatSlabCoefficient_le {a b : ℝ}
    (B : C(Icc a b × Torus2, E →L[ℝ] E)) (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    torusFieldL1Norm (heatSlabCoefficientCLM B u t) ≤ ‖B‖ * torusFieldL1Norm (u t) := by
  rw [torusFieldL1Norm, torusFieldL1Norm, ← integral_const_mul]
  apply integral_mono (integrable_torus_field_norm _)
    ((integrable_torus_field_norm (u t)).const_mul ‖B‖)
  intro x
  dsimp only
  rw [heatSlabCoefficientCLM_apply]
  exact ((B (t, x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm (t, x)) (norm_nonneg _))

private theorem exists_midpoint_absorption_length {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ s, 0 ≤ s → s ≤ d → 4 * C * M * Real.sqrt (s / 2) ≤ 1 / 2 := by
  let H (s : ℝ) := 4 * C * M * Real.sqrt (s / 2)
  have hH : Continuous H := continuous_const.mul ((continuous_id.div_const 2).sqrt)
  have hH₀ : H 0 = 0 := by simp [H]
  have hHc : ContinuousAt H 0 := hH.continuousAt
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hHc (1 / 2) (by norm_num)
  let d := min 1 (δ / 2)
  refine ⟨d, lt_min zero_lt_one (half_pos hδ), min_le_left _ _, fun s hs hsd => ?_⟩
  have hDist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
    exact (hsd.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have h := hNear hDist
  rw [hH₀, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hM)
      (Real.sqrt_nonneg _))] at h
  exact h.le

/-- Internal short-slab estimate conditional on a uniform integral-norm bound
for the path. The length threshold depends only on the coefficient norm bound.
The solution and forcing terms are those of the unweighted divergence-form equation. -/
theorem exists_norm_heatSlabMild_le_of_uniform_L1 (M : ℝ) (hM : 0 ≤ M) :
    ∃ d A : ℝ, 0 < d ∧ 0 ≤ A ∧ ∀ {a b : ℝ} (hab : a ≤ b), b - a ≤ d →
      ∀ (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E))
        (c : C(Icc a b × Torus2, E →L[ℝ] E)), ‖c‖ + ∑ j, ‖B j‖ ≤ M →
      ∀ (L : ℝ), 0 ≤ L → ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) →
        (∀ t, torusFieldL1Norm (u t) ≤ L * torusFieldL1Norm f) →
        ∀ t : Icc a b, ((t : ℝ) - a) * ‖u t‖ ≤ A * (1 + L) * torusFieldL1Norm f := by
  obtain ⟨C, hC, hK⟩ := exists_smallHeatTerm_bounds (E := E)
  obtain ⟨C₀, hC₀, hFree⟩ := exists_norm_flatHeatEvolution_le_L1_small (E := E)
  obtain ⟨d, hd, hd₁, hShort⟩ := exists_midpoint_absorption_length hC hM
  let A := 2 * (C₀ + 2 * C * M)
  have hA : 0 ≤ A := mul_nonneg zero_le_two
    (add_nonneg hC₀ (mul_nonneg (mul_nonneg zero_le_two hC) hM))
  refine ⟨d, A, hd, hA, fun {a b} hab hLen B c hCoef L hL f u hu huL t => ?_⟩
  let W : C(Icc a b, C(Torus2, E)) :=
    ⟨fun r => ((r : ℝ) - a) • u r,
      (continuous_subtype_val.sub continuous_const).smul u.continuous⟩
  let N := ‖W‖
  let F := torusFieldL1Norm f
  let θ := Real.sqrt ((b - a) / 2)
  let coeff (i : Option (Fin 2)) := i.elim c B
  let P (i : Option (Fin 2)) := heatSlabCoefficientCLM (coeff i) u
  let T (i : Option (Fin 2)) (q : Icc a b) :=
    weightedHeatVolterraIntegral (smallHeatTerm i) 0 a (IccExtend hab (P i)) q
  have hF : 0 ≤ F := torusFieldL1Norm_nonneg f
  have hN : 0 ≤ N := norm_nonneg W
  have hθ : 0 ≤ θ := Real.sqrt_nonneg _
  have hBd : (∑ i, ‖coeff i‖) ≤ M := by
    simpa only [coeff, Fintype.sum_option, Option.elim_none, Option.elim_some] using hCoef
  have hAbsorb : 4 * C * M * θ ≤ 1 / 2 := hShort _ (sub_nonneg.mpr hab) hLen
  have hθ₁ : θ ≤ 1 := by
    refine (Real.sqrt_le_sqrt (show (b - a) / 2 ≤ 1 by linarith [hLen.trans hd₁])).trans_eq ?_
    exact Real.sqrt_one
  have hWt (q : Icc a b) : ((q : ℝ) - a) * ‖u q‖ ≤ N := by
    have h := W.norm_coe_le_norm q
    change ‖((q : ℝ) - a) • u q‖ ≤ N at h
    simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr q.property.1)] using h
  have hMild (q : Icc a b) : u q =
      flatHeatEvolution (Real.toNNReal ((q : ℝ) - a)) f + ∑ i, T i q := by
    simpa only [T, P, coeff, Fintype.sum_option, Option.elim_none, Option.elim_some,
      smallHeatTerm_none, smallHeatTerm_some, weightedHeatSlabRhs, zero_mul, neg_zero,
      Real.exp_zero, one_smul, add_assoc] using hu q
  have hPoint (q : Icc a b) :
      ((q : ℝ) - a) * ‖u q‖ ≤ (C₀ + 2 * C * M * L) * F + (1 / 2 : ℝ) * N := by
    let τ := (q : ℝ) - a
    have hτ : 0 ≤ τ := sub_nonneg.mpr q.property.1
    rcases hτ.eq_or_lt with hτ₀ | hτp
    · change τ * ‖u q‖ ≤ _
      rw [← hτ₀, zero_mul]
      positivity
    have hτb : τ ≤ b - a := sub_le_sub_right q.property.2 a
    have hτ₁ : τ ≤ 1 := hτb.trans (hLen.trans hd₁)
    have hH : τ * ‖flatHeatEvolution (Real.toNNReal τ) f‖ ≤ C₀ * F := by
      refine (mul_le_mul_of_nonneg_left (hFree τ hτp hτ₁ f) hτ).trans_eq ?_
      calc
        _ = (C₀ * F) * (τ * τ⁻¹) := by dsimp only [F]; ring
        _ = _ := by rw [mul_inv_cancel₀ hτp.ne', mul_one]
    have hTerm (i : Option (Fin 2)) :
        τ * ‖T i q‖ ≤ (2 * C * L * F + 4 * C * θ * N) * ‖coeff i‖ := by
      have hG (r : ℝ) (hr : r ∈ Icc a (q : ℝ)) :
          torusFieldL1Norm (IccExtend hab (P i) r) ≤ ‖coeff i‖ * (L * F) := by
        have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans q.property.2⟩
        rw [IccExtend_of_mem hab _ hr']
        exact (torusFieldL1Norm_heatSlabCoefficient_le (coeff i) u ⟨r, hr'⟩).trans
          (mul_le_mul_of_nonneg_left (huL ⟨r, hr'⟩) (norm_nonneg (coeff i)))
      have hSize (r : ℝ) (hr : r ∈ Icc a (q : ℝ)) :
          (r - a) * ‖IccExtend hab (P i) r‖ ≤ ‖coeff i‖ * N := by
        have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans q.property.2⟩
        rw [IccExtend_of_mem hab _ hr']
        calc
          _ ≤ (r - a) * (‖coeff i‖ * ‖u ⟨r, hr'⟩‖) :=
            mul_le_mul_of_nonneg_left (norm_heatSlabCoefficient_apply_le (coeff i) u _)
              (sub_nonneg.mpr hr.1)
          _ = ‖coeff i‖ * ((r - a) * ‖u ⟨r, hr'⟩‖) := mul_left_comm _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hWt ⟨r, hr'⟩) (norm_nonneg (coeff i))
      have hEst := norm_midpoint_heatVolterra_le (smallHeatTerm (E := E) i) hC
        (sub_pos.mp hτp) hτ₁ (fun r hr hr₁ => (hK i r hr hr₁).1)
        (fun r hr hr₁ => (hK i r hr hr₁).2) (IccExtend hab (P i))
        (intervalIntegrable_smallHeatTerm hab i (P i) q) hG hSize
      have hS : Real.sqrt (τ / 2) ≤ θ := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right hτb zero_le_two)
      have hM₁ : 0 ≤ 2 * C * (‖coeff i‖ * (L * F)) := by positivity
      have hM₂ : 0 ≤ 4 * C * (‖coeff i‖ * N) := by positivity
      exact hEst.trans ((add_le_add (mul_le_mul_of_nonneg_left (hS.trans hθ₁) hM₁)
        (mul_le_mul_of_nonneg_left hS hM₂)).trans_eq (by ring))
    have hSum : (∑ i, τ * ‖T i q‖) ≤ 2 * C * M * L * F + (1 / 2 : ℝ) * N := by
      calc
        _ ≤ ∑ i, (2 * C * L * F + 4 * C * θ * N) * ‖coeff i‖ :=
          Finset.sum_le_sum fun i _ => hTerm i
        _ = (2 * C * L * F + 4 * C * θ * N) * ∑ i, ‖coeff i‖ :=
          (Finset.mul_sum ..).symm
        _ ≤ (2 * C * L * F + 4 * C * θ * N) * M :=
          mul_le_mul_of_nonneg_left hBd (by positivity)
        _ = 2 * C * M * L * F + (4 * C * M * θ) * N := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hAbsorb hN)
    have hTriangle : ‖u q‖ ≤ ‖flatHeatEvolution (Real.toNNReal τ) f‖ + ∑ i, ‖T i q‖ := by
      rw [hMild q]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    calc
      τ * ‖u q‖ ≤ τ * (‖flatHeatEvolution (Real.toNNReal τ) f‖ + ∑ i, ‖T i q‖) :=
        mul_le_mul_of_nonneg_left hTriangle hτ
      _ = τ * ‖flatHeatEvolution (Real.toNNReal τ) f‖ + ∑ i, τ * ‖T i q‖ := by
        rw [mul_add, Finset.mul_sum]
      _ ≤ C₀ * F + (2 * C * M * L * F + (1 / 2 : ℝ) * N) := add_le_add hH hSum
      _ = _ := by ring
  have hPath : N ≤ (C₀ + 2 * C * M * L) * F + (1 / 2 : ℝ) * N := by
    apply (ContinuousMap.norm_le W (by positivity)).mpr
    intro q
    change ‖((q : ℝ) - a) • u q‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr q.property.1)]
    exact hPoint q
  have hSize : N ≤ 2 * (C₀ + 2 * C * M * L) * F := by
    linarith only [hPath]
  refine (hWt t).trans (hSize.trans (mul_le_mul_of_nonneg_right ?_ hF))
  have hA' : 2 * (C₀ + 2 * C * M * L) ≤ A * (1 + L) := by
    dsimp only [A]
    have h := add_nonneg (mul_nonneg hC₀ hL) (mul_nonneg (mul_nonneg zero_le_two hC) hM)
    linarith only [h]
  exact hA'

end Smoothing

section IntegralPathBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem torusFieldL1Norm_convolution_le (k : Torus2 → ℝ) (hk : Continuous k)
    (f v : C(Torus2, E)) (hv : ∀ x, v x = ∫ y : Torus2, k (x - y) • f y) :
    torusFieldL1Norm v ≤ (∫ y : Torus2, ‖k y‖) * torusFieldL1Norm f := by
  let g (x y : Torus2) := ‖k (x - y)‖ * ‖f y‖
  have hG : Continuous (Function.uncurry g) :=
    (hk.comp (continuous_fst.sub continuous_snd)).norm.mul
      (f.continuous.norm.comp continuous_snd)
  have hI : Integrable (Function.uncurry g) (volume.prod volume) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt (x : Torus2) : Integrable (g x) volume :=
    (((hk.comp (continuous_const.sub continuous_id)).norm).mul
      f.continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    torusFieldL1Norm v ≤ ∫ x : Torus2, ∫ y : Torus2, g x y := by
      apply integral_mono (integrable_torus_field_norm v) hI.integral_prod_left
      intro x
      change ‖v x‖ ≤ ∫ y : Torus2, g x y
      rw [hv]
      exact norm_integral_le_of_norm_le (hInt x)
        (Eventually.of_forall fun y => (norm_smul (k (x - y)) (f y)).le)
    _ = ∫ y : Torus2, ∫ x : Torus2, g x y := integral_integral_swap hI
    _ = _ := by
      simp only [g, integral_mul_const, integral_sub_right_eq_self (fun z => ‖k z‖),
        integral_const_mul, torusFieldL1Norm]

/-- The flat heat path is contractive in the integral norm at all nonnegative delays. -/
theorem torusFieldL1Norm_flatHeatEvolution_le (t : ℝ≥0) (f : C(Torus2, E)) :
    torusFieldL1Norm (flatHeatEvolution t f) ≤ torusFieldL1Norm f := by
  by_cases ht : (0 : ℝ) < t
  · have h := torusFieldL1Norm_convolution_le _ (continuous_torusHeatKernel ht) f _
      (flatHeatEvolution_apply_pos_kernel_sub ht f)
    have hEq : (∫ y : Torus2, ‖torusHeatKernel t y‖) = 1 := by
      simp only [Real.norm_of_nonneg (torusHeatKernel_pos ht _).le, integral_torusHeatKernel ht]
    simpa only [hEq, one_mul] using h
  · have ht₀ : t = 0 := by
      apply NNReal.eq
      exact le_antisymm (le_of_not_gt ht) t.property
    simp only [ht₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, le_refl]

/-- The first derivative of the flat evolution has an integral-to-integral
bound of order \(r^{-1/2}\). -/
theorem exists_torusFieldL1Norm_flatHeatEvolutionPartial_le (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ f : C(Torus2, E),
      torusFieldL1Norm (flatHeatEvolutionPartial j r f) ≤
        (C * r ^ (-(1 / 2 : ℝ))) * torusFieldL1Norm f := by
  obtain ⟨C, hC, hB⟩ := exists_integral_norm_torusPartial_torusHeatKernel_le j
  refine ⟨C, hC, fun r hr f => ?_⟩
  have h := torusFieldL1Norm_convolution_le _
    (continuous_torusPartial ((contDiff_torusHeatKernel_spatial hr).of_le (by simp)) j) f _
    (flatHeatEvolutionPartial_apply_pos j hr f)
  exact h.trans (mul_le_mul_of_nonneg_right (hB r hr) (torusFieldL1Norm_nonneg f))

private theorem exists_smallHeatTerm_L1_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option (Fin 2)) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ f : C(Torus2, E), torusFieldL1Norm (smallHeatTerm i r f) ≤
        (C * (Real.sqrt r)⁻¹) * torusFieldL1Norm f := by
  choose B hB hF using exists_torusFieldL1Norm_flatHeatEvolutionPartial_le (E := E)
  let C := 1 + ∑ j : Fin 2, B j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i)
  have hB' (j : Fin 2) : B j ≤ C :=
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, zero_le_one.trans hC, fun i r hr hr₁ f => ?_⟩
  have hs : 0 < Real.sqrt r := Real.sqrt_pos_of_pos hr
  have hs₁ : Real.sqrt r ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr₁
  cases i with
  | none =>
      have h₁ : 1 ≤ C * (Real.sqrt r)⁻¹ := by
        simpa only [one_mul] using mul_le_mul hC ((one_le_inv₀ hs).mpr hs₁) zero_le_one
          (zero_le_one.trans hC)
      rw [smallHeatTerm_none]
      exact (torusFieldL1Norm_flatHeatEvolution_le _ f).trans
        (le_mul_of_one_le_left (torusFieldL1Norm_nonneg _) h₁)
  | some j =>
      rw [smallHeatTerm_some, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
      exact (hF j r hr f).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB' j) (Real.rpow_nonneg hr.le _))
        (torusFieldL1Norm_nonneg f))

omit [CompleteSpace E] in
private noncomputable def torusL1CLM :
    C(Torus2, E) →L[ℝ] MeasureTheory.Lp E 1 (volume : Measure Torus2) :=
  ContinuousMap.toLp (1 : ℝ≥0∞) volume ℝ

omit [CompleteSpace E] in
private theorem norm_torusL1CLM (f : C(Torus2, E)) :
    ‖torusL1CLM f‖ = torusFieldL1Norm f := by
  rw [MeasureTheory.L1.norm_def, torusFieldL1Norm,
    integral_norm_eq_lintegral_enorm f.continuous.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := (1 : ℝ≥0∞)) (volume : Measure Torus2) f).mono
    (fun _ h => congrArg enorm h)

private theorem norm_torusL1CLM_smallHeatVolterra_le {a b : ℝ} (hab : a ≤ b)
    (i : Option (Fin 2)) {C M : ℝ} (hC : 0 ≤ C)
    (hK : ∀ r, 0 < r → r ≤ 1 → ∀ f : C(Torus2, E),
      torusFieldL1Norm (smallHeatTerm i r f) ≤ (C * (Real.sqrt r)⁻¹) * torusFieldL1Norm f)
    (g : C(Icc a b, C(Torus2, E))) (t : Icc a b) (ht : (t : ℝ) - a ≤ 1)
    (hg : ∀ s : Icc a b, torusFieldL1Norm (g s) ≤ M) :
    ‖torusL1CLM (weightedHeatVolterraIntegral (smallHeatTerm i) 0 a (IccExtend hab g) t)‖ ≤
      2 * C * M * Real.sqrt ((t : ℝ) - a) := by
  let Q := torusL1CLM (E := E)
  let B (s : ℝ) := (C * M) * (Real.sqrt ((t : ℝ) - s))⁻¹
  have hB : IntervalIntegrable B volume a t :=
    (intervalIntegrable_invSqrt_delay t.property.1).const_mul _
  have hDom : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc a (t : ℝ) →
      ‖Q (smallHeatTerm i ((t : ℝ) - s) (IccExtend hab g s))‖ ≤ B s := by
    filter_upwards [(volume : Measure ℝ).ae_ne (t : ℝ)] with s hs hmem
    have hs' : s ∈ Icc a b := ⟨hmem.1.le, hmem.2.trans t.property.2⟩
    have hr : 0 < (t : ℝ) - s := sub_pos.mpr (lt_of_le_of_ne hmem.2 hs)
    have hr₁ : (t : ℝ) - s ≤ 1 := (sub_le_sub_left hmem.1.le _).trans ht
    have hPos : 0 ≤ C * (Real.sqrt ((t : ℝ) - s))⁻¹ :=
      mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _))
    change ‖torusL1CLM (smallHeatTerm i ((t : ℝ) - s) (IccExtend hab g s))‖ ≤ B s
    rw [norm_torusL1CLM, IccExtend_of_mem hab _ hs']
    exact (hK ((t : ℝ) - s) hr hr₁ (g ⟨s, hs'⟩)).trans
      ((mul_le_mul_of_nonneg_left (hg ⟨s, hs'⟩) hPos).trans_eq (mul_right_comm _ _ _))
  change ‖Q (weightedHeatVolterraIntegral (smallHeatTerm i) 0 a (IccExtend hab g) t)‖ ≤ _
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← Q.intervalIntegral_comp_comm (intervalIntegrable_smallHeatTerm hab i g t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le t.property.1 hDom hB).trans_eq ?_
  dsimp only [B]
  rw [intervalIntegral.integral_const_mul, integral_invSqrt_delay t.property.1]
  ring

/-- On short slabs the integral norm of the unweighted mild path is uniformly
bounded by twice the integral norm of its datum. The length is uniform in
the initial time and within a fixed bound on the coefficients. -/
theorem exists_torusFieldL1Norm_heatSlabMild_le_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a b : ℝ} (hab : a ≤ b), b - a ≤ d →
      ∀ (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E))
        (c : C(Icc a b × Torus2, E →L[ℝ] E)), ‖c‖ + ∑ j, ‖B j‖ ≤ M →
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) →
        ∀ t, torusFieldL1Norm (u t) ≤ 2 * torusFieldL1Norm f := by
  obtain ⟨C, hC, hK⟩ := exists_smallHeatTerm_L1_bound (E := E)
  obtain ⟨d, hd, hd₁, hShort⟩ := exists_midpoint_absorption_length hC hM
  refine ⟨d / 2, half_pos hd, fun {a b} hab hLen B c hCoef f u hu t => ?_⟩
  let Q := torusL1CLM (E := E)
  let V : C(Icc a b, MeasureTheory.Lp E 1 (volume : Measure Torus2)) :=
    ⟨fun r => Q (u r), Q.continuous.comp u.continuous⟩
  let N := ‖V‖
  let F := torusFieldL1Norm f
  let θ := Real.sqrt (b - a)
  let coeff (i : Option (Fin 2)) := i.elim c B
  let P (i : Option (Fin 2)) := heatSlabCoefficientCLM (coeff i) u
  let T (i : Option (Fin 2)) (q : Icc a b) :=
    weightedHeatVolterraIntegral (smallHeatTerm i) 0 a (IccExtend hab (P i)) q
  have hN : 0 ≤ N := norm_nonneg _
  have hF : 0 ≤ F := torusFieldL1Norm_nonneg f
  have hθ : 0 ≤ θ := Real.sqrt_nonneg _
  have hB' : (∑ i, ‖coeff i‖) ≤ M := by
    simpa only [coeff, Fintype.sum_option, Option.elim_none, Option.elim_some] using hCoef
  have hAbsorb : 2 * C * M * θ ≤ 1 / 2 := by
    have h := hShort (2 * (b - a)) (by positivity) (by linarith only [hLen])
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h
    change 4 * C * M * θ ≤ 1 / 2 at h
    have hPos := mul_nonneg (mul_nonneg hC hM) hθ
    linarith only [h, hPos]
  have hLen₁ : b - a ≤ 1 := by linarith only [hLen, hd₁]
  have hV (q : Icc a b) : torusFieldL1Norm (u q) ≤ N := by
    have h := V.norm_coe_le_norm q
    change ‖torusL1CLM (u q)‖ ≤ N at h
    rwa [norm_torusL1CLM] at h
  have hU (q : Icc a b) : u q =
      flatHeatEvolution (Real.toNNReal ((q : ℝ) - a)) f + ∑ i, T i q := by
    simpa only [T, P, coeff, Fintype.sum_option, Option.elim_none, Option.elim_some,
      smallHeatTerm_none, smallHeatTerm_some, weightedHeatSlabRhs, zero_mul, neg_zero,
      Real.exp_zero, one_smul, add_assoc] using hu q
  have hPoint (q : Icc a b) : ‖V q‖ ≤ F + (1 / 2 : ℝ) * N := by
    have hTerm (i : Option (Fin 2)) : ‖Q (T i q)‖ ≤ (2 * C * N * θ) * ‖coeff i‖ := by
      have hSize (r : Icc a b) : torusFieldL1Norm (P i r) ≤ ‖coeff i‖ * N :=
        (torusFieldL1Norm_heatSlabCoefficient_le (coeff i) u r).trans
          (mul_le_mul_of_nonneg_left (hV r) (norm_nonneg (coeff i)))
      have ht : (q : ℝ) - a ≤ b - a := sub_le_sub_right q.property.2 a
      have h := norm_torusL1CLM_smallHeatVolterra_le hab i hC (hK i)
        (P i) q (ht.trans hLen₁) hSize
      have hNonneg : 0 ≤ 2 * C * (‖coeff i‖ * N) := by positivity
      exact h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hNonneg).trans_eq
        (by ring))
    have hSum : (∑ i, ‖Q (T i q)‖) ≤ (1 / 2 : ℝ) * N := by
      calc
        _ ≤ ∑ i, (2 * C * N * θ) * ‖coeff i‖ := Finset.sum_le_sum fun i _ => hTerm i
        _ = (2 * C * N * θ) * ∑ i, ‖coeff i‖ := (Finset.mul_sum ..).symm
        _ ≤ (2 * C * N * θ) * M := mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = (2 * C * M * θ) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hN
    have hFree : ‖Q (flatHeatEvolution (Real.toNNReal ((q : ℝ) - a)) f)‖ ≤ F := by
      change ‖torusL1CLM (flatHeatEvolution (Real.toNNReal ((q : ℝ) - a)) f)‖ ≤ F
      rw [norm_torusL1CLM]
      exact torusFieldL1Norm_flatHeatEvolution_le _ f
    change ‖Q (u q)‖ ≤ _
    rw [hU q, map_add, map_sum]
    exact (norm_add_le _ _).trans (add_le_add hFree ((norm_sum_le _ _).trans hSum))
  have h := (ContinuousMap.norm_le V (by positivity)).mpr hPoint
  exact (hV t).trans (by change N ≤ 2 * F; linarith only [h])

/-- Short-slab \(L^1\)-to-\(C^0\) gain for the divergence-form mild evolution.
The constants are uniform in the real slab endpoints and in coefficients with
the prescribed supremum bound. -/
theorem exists_norm_heatSlabMild_le_L1_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ d A : ℝ, 0 < d ∧ 0 ≤ A ∧ ∀ {a b : ℝ} (hab : a ≤ b), b - a ≤ d →
      ∀ (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E))
        (c : C(Icc a b × Torus2, E →L[ℝ] E)), ‖c‖ + ∑ j, ‖B j‖ ≤ M →
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) →
        ∀ t : Icc a b, ((t : ℝ) - a) * ‖u t‖ ≤ A * torusFieldL1Norm f := by
  obtain ⟨d₀, A, hd₀, hA, hSmooth⟩ := exists_norm_heatSlabMild_le_of_uniform_L1 (E := E) M hM
  obtain ⟨d₁, hd₁, hIntegral⟩ := exists_torusFieldL1Norm_heatSlabMild_le_short (E := E) M hM
  refine ⟨min d₀ d₁, 3 * A, lt_min hd₀ hd₁, mul_nonneg (by norm_num) hA, ?_⟩
  intro a b hab hLen B c hCoef f u hu t
  have hL := hIntegral hab (hLen.trans (min_le_right _ _)) B c hCoef f u hu
  have h := hSmooth hab (hLen.trans (min_le_left _ _)) B c hCoef 2 (by norm_num) f u hu hL t
  exact h.trans_eq (by ring)

end IntegralPathBound

end YangMillsGlobal

end
