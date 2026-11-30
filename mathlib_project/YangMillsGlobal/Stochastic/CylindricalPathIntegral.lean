/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalIntegration
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.UniformSpace.HeineCantor
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Separable time kernels and the frozen path integral

Smooth matrix entries of a spatial operator kernel give fixed scalar tests
in the standard orthonormal basis used by `pairKernel`. For a separable time
coefficient, its derivative acts only on that coefficient in the pathwise
integration-by-parts formula of R-028.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The `(j,i)` matrix entry of a smooth spatial kernel as a fixed scalar
test, in the basis used in the frozen distribution pairing. -/
@[expose] noncomputable def pairKernelMatrixTest (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (i j : Fin (Module.finrank ℝ Y)) : testFunctions :=
  ⟨fun y => inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i)),
    (innerSL ℝ (stdOrthonormalBasis ℝ Y j)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ Y (stdOrthonormalBasis ℝ Y i)).contDiff.comp hK)⟩

/-- For a smooth kernel every entry follows the smooth-test branch of
`pairKernel`. -/
theorem pairKernel_eq_sum_matrixTests (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) :
    pairKernel u K = ∑ i, ∑ j,
      inner ℝ (u (pairKernelMatrixTest K hK i j)) (stdOrthonormalBasis ℝ Y i) •
        stdOrthonormalBasis ℝ Y j := by
  unfold pairKernel
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun y => inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i)))
      ∈ testFunctions := (pairKernelMatrixTest K hK i j).property
  simp only [dite_eq_left h, pairKernelMatrixTest]

/-- A scalar spatially constant multiple of a smooth kernel can be pulled
out of the frozen pairing. -/
theorem pairKernel_smul_of_contDiff (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (c : ℝ) :
    pairKernel u (fun y => c • K y) = c • pairKernel u K := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) ((fun y => c • K y) ∘ torusProj) := hK.const_smul c
  have htest (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun y => c • K y) hc i j = c • pairKernelMatrixTest K hK i j := by
    apply Subtype.ext
    funext y
    change inner ℝ _ ((c • K y) (stdOrthonormalBasis ℝ Y i)) =
      c • inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i))
    rw [smul_apply, real_inner_smul_right, smul_eq_mul]
  rw [pairKernel_eq_sum_matrixTests _ _ hc, pairKernel_eq_sum_matrixTests _ _ hK]
  simp only [htest, map_smul, real_inner_smul_left, Finset.smul_sum, smul_smul]

/-- Postcomposition by a fixed continuous linear map commutes with the
frozen pairing of a smooth spatial kernel. -/
theorem pairKernel_clm_comp_of_contDiff (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (Λ : Y →L[ℝ] Y) :
    pairKernel u (fun y => Λ.comp (K y)) = Λ (pairKernel u K) := by
  have hΛK : ContDiff ℝ (⊤ : ℕ∞) ((fun y => Λ.comp (K y)) ∘ torusProj) :=
    (ContinuousLinearMap.compL ℝ Y Y Y Λ).contDiff.comp hK
  set e := stdOrthonormalBasis ℝ Y with he
  have htest (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun y => Λ.comp (K y)) hΛK i j =
        ∑ c, inner ℝ (e j) (Λ (e c)) • pairKernelMatrixTest K hK i c := by
    apply Subtype.ext
    funext y
    simp only [pairKernelMatrixTest, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← e.sum_repr' (K y (e i))]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [pairKernel_eq_sum_matrixTests _ _ hΛK, pairKernel_eq_sum_matrixTests _ _ hK]
  simp only [htest, map_sum, map_smul, sum_inner, real_inner_smul_left, Finset.sum_smul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext c
    rw [← e.sum_repr' (Λ (e c))]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- The output coordinate of the frozen pairing is the sum of the tested
input coordinates. -/
theorem inner_pairKernel_eq_sum_matrixTests (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (j : Fin (Module.finrank ℝ Y)) :
    inner ℝ (stdOrthonormalBasis ℝ Y j) (pairKernel u K) =
      ∑ i, inner ℝ (u (pairKernelMatrixTest K hK i j)) (stdOrthonormalBasis ℝ Y i) := by
  rw [pairKernel_eq_sum_matrixTests _ _ hK, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ Y).orthonormal]
  simp

/-- The frozen integral of a separable smooth kernel retains both endpoint
pairings and differentiates the scalar time coefficient. -/
theorem noisePathIntegral_smul_of_contDiff (w : ℝ → TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (r t : ℝ) :
    noisePathIntegral w (fun s y => a s • K y) r t =
      a t • pairKernel (w t) K - a r • pairKernel (w r) K -
        ∫ s in r..t, deriv a s • pairKernel (w s) K := by
  have hderiv (s : ℝ) (y : Torus2) :
      deriv (fun q => a q • K y) s = deriv a s • K y :=
    ((ha.differentiable_one s).hasDerivAt.smul_const (K y)).deriv
  simp only [noisePathIntegral, hderiv, pairKernel_smul_of_contDiff _ _ hK]

private noncomputable def intervalGrid (r t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  r + (t - r) * j / (n + 1)

private theorem intervalGrid_zero (r t : ℝ≥0) (n : ℕ) : intervalGrid r t n 0 = r := by
  simp [intervalGrid]

private theorem intervalGrid_last {r t : ℝ≥0} (hrt : r ≤ t) (n : ℕ) :
    intervalGrid r t n (n + 1) = t := by
  simp only [intervalGrid, Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel_right₀ _ (by positivity), add_tsub_cancel_of_le hrt]

private theorem monotone_intervalGrid (r t : ℝ≥0) (n : ℕ) :
    Monotone (intervalGrid r t n) := by
  intro i j hij
  dsimp only [intervalGrid]
  gcongr

private theorem intervalGrid_mem_Icc {r t : ℝ≥0} (hrt : r ≤ t)
    (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    (intervalGrid r t n j : ℝ) ∈ Icc (r : ℝ) (t : ℝ) := by
  have hm := monotone_intervalGrid r t n
  exact ⟨NNReal.coe_le_coe.mpr (by simpa only [intervalGrid_zero] using hm (Nat.zero_le j)),
    NNReal.coe_le_coe.mpr (by simpa only [intervalGrid_last hrt] using hm hj)⟩

private theorem intervalGrid_sub_succ {r t : ℝ≥0} (hrt : r ≤ t) (n i : ℕ) :
    (intervalGrid r t n (i + 1) : ℝ) - intervalGrid r t n i = ((t : ℝ) - r) / (n + 1) := by
  push_cast [intervalGrid, NNReal.coe_sub hrt]
  ring

private theorem tendsto_intervalGridWidth (r t : ℝ≥0) :
    Tendsto (fun n : ℕ => ((t : ℝ) - r) / (n + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem tendsto_weighted_grid_increment {X a : ℝ → ℝ} {r t : ℝ≥0} (hrt : r ≤ t)
    (hX : ContinuousOn X (Icc (r : ℝ) (t : ℝ))) (ha : ContDiff ℝ 1 a) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1),
      a (intervalGrid r t n j) * (X (intervalGrid r t n (j + 1)) - X (intervalGrid r t n j)))
      atTop (𝓝 (a t * X t - a r * X r - ∫ s in (r : ℝ)..(t : ℝ), deriv a s * X s)) := by
  let q (n j : ℕ) : ℝ := intervalGrid r t n j
  let S (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1),
    (a (q n (j + 1)) - a (q n j)) * X (q n (j + 1))
  have hIBP (n : ℕ) : (∑ j ∈ Finset.range (n + 1),
      a (q n j) * (X (q n (j + 1)) - X (q n j))) = a t * X t - a r * X r - S n := by
    calc
      _ = ∑ j ∈ Finset.range (n + 1), ((a (q n (j + 1)) * X (q n (j + 1)) -
          a (q n j) * X (q n j)) - (a (q n (j + 1)) - a (q n j)) * X (q n (j + 1))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => a (q n j) * X (q n j))]
        simp only [q, intervalGrid_last hrt, intervalGrid_zero, S]
  have hmono (n : ℕ) : Monotone (q n) :=
    NNReal.coe_mono.comp (monotone_intervalGrid r t n)
  have hsub (n j : ℕ) (hj : j < n + 1) :
      Icc (q n j) (q n (j + 1)) ⊆ Icc (r : ℝ) (t : ℝ) :=
    Icc_subset_Icc (intervalGrid_mem_Icc hrt n (Nat.le_of_lt hj)).1
      (intervalGrid_mem_Icc hrt n hj).2
  have hd : Continuous (deriv a) := ha.continuous_deriv_one
  have hcell (n j : ℕ) (hj : j < n + 1) :
      IntervalIntegrable (fun s => deriv a s * X s) volume (q n j) (q n (j + 1)) := by
    refine (hd.continuousOn.mul hX).mono ?_ |>.intervalIntegrable
    rw [uIcc_of_le (hmono n (Nat.le_succ j))]
    exact hsub n j hj
  have herr (n : ℕ) : S n - (∫ s in (r : ℝ)..(t : ℝ), deriv a s * X s) =
      ∑ j ∈ Finset.range (n + 1), ∫ s in q n j..q n (j + 1),
        deriv a s * (X (q n (j + 1)) - X s) := by
    have hpart := intervalIntegral.sum_integral_adjacent_intervals (hcell n)
    have hstart : q n 0 = r := congrArg (fun z : ℝ≥0 => (z : ℝ)) (intervalGrid_zero r t n)
    have hstop : q n (n + 1) = t := congrArg (fun z : ℝ≥0 => (z : ℝ)) (intervalGrid_last hrt n)
    rw [← hstop, ← hstart, ← hpart]
    change (∑ j ∈ Finset.range (n + 1), _) - (∑ j ∈ Finset.range (n + 1), _) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hFTC := intervalIntegral.integral_deriv_eq_sub
      (fun s _ => ha.differentiable_one s)
      (hd.intervalIntegrable (a := q n j) (b := q n (j + 1)) (μ := volume))
    have hc : IntervalIntegrable (fun s => deriv a s * X (q n (j + 1))) volume
        (q n j) (q n (j + 1)) :=
      (hd.mul continuous_const).intervalIntegrable _ _
    rw [← hFTC, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hc (hcell n j (Finset.mem_range.1 hj))]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hS : Tendsto S atTop (𝓝 (∫ s in (r : ℝ)..(t : ℝ), deriv a s * X s)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
      (s := Icc (r : ℝ) (t : ℝ)) hd.continuousOn).isBounded.exists_norm_le
    let M := max M₀ 0
    have hM (s : ℝ) (hs : s ∈ Icc (r : ℝ) (t : ℝ)) : ‖deriv a s‖ ≤ M :=
      (hM₀ _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    have hMnonneg : 0 ≤ M := le_max_right _ _
    have ht : 0 ≤ (t : ℝ) - r := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt)
    let η := ε / (M * ((t : ℝ) - r) + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hX) η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_intervalGridWidth r t).eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, herr]
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), ‖∫ s in q n j..q n (j + 1),
          deriv a s * (X (q n (j + 1)) - X s)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), M * η * (q n (j + 1) - q n j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have hjle := hmono n (Nat.le_succ j)
        rw [← abs_of_nonneg (sub_nonneg.mpr hjle)]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [uIoc_of_le hjle] at hs
        have hs' : s ∈ Icc (r : ℝ) (t : ℝ) := hsub n j hj' ⟨hs.1.le, hs.2⟩
        have hs'' : dist (q n (j + 1)) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact (sub_lt_sub_left hs.1 _).trans
            ((intervalGrid_sub_succ hrt n j).trans_lt (hN n hn))
        have hx := hclose (q n (j + 1)) (intervalGrid_mem_Icc hrt n hj') s hs' hs''
        rw [dist_eq_norm] at hx
        exact (norm_mul _ _).trans_le
          (mul_le_mul (hM s hs') hx.le (norm_nonneg _) hMnonneg)
      _ = M * η * ((t : ℝ) - r) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        simp only [q, intervalGrid_zero, intervalGrid_last hrt]
      _ < ε := by
        have heq : η * (M * ((t : ℝ) - r) + 1) = ε :=
          div_mul_cancel₀ _ (by positivity)
        nlinarith only [heq, hη]
  refine (tendsto_const_nhds.sub hS).congr fun n => ?_
  exact (hIBP n).symm

/-- A fixed spatial test times a continuous scalar time coefficient. -/
@[expose] noncomputable def cylindricalSeparableIntegrand (a : ℝ → ℝ)
    (φ : testFunctions) (v : Y) (z : ℝ × Torus2) : Y :=
  a z.1 • ((φ : Torus2 → ℝ) z.2 • v)

omit [FiniteDimensional ℝ Y] in
private theorem continuous_cylindricalSeparableIntegrand (a : ℝ → ℝ) (ha : Continuous a)
    (φ : testFunctions) (v : Y) : Continuous (cylindricalSeparableIntegrand a φ v) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.property
  have hc : Continuous (fun z : ℝ × Torus2 => (φ : Torus2 → ℝ) z.2) :=
    (continuous_of_continuous_comp_torusProj hφ.continuous).comp continuous_snd
  exact (ha.comp continuous_fst).smul (hc.smul continuous_const)

omit [FiniteDimensional ℝ Y] in
private theorem contDiff_cylindricalSeparableIntegrand (a : ℝ → ℝ)
    (φ : testFunctions) (v : Y) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => cylindricalSeparableIntegrand a φ v (s, torusProj x)) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.property
  exact (hφ.smul contDiff_const).const_smul (a s)

private noncomputable def weightedTestWindow (t : ℝ≥0) (a : ℝ → ℝ) (ha : Continuous a)
    (φ : testFunctions) (v : Y) : cylindricalIntervalClosure Y :=
  let K := cylindricalSeparableIntegrand a φ v
  let hK := (continuous_cylindricalSeparableIntegrand a ha φ v).continuousOn
    (s := Icc (0 : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2))
  ⟨(memLp_cylindricalTimeWindow hK).toLp (cylindricalTimeWindow t K),
    cylindricalTimeWindow_toLp_mem_closure hK
      (fun s _ => contDiff_cylindricalSeparableIntegrand a φ v s)⟩

/-- The closed-domain element for the separable test on a positive-time
interval. For ordered endpoints its representative is cut off to `(r,t]`. -/
noncomputable def cylindricalWeightedTest (r t : ℝ≥0) (a : ℝ → ℝ) (ha : Continuous a)
    (φ : testFunctions) (v : Y) : cylindricalIntervalClosure Y :=
  weightedTestWindow t a ha φ v - weightedTestWindow r a ha φ v

private theorem coe_weightedTestWindow (t : ℝ≥0) (a : ℝ → ℝ) (ha : Continuous a)
    (φ : testFunctions) (v : Y) :
    (weightedTestWindow t a ha φ v : Lp Y 2 volume) =ᵐ[volume]
      cylindricalTimeWindow t (cylindricalSeparableIntegrand a φ v) :=
  (memLp_cylindricalTimeWindow
    (continuous_cylindricalSeparableIntegrand a ha φ v).continuousOn).coeFn_toLp

/-- An almost-everywhere representative of the deterministic weighted test
on the slab with endpoints `r ≤ t`. -/
theorem coe_cylindricalWeightedTest {r t : ℝ≥0} (hrt : r ≤ t) (a : ℝ → ℝ) (ha : Continuous a)
    (φ : testFunctions) (v : Y) :
    (cylindricalWeightedTest r t a ha φ v : Lp Y 2 volume) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)).indicator (cylindricalSeparableIntegrand a φ v) := by
  let ft : Lp Y 2 (volume : Measure (ℝ × Torus2)) := weightedTestWindow t a ha φ v
  let fr : Lp Y 2 (volume : Measure (ℝ × Torus2)) := weightedTestWindow r a ha φ v
  change (ft - fr) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub ft fr,
    coe_weightedTestWindow t a ha φ v, coe_weightedTestWindow r a ha φ v] with z h ht hr
  rw [h, Pi.sub_apply, ht, hr, cylindricalTimeWindow, cylindricalTimeWindow]
  let D (u : ℝ≥0) : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (u : ℝ)
  let E : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  by_cases hz : z ∈ D r
  · have hzt : z ∈ D t := ⟨hz.1, hz.2.trans (NNReal.coe_le_coe.mpr hrt)⟩
    have hzE : z ∉ E := fun hE => hE.1.not_ge hz.2
    rw [indicator_of_mem hzt, indicator_of_mem hz, indicator_of_notMem hzE, sub_self]
  · by_cases hzt : z ∈ D t
    · have hzE : z ∈ E := ⟨lt_of_not_ge fun hrz => hz ⟨hzt.1, hrz⟩, hzt.2⟩
      rw [indicator_of_mem hzt, indicator_of_notMem hz, indicator_of_mem hzE, sub_zero]
    · have hzE : z ∉ E := fun he => hzt ⟨r.coe_nonneg.trans_lt he.1, he.2⟩
      rw [indicator_of_notMem hzt, indicator_of_notMem hz, indicator_of_notMem hzE, sub_zero]

private noncomputable def weightedGridStep (r t : ℝ≥0) (a : ℝ → ℝ)
    (φ : testFunctions) (v : Y) (n : ℕ) : cylindricalIntervalSteps Y :=
  ⟨cylindricalIntervalIntegrandLp (fun j : Fin (n + 1) => intervalGrid r t n j.val)
    (fun j => intervalGrid r t n (j.val + 1)) (fun _ => φ)
    (fun j => a (intervalGrid r t n j.val) • v),
    cylindricalIntervalIntegrandLp_mem_steps
      (fun _ => monotone_intervalGrid r t n (Nat.le_succ _)) _ _⟩

private theorem tendsto_weightedGridStep {r t : ℝ≥0} (hrt : r ≤ t)
    (a : ℝ → ℝ) (ha : Continuous a) (φ : testFunctions) (v : Y) :
    Tendsto (fun n => cylindricalIntervalStepsInclusion (weightedGridStep r t a φ v n)) atTop
      (𝓝 (cylindricalWeightedTest r t a ha φ v)) := by
  let K := cylindricalSeparableIntegrand a φ v
  let f := cylindricalWeightedTest r t a ha φ v
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  let C : Set (ℝ × Torus2) := Icc (r : ℝ) (t : ℝ) ×ˢ univ
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hDC : D ⊆ C := fun z hz => ⟨⟨hz.1.le, hz.2⟩, mem_univ z.2⟩
  have hfinite : μ D ≠ ∞ := ne_top_of_le_ne_top hC.measure_ne_top (measure_mono hDC)
  let m := μ.real D
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  let η := ε / (m + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous
      (continuous_cylindricalSeparableIntegrand a ha φ v).continuousOn) η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_intervalGridWidth r t).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  let q (j : ℕ) : ℝ := intervalGrid r t n j
  let B (j : Fin (n + 1)) := Ioc (q j.val) (q (j.val + 1))
  have hmono : Monotone q := NNReal.coe_mono.comp (monotone_intervalGrid r t n)
  have hsub (j : Fin (n + 1)) : B j ⊆ Ioc (r : ℝ) (t : ℝ) :=
    Ioc_subset_Ioc (intervalGrid_mem_Icc hrt n (Nat.le_of_lt j.isLt)).1
      (intervalGrid_mem_Icc hrt n (Nat.succ_le_of_lt j.isLt)).2
  have hdis {i j : Fin (n + 1)} (hij : i ≠ j) : Disjoint (B i) (B j) :=
    hmono.pairwise_disjoint_on_Ioc_succ (show i.val ≠ j.val from fun h => hij (Fin.ext h))
  have hcover {s : ℝ} (hs : s ∈ Ioc (r : ℝ) (t : ℝ)) : ∃ j : Fin (n + 1), s ∈ B j := by
    have hs' : s ∈ Ioc (q 0) (q (n + 1)) := by
      simpa only [q, intervalGrid_zero, intervalGrid_last hrt] using hs
    obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioc_subset_biUnion_Ioc (n + 1) q hs')
    obtain ⟨hjN, hj⟩ := mem_iUnion.1 hj
    exact ⟨⟨j, Finset.mem_range.1 hjN⟩, hj⟩
  let g := (weightedGridStep r t a φ v n : Lp Y 2 μ)
  let F := g - (f : Lp Y 2 μ)
  rw [dist_eq_norm]
  change ‖F‖ < ε
  have hg : g =ᵐ[μ] fun z =>
      ∑ j : Fin (n + 1), (B j).indicator (1 : ℝ → ℝ) z.1 • K (q j.val, z.2) := by
    have hraw := (memLp_cylindricalIntervalIntegrand
      (fun j : Fin (n + 1) => intervalGrid r t n j.val)
      (fun j => intervalGrid r t n (j.val + 1)) (fun _ => φ)
      (fun j => a (q j.val) • v)).coeFn_toLp
    filter_upwards [hraw] with z hz
    change g z = _ at hz
    rw [hz, cylindricalIntervalIntegrand]
    apply Finset.sum_congr rfl
    intro j _
    change (B j).indicator (1 : ℝ → ℝ) z.1 • ((φ : Torus2 → ℝ) z.2 • (a (q j.val) • v)) =
      (B j).indicator (1 : ℝ → ℝ) z.1 • (a (q j.val) • ((φ : Torus2 → ℝ) z.2 • v))
    rw [smul_comm ((φ : Torus2 → ℝ) z.2) (a (q j.val))]
  have hF : ∀ᵐ z ∂μ, ‖F z‖ ^ 2 ≤ D.indicator (fun _ => η ^ 2) z := by
    filter_upwards [Lp.coeFn_sub g (f : Lp Y 2 μ), hg,
      coe_cylindricalWeightedTest hrt a ha φ v] with z hz hgz hfz
    change F z = _ at hz
    rw [hz, Pi.sub_apply, hgz, hfz]
    by_cases hzD : z ∈ D
    · obtain ⟨j, hj⟩ := hcover hzD
      rw [indicator_of_mem hzD, indicator_of_mem hzD]
      have hsum : (∑ i : Fin (n + 1), (B i).indicator (1 : ℝ → ℝ) z.1 • K (q i.val, z.2)) =
          K (q j.val, z.2) := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [indicator_of_mem hj]
        · intro i _ hij
          have hi : z.1 ∉ B i := fun hi => Set.disjoint_left.1 (hdis hij) hi hj
          simp [indicator_of_notMem hi]
      rw [hsum]
      have hd : dist (q j.val, z.2) z < δ := by
        rcases z with ⟨s, x⟩
        rw [dist_prod_same_right, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hj.1.le), neg_sub]
        exact (sub_le_sub_right hj.2 _).trans_lt
          ((intervalGrid_sub_succ hrt n j.val).trans_lt (hN n hn))
      have hl := hclose (q j.val, z.2)
        ⟨intervalGrid_mem_Icc hrt n (Nat.le_of_lt j.isLt), mem_univ _⟩ z (hDC hzD) hd
      rw [dist_eq_norm] at hl
      exact pow_le_pow_left₀ (norm_nonneg _) hl.le 2
    · rw [indicator_of_notMem hzD, indicator_of_notMem hzD]
      have hzB (j : Fin (n + 1)) : z.1 ∉ B j := fun hzj => hzD (hsub j hzj)
      simp [hzB]
  have hsq : ‖F‖ ^ 2 ≤ η ^ 2 * m := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    have hnorm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
    have hbound : Integrable (D.indicator fun _ => η ^ 2) μ :=
      (integrableOn_const hfinite).integrable_indicator hD
    calc
      _ ≤ ∫ z, D.indicator (fun _ => η ^ 2) z ∂μ := integral_mono_ae hnorm hbound hF
      _ = _ := by rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm]
  apply (sq_lt_sq₀ (norm_nonneg F) hε.le).1
  calc
    ‖F‖ ^ 2 ≤ η ^ 2 * m := hsq
    _ < η ^ 2 * (m + 1) ^ 2 :=
      mul_lt_mul_of_pos_left (by nlinarith only [hm, sq_nonneg m]) (sq_pos_of_pos hη)
    _ = ε ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ (by positivity : m + 1 ≠ 0)]

section Wiener

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

/-- Testing the noise in one fixed coordinate gives a continuous real path
on every nonnegative slab. -/
theorem IsCylindricalWiener.continuousOn_inner_test
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (φ : testFunctions) (v : Y) (r t : ℝ≥0) :
    ContinuousOn (fun s : ℝ => inner ℝ (W ω s φ) v) (Icc (r : ℝ) (t : ℝ)) := by
  have hc : Continuous (fun s : ℝ => inner ℝ (W ω (s.toNNReal : ℝ) φ) v) :=
    ((hW.continuous ω φ).comp continuous_real_toNNReal).inner (continuous_const (y := v))
  refine hc.continuousOn.congr fun s hs => ?_
  change inner ℝ (W ω s φ) v = inner ℝ (W ω (s.toNNReal : ℝ) φ) v
  rw [Real.coe_toNNReal _ (r.coe_nonneg.trans hs.1)]

private theorem continuousOn_pairKernel
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (r t : ℝ≥0) :
    ContinuousOn (fun s : ℝ => pairKernel (W ω s) K) (Icc (r : ℝ) (t : ℝ)) := by
  simp_rw [pairKernel_eq_sum_matrixTests _ _ hK]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (hW.continuousOn_inner_test ω (pairKernelMatrixTest K hK i j)
      (stdOrthonormalBasis ℝ Y i) r t).smul continuousOn_const

/-- Each output coordinate of the frozen separable-kernel integral is a sum
of scalar integrations by parts against fixed tested paths. -/
theorem IsCylindricalWiener.inner_noisePathIntegral_smul
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : Torus2 → Y →L[ℝ] Y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a)
    {r t : ℝ≥0} (hrt : r ≤ t) (j : Fin (Module.finrank ℝ Y)) :
    inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) (fun s y => a s • K y) r t) =
      ∑ i,
        let X s := inner ℝ (W ω s (pairKernelMatrixTest K hK i j)) (stdOrthonormalBasis ℝ Y i)
        a t * X t - a r * X r - ∫ s in (r : ℝ)..(t : ℝ), deriv a s * X s := by
  have hle : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hi : IntervalIntegrable (fun s => deriv a s • pairKernel (W ω s) K) volume r t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact ha.continuous_deriv_one.continuousOn.smul (continuousOn_pairKernel hW ω K hK r t)
  let L : Y →L[ℝ] ℝ := innerSL ℝ (stdOrthonormalBasis ℝ Y j)
  change L (noisePathIntegral (W ω) (fun s y => a s • K y) r t) = _
  rw [noisePathIntegral_smul_of_contDiff _ _ hK a ha, map_sub, map_sub, map_smul, map_smul,
    ← L.intervalIntegral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]
  change a t * inner ℝ _ (pairKernel (W ω t) K) -
    a r * inner ℝ _ (pairKernel (W ω r) K) -
      (∫ s in (r : ℝ)..(t : ℝ), deriv a s * inner ℝ _ (pairKernel (W ω s) K)) = _
  simp only [inner_pairKernel_eq_sum_matrixTests _ _ hK, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Finset.sum_sub_distrib]
  · intro i _
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact ha.continuous_deriv_one.continuousOn.mul
      (hW.continuousOn_inner_test ω (pairKernelMatrixTest K hK i j)
        (stdOrthonormalBasis ℝ Y i) r t)

end Wiener

section L2Comparison

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

private theorem ae_cylindricalIntegration_weightedGridStep
    (hW : IsCylindricalWiener 𝓕 P W) (r t : ℝ≥0)
    (a : ℝ → ℝ) (φ : testFunctions) (v : Y) (n : ℕ) :
    (hW.cylindricalIntegration (cylindricalIntervalStepsInclusion
      (weightedGridStep r t a φ v n)) : Ω → ℝ) =ᵐ[P] fun ω =>
      ∑ j ∈ Finset.range (n + 1), a (intervalGrid r t n j) *
        (inner ℝ (W ω (intervalGrid r t n (j + 1)) φ) v -
          inner ℝ (W ω (intervalGrid r t n j) φ) v) := by
  let s (j : Fin (n + 1)) := intervalGrid r t n j.val
  let u (j : Fin (n + 1)) := intervalGrid r t n (j.val + 1)
  let w (j : Fin (n + 1)) := a (s j) • v
  have hsu : ∀ j, s j ≤ u j := fun j => monotone_intervalGrid r t n (Nat.le_succ j.val)
  unfold weightedGridStep
  rw [hW.cylindricalIntegration_apply_intervals hsu (fun _ => φ) w]
  have hLp := (hW.memLp_two_integral_sq_cylindricalIntervalIntegral hsu (fun _ => φ) w).1
  refine hLp.coeFn_toLp.trans ?_
  filter_upwards with ω
  simp only [Function.comp_apply, cylindricalIntervalIntegral, testedWienerPath,
    w, real_inner_smul_right, ← mul_sub, s, u]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The (L^2) cylindrical integral of a fixed spatial test weighted by a
(C^1) time coefficient equals scalar pathwise integration by parts. -/
theorem IsCylindricalWiener.ae_weightedTest_integrationByParts
    (hW : IsCylindricalWiener 𝓕 P W) {r t : ℝ≥0} (hrt : r ≤ t)
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (φ : testFunctions) (v : Y) :
    (fun ω =>
      let X s := inner ℝ (W ω s φ) v
      a t * X t - a r * X r - ∫ s in (r : ℝ)..(t : ℝ), deriv a s * X s) =ᵐ[P]
      (hW.cylindricalIntegration (cylindricalWeightedTest r t a ha.continuous φ v) : Ω → ℝ) := by
  let f (n : ℕ) := hW.cylindricalIntegration
    (cylindricalIntervalStepsInclusion (weightedGridStep r t a φ v n))
  let I := hW.cylindricalIntegration (cylindricalWeightedTest r t a ha.continuous φ v)
  have ht : Tendsto f atTop (𝓝 I) :=
    (hW.cylindricalIntegration.continuous.tendsto _).comp
      (tendsto_weightedGridStep hrt a ha.continuous φ v)
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hsteps (n : ℕ) := ae_cylindricalIntegration_weightedGridStep hW r t a φ v n
  filter_upwards [hlim, ae_all_iff.2 hsteps] with ω hω hωsteps
  have hpath := (tendsto_weighted_grid_increment hrt
    (hW.continuousOn_inner_test ω φ v r t) ha).comp hk.tendsto_atTop
  refine tendsto_nhds_unique hpath (hω.congr fun n => ?_)
  exact hωsteps (k n)

/-- Each output coordinate of the frozen separable-kernel integral agrees
almost everywhere with the (L^2) cylindrical integral of the corresponding
matrix row of the deterministic time-space test. -/
theorem IsCylindricalWiener.ae_inner_noisePathIntegral_smul_eq_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) {r t : ℝ≥0} (hrt : r ≤ t)
    (K : Torus2 → Y →L[ℝ] Y) (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (j : Fin (Module.finrank ℝ Y)) :
    (fun ω => inner ℝ (stdOrthonormalBasis ℝ Y j)
      (noisePathIntegral (W ω) (fun s y => a s • K y) r t)) =ᵐ[P]
      (hW.cylindricalIntegration (∑ i, cylindricalWeightedTest r t a ha.continuous
        (pairKernelMatrixTest K hK i j) (stdOrthonormalBasis ℝ Y i)) : Ω → ℝ) := by
  let F (i : Fin (Module.finrank ℝ Y)) := cylindricalWeightedTest r t a ha.continuous
    (pairKernelMatrixTest K hK i j) (stdOrthonormalBasis ℝ Y i)
  change _ =ᵐ[P] (hW.cylindricalIntegration (∑ i, F i) : Ω → ℝ)
  rw [map_sum]
  have hrow (i : Fin (Module.finrank ℝ Y)) := hW.ae_weightedTest_integrationByParts hrt a ha
    (pairKernelMatrixTest K hK i j) (stdOrthonormalBasis ℝ Y i)
  filter_upwards [ae_all_iff.2 hrow,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => hW.cylindricalIntegration (F i))]
    with ω hω hsum
  rw [hW.inner_noisePathIntegral_smul ω K hK a ha hrt j, hsum]
  exact Finset.sum_congr rfl fun i _ => hω i

end L2Comparison

end YangMillsGlobal
