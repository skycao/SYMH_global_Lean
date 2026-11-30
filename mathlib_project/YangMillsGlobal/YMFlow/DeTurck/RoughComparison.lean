/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughEvolution
import YangMillsGlobal.YMFlow.DeTurck.Nonlinear
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference

/-! # Weighted comparison of rough DeTurck solutions -/

public section

namespace YangMillsGlobal.Proofs.RoughDeTurckResearch

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

variable {𝔤 V : Type*} {n : ℕ}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_deturckNonlinear_sub_le_separate
    (S : YMHSetting n 𝔤 V) {u v : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2)
    {A B D D' : ℝ} (hu₀ : ‖u x‖ ≤ A) (hv₀ : ‖v x‖ ≤ A)
    (hu₁ : ∀ j, ‖torusPartial j u x‖ ≤ B)
    (h₀ : ‖u x - v x‖ ≤ D)
    (h₁ : ∀ j, ‖torusPartial j (fun z => u z - v z) x‖ ≤ D') :
    ‖deturckNonlinear S u x - deturckNonlinear S v x‖ ≤
      12 * ‖S.bracket.toContinuousBilinearMap‖ * (D * B + A * D') +
        12 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * A ^ 2 * D := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have hA := (norm_nonneg (u x)).trans hu₀
  have hB := (norm_nonneg (torusPartial 0 u x)).trans (hu₁ 0)
  have hD := (norm_nonneg (u x - v x)).trans h₀
  have hD' := (norm_nonneg (torusPartial 0 (fun z => u z - v z) x)).trans (h₁ 0)
  have Bop {z z' : 𝔤} {a b : ℝ} (hz : ‖z‖ ≤ a) (hz' : ‖z'‖ ≤ b) :
      ‖S.bracket z z'‖ ≤ C * a * b :=
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ z z').trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hz hC) hz' (norm_nonneg _)
        (mul_nonneg hC ((norm_nonneg _).trans hz)))
  have Bdiff {z z' w w' : 𝔤} {a b d e : ℝ}
      (ha : ‖z'‖ ≤ a) (hb : ‖w‖ ≤ b) (hd : ‖z - z'‖ ≤ d) (he : ‖w - w'‖ ≤ e) :
      ‖S.bracket z w - S.bracket z' w'‖ ≤ C * (d * b + a * e) := by
    have heq : S.bracket z w - S.bracket z' w' =
        S.bracket (z - z') w + S.bracket z' (w - w') := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (Bop hd hb) (Bop ha he)).trans_eq (by ring))
  have hU (i : Fin 2) : ‖u x i‖ ≤ A := (PiLp.norm_apply_le (u x) i).trans hu₀
  have hV (i : Fin 2) : ‖v x i‖ ≤ A := (PiLp.norm_apply_le (v x) i).trans hv₀
  have hUV (i : Fin 2) : ‖u x i - v x i‖ ≤ D :=
    (PiLp.norm_apply_le (u x - v x) i).trans h₀
  have hUP (j i : Fin 2) : ‖torusPartial j (fun z => u z i) x‖ ≤ B := by
    rw [torusPartial_oneForm_component hu]
    exact (PiLp.norm_apply_le (torusPartial j u x) i).trans (hu₁ j)
  have hP (j i : Fin 2) :
      ‖torusPartial j (fun z => u z i) x - torusPartial j (fun z => v z i) x‖ ≤ D' := by
    rw [torusPartial_oneForm_component hu, torusPartial_oneForm_component hv,
      ← PiLp.sub_apply, ← partial_sub_on_torus hu hv]
    exact (PiLp.norm_apply_le (torusPartial j (fun z => u z - v z) x) i).trans (h₁ j)
  let Q := C * (D * B + A * D')
  let Z := 3 * C ^ 2 * A ^ 2 * D
  let L := 3 * Q + Z
  have hL : 0 ≤ L := by dsimp only [L, Q, Z]; positivity
  have hCub (i j : Fin 2) :
      ‖S.bracket (u x j) (S.bracket (u x j) (u x i)) -
          S.bracket (v x j) (S.bracket (v x j) (v x i))‖ ≤ Z := by
    refine (Bdiff (hV j) (Bop (hU j) (hU i)) (hUV j)
      (Bdiff (hV j) (hU i) (hUV j) (hUV i))).trans_eq ?_
    dsimp only [Z]
    ring
  have hComp (i : Fin 2) :
      ‖(deturckNonlinear S u x - deturckNonlinear S v x) i‖ ≤ 2 * L := by
    let eu (j k : Fin 2) := S.bracket (u x j) (torusPartial j (fun z => u z k) x)
    let ev (j k : Fin 2) := S.bracket (v x j) (torusPartial j (fun z => v z k) x)
    let du (j k : Fin 2) := S.bracket (u x j) (torusPartial k (fun z => u z j) x)
    let dv (j k : Fin 2) := S.bracket (v x j) (torusPartial k (fun z => v z j) x)
    let gu (j k : Fin 2) := S.bracket (u x j) (S.bracket (u x j) (u x k))
    let gv (j k : Fin 2) := S.bracket (v x j) (S.bracket (v x j) (v x k))
    let R (j : Fin 2) :=
      ((2 : ℝ) • eu j i - du j i + gu j i) - ((2 : ℝ) • ev j i - dv j i + gv j i)
    change ‖(∑ j : Fin 2, ((2 : ℝ) • eu j i - du j i + gu j i)) -
      (∑ j : Fin 2, ((2 : ℝ) • ev j i - dv j i + gv j i))‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    change ‖∑ j : Fin 2, R j‖ ≤ _
    calc
      _ ≤ ∑ j : Fin 2, ‖R j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, L := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hEq : R j = (2 : ℝ) • (eu j i - ev j i) -
            (du j i - dv j i) + (gu j i - gv j i) := by
          dsimp only [R]
          rw [smul_sub]
          abel
        have he : ‖eu j i - ev j i‖ ≤ Q := Bdiff (hV j) (hUP j i) (hUV j) (hP j i)
        have hd : ‖du j i - dv j i‖ ≤ Q := Bdiff (hV j) (hUP i j) (hUV j) (hP i j)
        rw [hEq]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hd) (hCub i j))
          |>.trans_eq (by dsimp only [L]; ring)
      _ = 2 * L := by simp [two_mul]
  calc
    _ ≤ 4 * L := by
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)).mp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hs (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (hComp i) 2
      nlinarith only [hs 0, hs 1, sq_nonneg L]
    _ = _ := by dsimp only [L, Q, Z, C]; ring

private theorem norm_flatHeatEvolutionPartial_uniform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (d : ℝ), 0 < d →
      ‖flatHeatEvolutionPartial (E := E) j d‖ ≤ C * d ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, h₀, hK₀⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) 0
  obtain ⟨C₁, h₁, hK₁⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) 1
  refine ⟨max C₀ C₁, h₀.trans (le_max_left _ _), fun j d hd => ?_⟩
  fin_cases j
  · exact (hK₀ d hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd.le _))
  · exact (hK₁ d hd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd.le _))

private theorem intervalIntegral_two_endpoint_rescale {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    (∫ s in 0..t, (t - s) ^ (-a) * s ^ (-b)) =
      t ^ (1 - a - b) * roughVolterraConstant a b := by
  let g (r : ℝ) := (t - r) ^ (-a) * r ^ (-b)
  let L (r : ℝ) := (1 - r) ^ (-a) * r ^ (-b)
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  change (∫ s in 0..t, g s) = _
  rw [← h]
  have hL : (∫ s in (0 : ℝ)..1, g (t * s)) =
      ∫ s in (0 : ℝ)..1, (t ^ (-a) * t ^ (-b)) * L s := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro s hs
    dsimp only [g, L]
    rw [show t - t * s = t * (1 - s) by ring,
      Real.mul_rpow ht.le (sub_nonneg.mpr hs.2.le), Real.mul_rpow ht.le hs.1.le]
    ring
  have hPower : t * (t ^ (-a) * t ^ (-b)) = t ^ (1 - a - b) := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  rw [hL, intervalIntegral.integral_const_mul, ← mul_assoc, hPower,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

private theorem norm_heatVolterra_two_powers
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (K : ℝ → X →L[ℝ] X) (F : ℝ → X) {t a b c L M N : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 0 ≤ b) (hb₁ : b < 1) (hc : 0 ≤ c) (hc₁ : c < 1)
    (hL : 0 ≤ L)
    (hK : ∀ r, 0 < r → ‖K r‖ ≤ L * r ^ (-a))
    (hF : ∀ r ∈ Ioo 0 t, ‖F r‖ ≤ M * r ^ (-b) + N * r ^ (-c)) :
    ‖∫ r in 0..t, K (t - r) (F r)‖ ≤
      L * M * t ^ (1 - a - b) * roughVolterraConstant a b +
      L * N * t ^ (1 - a - c) * roughVolterraConstant a c := by
  let g (r : ℝ) := (L * M) * ((t - r) ^ (-a) * r ^ (-b))
  let f (r : ℝ) := (L * N) * ((t - r) ^ (-a) * r ^ (-c))
  have hg : IntervalIntegrable g volume 0 t := (intervalIntegrable_two_endpoint_powers
    ht (by linarith only [ha₁]) (by linarith only [hb₁]) (neg_nonpos.mpr ha)
    (neg_nonpos.mpr hb)).const_mul (L * M)
  have hf : IntervalIntegrable f volume 0 t := (intervalIntegrable_two_endpoint_powers
    ht (by linarith only [ha₁]) (by linarith only [hc₁]) (neg_nonpos.mpr ha)
    (neg_nonpos.mpr hc)).const_mul (L * N)
  have hG := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hg.add hf)
  have hmajor : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo 0 t),
      ‖K (t - r) (F r)‖ ≤ g r + f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hd := sub_pos.mpr hr.2
    calc
      _ ≤ ‖K (t - r)‖ * ‖F r‖ := (K (t - r)).le_opNorm (F r)
      _ ≤ (L * (t - r) ^ (-a)) * (M * r ^ (-b) + N * r ^ (-c)) :=
        mul_le_mul (hK _ hd) (hF r hr) (norm_nonneg _)
          (mul_nonneg hL (Real.rpow_nonneg hd.le _))
      _ = _ := by dsimp only [g, f]; ring
  calc
    _ = ‖∫ r in Ioo (0 : ℝ) t, K (t - r) (F r)‖ := by
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ r in Ioo (0 : ℝ) t, g r + f r := norm_integral_le_of_norm_le hG hmajor
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_add hg hf]
      dsimp only [g, f]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_two_endpoint_rescale ht, intervalIntegral_two_endpoint_rescale ht]
      ring

private theorem exists_short_two_power_rate {T γ δ L M : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ τ ∈ Ioc 0 T, L * τ ^ γ + M * τ ^ δ ≤ 1 / 2 := by
  let N (r : ℝ) := L * r ^ γ + M * r ^ δ
  have hN : Continuous N :=
    (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hγ.le)).add
      (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hδ.le))
  have h₀ : N 0 = 0 := by simp [N, Real.zero_rpow hγ.ne', Real.zero_rpow hδ.ne']
  have hs : N ⁻¹' Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := by
    apply hN.continuousAt
    rw [h₀]
    exact Iio_mem_nhds (by norm_num)
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hs
  let τ := min (ε / 2) T
  have hτ : 0 < τ := lt_min (half_pos he) hT
  have ht : τ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]
    exact (min_le_left _ _).trans_lt (half_lt_self he)
  exact ⟨τ, ⟨hτ, min_le_right _ _⟩, (show N τ < 1 / 2 from hε ht).le⟩

private noncomputable def deturckGapValues (κ τ : ℝ)
    (U V : ℝ → Torus2 → OneFormVal 𝔤) : Set ℝ :=
  {m | (∃ s ∈ Ioc 0 τ, ∃ x, m = s ^ (κ / 2) * ‖U s x - V s x‖) ∨
    ∃ s ∈ Ioc 0 τ, ∃ x j,
      m = s ^ ((1 + κ) / 2) * ‖torusPartial j (fun z => U s z - V s z) x‖}

private theorem deturckGapValues_bddAbove
    (S : YMHSetting n 𝔤 V) {κ T τ M₀ M₁ M₀' M₁' : ℝ} (hτ : τ ≤ T)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀')
    (h₁' : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U' s) x‖ ≤ M₁') :
    BddAbove (deturckGapValues κ τ U U') := by
  refine ⟨max (M₀ + M₀') (M₁ + M₁'), fun m hm => ?_⟩
  rcases hm with ⟨s, hs, x, rfl⟩ | ⟨s, hs, x, j, rfl⟩
  · have hs' := Ioc_subset_Ioc_right hτ hs
    calc
      _ ≤ s ^ (κ / 2) * (‖U s x‖ + ‖U' s x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hs.1.le _)
      _ ≤ M₀ + M₀' := by rw [mul_add]; exact add_le_add (h₀ s hs' x) (h₀' s hs' x)
      _ ≤ _ := le_max_left _ _
  · have hs' := Ioc_subset_Ioc_right hτ hs
    have hu := (contDiff_torusLift_slice (f := U) hU.1 hs').of_le
      (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have hv := (contDiff_torusLift_slice (f := U') hU'.1 hs').of_le
      (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    rw [partial_sub_on_torus hu hv]
    calc
      _ ≤ s ^ ((1 + κ) / 2) * (‖torusPartial j (U s) x‖ + ‖torusPartial j (U' s) x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hs.1.le _)
      _ ≤ M₁ + M₁' := by rw [mul_add]; exact add_le_add (h₁ s hs' x j) (h₁' s hs' x j)
      _ ≤ _ := le_max_right _ _

private theorem deturck_forcing_Lipschitz_at_weighted_time
    (S : YMHSetting n 𝔤 V) {κ T s R D : ℝ} (hs : s ∈ Ioc 0 T) (hR : 0 ≤ R) (hD : 0 ≤ D)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    (hu₀ : ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ R)
    (hv₀ : ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ R)
    (hu₁ : ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ R)
    (hd₀ : ∀ x, s ^ (κ / 2) * ‖U s x - U' s x‖ ≤ D)
    (hd₁ : ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (fun z => U s z - U' s z) x‖ ≤ D) :
    let β := ‖S.bracket.toContinuousBilinearMap‖
    let F := roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s -
      roughDeTurckPathSlice (fun r => deturckNonlinear S (U' r)) s
    ‖F‖ ≤ (24 * β * R * D) * s ^ (-((1 + 2 * κ) / 2)) +
      (12 * β ^ 2 * R ^ 2 * D) * s ^ (-(3 * κ / 2)) := by
  intro β F
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hA : 0 ≤ 24 * β * R * D := by positivity
  have hB : 0 ≤ 12 * β ^ 2 * R ^ 2 * D := by positivity
  apply (ContinuousMap.norm_le F (add_nonneg
    (mul_nonneg hA (Real.rpow_nonneg hs.1.le _))
    (mul_nonneg hB (Real.rpow_nonneg hs.1.le _)))).mpr
  intro x
  simp only [F, ContinuousMap.sub_apply]
  rw [roughDeTurckPathSlice_apply (E := OneFormVal 𝔤)
      (f := fun r => deturckNonlinear S (U r)) (s := s)
      (isDeTurckOn_nonlinear_slice_continuous S hU hs),
    roughDeTurckPathSlice_apply (E := OneFormVal 𝔤)
      (f := fun r => deturckNonlinear S (U' r)) (s := s)
      (isDeTurckOn_nonlinear_slice_continuous S hU' hs)]
  let a := s ^ (-(κ / 2))
  let b := s ^ (-((1 + κ) / 2))
  have hPow : a * b = s ^ (-((1 + 2 * κ) / 2)) := by
    dsimp only [a, b]
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hCub : a ^ 3 = s ^ (-(3 * κ / 2)) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
    congr 1
    norm_num
    ring
  calc
    _ ≤ 12 * β * ((D * a) * (R * b) + (R * a) * (D * b)) +
        12 * β ^ 2 * (R * a) ^ 2 * (D * a) :=
      norm_deturckNonlinear_sub_le_separate S
        ((contDiff_torusLift_slice (f := U) hU.1 hs).of_le (by simp))
        ((contDiff_torusLift_slice (f := U') hU'.1 hs).of_le (by simp)) x
        (unweight_rpow hs.1 (hu₀ x)) (unweight_rpow hs.1 (hv₀ x))
        (fun j => unweight_rpow hs.1 (hu₁ x j))
        (unweight_rpow hs.1 (hd₀ x)) (fun j => unweight_rpow hs.1 (hd₁ x j))
    _ = (24 * β * R * D) * (a * b) + (12 * β ^ 2 * R ^ 2 * D) * a ^ 3 := by ring
    _ = _ := by rw [hPow, hCub]

private theorem weighted_norm_heatVolterra_two_powers
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (K : ℝ → X →L[ℝ] X) (F : ℝ → X) {t a b c L P Q D w γ δ : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 0 ≤ b) (hb₁ : b < 1) (hc : 0 ≤ c) (hc₁ : c < 1)
    (hL : 0 ≤ L) (hγ : w + (1 - a - b) = γ) (hδ : w + (1 - a - c) = δ)
    (hK : ∀ r, 0 < r → ‖K r‖ ≤ L * r ^ (-a))
    (hF : ∀ r ∈ Ioo 0 t, ‖F r‖ ≤ (P * D) * r ^ (-b) + (Q * D) * r ^ (-c)) :
    t ^ w * ‖∫ r in 0..t, K (t - r) (F r)‖ ≤
      ((L * P * roughVolterraConstant a b) * t ^ γ +
        (L * Q * roughVolterraConstant a c) * t ^ δ) * D := by
  have h := norm_heatVolterra_two_powers K F ht ha ha₁ hb hb₁ hc hc₁ hL hK hF
  calc
    _ ≤ t ^ w * (L * (P * D) * t ^ (1 - a - b) * roughVolterraConstant a b +
      L * (Q * D) * t ^ (1 - a - c) * roughVolterraConstant a c) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le _)
    _ = ((L * P * roughVolterraConstant a b) * (t ^ w * t ^ (1 - a - b)) +
        (L * Q * roughVolterraConstant a c) * (t ^ w * t ^ (1 - a - c))) * D := by ring
    _ = _ := by rw [← Real.rpow_add ht, ← Real.rpow_add ht, hγ, hδ]

/-- The actual rough DeTurck fields with equal represented trace agree on
some positive common interval. Both weighted jet components enter the
contraction, with the quadratic and cubic time powers kept separately. -/
theorem exists_short_isDeTurckOn_eq_of_common_trace
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (U s))
    (hRep' : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W' s) (U' s))
    {M₀ M₁ M₀' M₁' : ℝ}
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀')
    (h₁' : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U' s) x‖ ≤ M₁') :
    ∃ τ ∈ Ioc 0 T, EqOn U U' (Ioc 0 τ) := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let R := max 0 (max (max M₀ M₀') (max M₁ M₁'))
  let P := 24 * β * R
  let Q := 12 * β ^ 2 * R ^ 2
  let b := (1 + 2 * κ) / 2
  let c := 3 * κ / 2
  let γ := (1 - κ) / 2
  let δ := 1 - κ
  have hR : 0 ≤ R := le_max_left _ _
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hb₁ : b < 1 := by dsimp only [b]; linarith
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hc₁ : c < 1 := by dsimp only [c]; linarith
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C, hC, hK⟩ := norm_flatHeatEvolutionPartial_uniform (E := OneFormVal 𝔤)
  let P₀ := P * roughVolterraConstant 0 b
  let Q₀ := Q * roughVolterraConstant 0 c
  let P₁ := C * P * roughVolterraConstant (1 / 2) b
  let Q₁ := C * Q * roughVolterraConstant (1 / 2) c
  have hP₀ : 0 ≤ P₀ := mul_nonneg hP (roughVolterraConstant_nonneg _ _)
  have hQ₀ : 0 ≤ Q₀ := mul_nonneg hQ (roughVolterraConstant_nonneg _ _)
  have hP₁ : 0 ≤ P₁ := mul_nonneg (mul_nonneg hC hP) (roughVolterraConstant_nonneg _ _)
  have hQ₁ : 0 ≤ Q₁ := mul_nonneg (mul_nonneg hC hQ) (roughVolterraConstant_nonneg _ _)
  obtain ⟨τ, hτ, hSmall⟩ :=
    exists_short_two_power_rate (L := P₀ + P₁) (M := Q₀ + Q₁) hT hγ hδ
  let H := deturckGapValues κ τ U U'
  let D := sSup H
  have hH : BddAbove H := deturckGapValues_bddAbove S hτ.2 hU hU' h₀ h₁ h₀' h₁'
  have hMem₀ (s : ℝ) (hs : s ∈ Ioc 0 τ) (x : Torus2) :
      s ^ (κ / 2) * ‖U s x - U' s x‖ ∈ H := Or.inl ⟨s, hs, x, rfl⟩
  have hMem₁ (s : ℝ) (hs : s ∈ Ioc 0 τ) (x : Torus2) (j : Fin 2) :
      s ^ ((1 + κ) / 2) * ‖torusPartial j (fun z => U s z - U' s z) x‖ ∈ H :=
    Or.inr ⟨s, hs, x, j, rfl⟩
  have hD : 0 ≤ D := (mul_nonneg (Real.rpow_nonneg hτ.1.le (κ / 2))
    (norm_nonneg (U τ 0 - U' τ 0))).trans
    (le_csSup hH (hMem₀ τ ⟨hτ.1, le_rfl⟩ 0))
  let F (s : ℝ) := roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s -
    roughDeTurckPathSlice (fun r => deturckNonlinear S (U' r)) s
  have hF (s : ℝ) (hs : s ∈ Ioc 0 τ) :
      ‖F s‖ ≤ (P * D) * s ^ (-b) + (Q * D) * s ^ (-c) := by
    have hs' := Ioc_subset_Ioc_right hτ.2 hs
    apply deturck_forcing_Lipschitz_at_weighted_time S hs' hR hD hU hU'
    · exact fun x => ((h₀ s hs' x).trans (le_max_left M₀ M₀')).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact fun x => ((h₀' s hs' x).trans (le_max_right M₀ M₀')).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact fun x j => ((h₁ s hs' x j).trans (le_max_left M₁ M₁')).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact fun x => le_csSup hH (hMem₀ s hs x)
    · exact fun x j => le_csSup hH (hMem₁ s hs x j)
  have hRate (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      (P₀ + P₁) * t ^ γ + (Q₀ + Q₁) * t ^ δ ≤ 1 / 2 :=
    (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hγ.le) (add_nonneg hP₀ hP₁))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hδ.le) (add_nonneg hQ₀ hQ₁))).trans
      hSmall
  have hRate₀ (t : ℝ) (ht : t ∈ Ioc 0 τ) : P₀ * t ^ γ + Q₀ * t ^ δ ≤ 1 / 2 :=
    (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP₁) (Real.rpow_nonneg ht.1.le _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ₁) (Real.rpow_nonneg ht.1.le _))).trans
      (hRate t ht)
  have hRate₁ (t : ℝ) (ht : t ∈ Ioc 0 τ) : P₁ * t ^ γ + Q₁ * t ^ δ ≤ 1 / 2 :=
    (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP₀) (Real.rpow_nonneg ht.1.le _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ₀) (Real.rpow_nonneg ht.1.le _))).trans
      (hRate t ht)
  have hVal (t : ℝ) (ht : t ∈ Ioc 0 τ) (x : Torus2) :
      t ^ (κ / 2) * ‖U t x - U' t x‖ ≤ (1 / 2) * D := by
    have htT := Ioc_subset_Ioc_right hτ.2 ht
    let u := roughDeTurckPathSlice U t - roughDeTurckPathSlice U' t
    have hEq₀ : u x = U t x - U' t x := by
      simp only [u, ContinuousMap.sub_apply, roughDeTurckPathSlice_apply
        (continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (f := U) hU.1 htT).continuous),
        roughDeTurckPathSlice_apply
        (continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (f := U') hU'.1 htT).continuous)]
    have hv := (isDeTurckOn_difference_duhamel_from_zero S hκ hκ₁ hT hT₁ hU hU'
      hW hW' hEq hRep hRep' h₀ h₁ h₀' h₁' htT).2
    have hv' : u = ∫ s in 0..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s) := hv
    let K (r : ℝ) := flatHeatEvolution (E := OneFormVal 𝔤) (Real.toNNReal r)
    have hk (r : ℝ) (_ : 0 < r) : ‖K r‖ ≤ 1 * r ^ (-(0 : ℝ)) := by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using
        norm_flatHeatEvolution_le_one (E := OneFormVal 𝔤) (Real.toNNReal r)
    have h := weighted_norm_heatVolterra_two_powers K F (w := κ / 2) (L := 1)
      (γ := γ) (δ := δ) (P := P) (Q := Q) (D := D) ht.1
      le_rfl (by norm_num) hb hb₁ hc hc₁ zero_le_one
      (by dsimp only [b, γ]; ring) (by dsimp only [c, δ]; ring) hk
      (fun r hr => hF r ⟨hr.1, hr.2.le.trans ht.2⟩)
    calc
      _ ≤ t ^ (κ / 2) * ‖u‖ := by
        rw [← hEq₀]
        exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (Real.rpow_nonneg ht.1.le _)
      _ ≤ (P₀ * t ^ γ + Q₀ * t ^ δ) * D := by
        rw [hv']
        simpa only [one_mul, P₀, Q₀, K] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRate₀ t ht) hD
  have hGrad (t : ℝ) (ht : t ∈ Ioc 0 τ) (x : Torus2) (j : Fin 2) :
      t ^ ((1 + κ) / 2) * ‖torusPartial j (fun z => U t z - U' t z) x‖ ≤ (1 / 2) * D := by
    have htT := Ioc_subset_Ioc_right hτ.2 ht
    have hd := (isDeTurckOn_difference_gradient_duhamel_from_zero S hκ hκ₁ hT hT₁ hU hU'
      hW hW' hEq hRep hRep' h₀ h₁ h₀' h₁' htT j).2 x
    let K := flatHeatEvolutionPartial (E := OneFormVal 𝔤) j
    have h := weighted_norm_heatVolterra_two_powers K F (w := (1 + κ) / 2)
      (a := 1 / 2) (γ := γ) (δ := δ) (P := P) (Q := Q) (D := D) ht.1
      (by norm_num) (by norm_num) hb hb₁ hc hc₁ hC
      (by dsimp only [b, γ]; ring) (by dsimp only [c, δ]; ring) (hK j)
      (fun r hr => hF r ⟨hr.1, hr.2.le.trans ht.2⟩)
    calc
      _ ≤ t ^ ((1 + κ) / 2) * ‖∫ s in 0..t, K (t - s) (F s)‖ := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left ((∫ s in 0..t, K (t - s) (F s)).norm_coe_le_norm x)
          (Real.rpow_nonneg ht.1.le _)
      _ ≤ (P₁ * t ^ γ + Q₁ * t ^ δ) * D := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRate₁ t ht) hD
  have hDsmall : D ≤ (1 / 2) * D := by
    apply csSup_le ⟨_, hMem₀ τ ⟨hτ.1, le_rfl⟩ 0⟩
    intro m hm
    rcases hm with ⟨t, ht, x, rfl⟩ | ⟨t, ht, x, j, rfl⟩
    · exact hVal t ht x
    · exact hGrad t ht x j
  have hDzero : D = 0 := by linarith only [hD, hDsmall]
  refine ⟨τ, hτ, fun t ht => ?_⟩
  funext x
  have hv := hVal t ht x
  rw [hDzero, mul_zero] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hv (Real.rpow_pos_of_pos ht.1 _)) (norm_nonneg _)))

private noncomputable def shiftedGradientValues (U : ℝ → Torus2 → OneFormVal 𝔤) (a t : ℝ) :
    Set ℝ := {v | ∃ r ∈ Ioc a t, ∃ x : Torus2, ∃ j : Fin 2,
      v = (r - a) ^ (1 / 2 : ℝ) * ‖torusPartial j (U r) x‖}

private theorem shiftedGradientValues_bddAbove
    (S : YMHSetting n 𝔤 V) {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U) :
    BddAbove (shiftedGradientValues U a t) := by
  have hSlab : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => U q.1 (torusProj q.2))
      (Icc a t ×ˢ univ) :=
    hU.1.mono (fun _ h => ⟨⟨ha.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hC (j : Fin 2) : Continuous (fun q : Icc a t × Torus2 => torusPartial j (U q.1) q.2) := by
    have h := contDiffOn_torusPartial_lift (f := U) hat (m := 0) (hSlab.of_le (by simp)) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (U r)) h.continuousOn
  let D (j : Fin 2) : C(Icc a t × Torus2, OneFormVal 𝔤) := ⟨_, hC j⟩
  let B := max ‖D 0‖ ‖D 1‖
  refine ⟨(t - a) ^ (1 / 2 : ℝ) * B, ?_⟩
  rintro v ⟨r, hr, x, j, rfl⟩
  have hB : ‖D j‖ ≤ B := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact mul_le_mul
    (Real.rpow_le_rpow (sub_nonneg.mpr hr.1.le) (sub_le_sub_right hr.2 a) (by norm_num))
    ((D j).norm_coe_le_norm (⟨r, ⟨hr.1.le, hr.2⟩⟩, x) |>.trans hB) (norm_nonneg _)
    (Real.rpow_nonneg (sub_nonneg.mpr hat.le) _)

private theorem deturck_forcing_norm_shiftedWindow
    (S : YMHSetting n 𝔤 V) {a r T A Y : ℝ} (ha : 0 < a) (hr : a < r) (hT : r ≤ T)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hVal : ∀ x, ‖U r x‖ ≤ A)
    (hJet : ∀ x j, (r - a) ^ (1 / 2 : ℝ) * ‖torusPartial j (U r) x‖ ≤ Y) :
    ‖roughDeTurckPathSlice (fun s => deturckNonlinear S (U s)) r‖ ≤
      (12 * ‖S.bracket.toContinuousBilinearMap‖ * A * Y) * (r - a) ^ (-(1 / 2 : ℝ)) +
        4 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * A ^ 3 := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hd := sub_pos.mpr hr
  have hPos : 0 ≤ (12 * β * A * Y) * (r - a) ^ (-(1 / 2 : ℝ)) + 4 * β ^ 2 * A ^ 3 := by
    have := Real.rpow_nonneg hd.le (-(1 / 2 : ℝ))
    positivity
  apply (ContinuousMap.norm_le _ hPos).mpr
  intro x
  rw [roughDeTurckPathSlice_apply (E := OneFormVal 𝔤)
    (f := fun s => deturckNonlinear S (U s)) (s := r)
    (isDeTurckOn_nonlinear_slice_continuous S hU ⟨ha.trans hr, hT⟩)]
  calc
    _ ≤ 12 * β * A * (Y * (r - a) ^ (-(1 / 2 : ℝ))) + 4 * β ^ 2 * A ^ 3 :=
      norm_deturckNonlinear_le_value_gradient S
        ((contDiff_torusLift_slice (f := U) hU.1 ⟨ha.trans hr, hT⟩).of_le (by simp)) x
        (hVal x) (fun j => unweight_rpow hd (hJet x j))
    _ = _ := by ring

private theorem shiftedGradientSup_le_of_value_bound
    (S : YMHSetting n 𝔤 V) {a t T A C : ℝ}
    (ha : 0 < a) (hat : a < t) (ht : t ≤ T) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (hVal : ∀ r ∈ Icc a t, ∀ x, ‖U r x‖ ≤ A)
    (hK : ∀ (j : Fin 2) (d : ℝ), 0 < d →
      ‖flatHeatEvolutionPartial (E := OneFormVal 𝔤) j d‖ ≤ C * d ^ (-(1 / 2 : ℝ))) :
    let Y := sSup (shiftedGradientValues U a t)
    let β := ‖S.bracket.toContinuousBilinearMap‖
    let P := C * (12 * β) * roughVolterraConstant (1 / 2) (1 / 2)
    let Q := C * (4 * β ^ 2) * roughVolterraConstant (1 / 2) 0
    Y ≤ C * A + P * A * (t - a) ^ (1 / 2 : ℝ) * Y + Q * A ^ 3 * (t - a) := by
  intro Y β P Q
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hB := shiftedGradientValues_bddAbove S ha hat ht hU
  have hMem (r : ℝ) (hr : r ∈ Ioc a t) (x : Torus2) (j : Fin 2) :
      (r - a) ^ (1 / 2 : ℝ) * ‖torusPartial j (U r) x‖ ∈ shiftedGradientValues U a t :=
    ⟨r, hr, x, j, rfl⟩
  have hY : 0 ≤ Y := (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hat.le) (1 / 2 : ℝ))
    (norm_nonneg (torusPartial 0 (U t) 0))).trans (le_csSup hB (hMem t ⟨hat, le_rfl⟩ 0 0))
  have hP : 0 ≤ P := by
    have := roughVolterraConstant_nonneg (1 / 2) (1 / 2)
    dsimp only [P]
    positivity
  have hQ : 0 ≤ Q := by
    have := roughVolterraConstant_nonneg (1 / 2) 0
    dsimp only [Q]
    positivity
  let u := roughDeTurckPathSlice U
  let F := roughDeTurckPathSlice (fun s => deturckNonlinear S (U s))
  have hUa : ‖u a‖ ≤ A := by
    apply (ContinuousMap.norm_le (u a) hA).mpr
    intro x
    have hUs := contDiff_torusLift_slice (f := U) hU.1 ⟨ha, hat.le.trans ht⟩
    rw [roughDeTurckPathSlice_apply (E := OneFormVal 𝔤) (f := U) (s := a)
      (continuous_of_continuous_comp_torusProj hUs.continuous)]
    exact hVal a ⟨le_rfl, hat.le⟩ x
  apply csSup_le ⟨_, hMem t ⟨hat, le_rfl⟩ 0 0⟩
  rintro v ⟨r, hr, x, j, rfl⟩
  let d := r - a
  let K := flatHeatEvolutionPartial (E := OneFormVal 𝔤) j
  have hd : 0 < d := sub_pos.mpr hr.1
  have hda : a + d = r := by dsimp [d]; ring
  have hInit : d ^ (1 / 2 : ℝ) * ‖K d (u a)‖ ≤ C * A := by
    have h := ((K d).le_opNorm (u a)).trans
      (mul_le_mul (hK j d hd) hUa (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hd.le _)))
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hd.le _)).trans_eq ?_
    rw [show d ^ (1 / 2 : ℝ) * (C * d ^ (-(1 / 2 : ℝ)) * A) =
      C * A * (d ^ (1 / 2 : ℝ) * d ^ (-(1 / 2 : ℝ))) by ring,
      ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, mul_one]
  have hForcing (s : ℝ) (hs : s ∈ Ioo 0 d) :
      ‖F (a + s)‖ ≤ (12 * β * A * Y) * s ^ (-(1 / 2 : ℝ)) +
        (4 * β ^ 2 * A ^ 3) * s ^ (-(0 : ℝ)) := by
    have hs' : a + s ∈ Ioc a t := ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩
    have h := deturck_forcing_norm_shiftedWindow S ha hs'.1 (hs'.2.trans ht) hU hA hY
      (hVal (a + s) ⟨hs'.1.le, hs'.2⟩) (fun x j => le_csSup hB (hMem (a + s) hs' x j))
    simpa only [F, β, add_sub_cancel_left, neg_zero, Real.rpow_zero, mul_one] using h
  have hInt := norm_heatVolterra_two_powers K (fun s => F (a + s)) hd
    (a := 1 / 2) (b := 1 / 2) (c := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) hC (hK j) hForcing
  have hIntEq : (∫ s in a..r, K (r - s) (F s)) =
      ∫ s in 0..d, K (d - s) (F (a + s)) := by
    let G (s : ℝ) := K (r - s) (F s)
    have h (s : ℝ) : K (d - s) (F (a + s)) = G (a + s) := by
      dsimp only [G, d]
      rw [show r - a - s = r - (a + s) by ring]
    simp only [h, intervalIntegral.integral_comp_add_left, add_zero, hda]
    rfl
  have hConv : d ^ (1 / 2 : ℝ) * ‖∫ s in a..r, K (r - s) (F s)‖ ≤
      P * A * d ^ (1 / 2 : ℝ) * Y + Q * A ^ 3 * d := by
    rw [hIntEq]
    refine (mul_le_mul_of_nonneg_left hInt (Real.rpow_nonneg hd.le _)).trans_eq ?_
    rw [show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num,
      show (1 : ℝ) - 1 / 2 - 0 = 1 / 2 by norm_num, Real.rpow_zero, mul_one]
    have hd₁ : d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) = d := by
      rw [← Real.rpow_add hd, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    dsimp only [P, Q]
    calc
      _ = C * (12 * β * A * Y) * roughVolterraConstant (1 / 2) (1 / 2) * d ^ (1 / 2 : ℝ) +
          C * (4 * β ^ 2 * A ^ 3) * roughVolterraConstant (1 / 2) 0 *
          (d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hd₁]; ring
  have hObs := (isDeTurckOn_gradient_duhamel_on_positive_window S ha hr.1
    (hr.2.trans ht) hU j).2 x
  calc
    _ = d ^ (1 / 2 : ℝ) * ‖K d (u a) x + (∫ s in a..r, K (r - s) (F s)) x‖ := by rw [hObs]
    _ ≤ d ^ (1 / 2 : ℝ) * ‖K d (u a)‖ +
        d ^ (1 / 2 : ℝ) * ‖∫ s in a..r, K (r - s) (F s)‖ := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd.le _)
      exact (norm_add_le _ _).trans (add_le_add ((K d (u a)).norm_coe_le_norm x)
        ((∫ s in a..r, K (r - s) (F s)).norm_coe_le_norm x))
    _ ≤ C * A + (P * A * d ^ (1 / 2 : ℝ) * Y + Q * A ^ 3 * d) := add_le_add hInit hConv
    _ ≤ _ := by
      rw [← add_assoc]
      have hd' : d ≤ t - a := sub_le_sub_right hr.2 a
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hd' (by norm_num))
            (mul_nonneg hP hA)) hY))
        (mul_le_mul_of_nonneg_left hd' (mul_nonneg hQ (pow_nonneg hA _)))

/-- A pointwise weighted value bound for an actual positive-time DeTurck
solution controls its weighted first spatial derivatives near time zero.
The constants come from restarting the equation halfway to the observation
time and absorbing the quadratic Duhamel term on that window. -/
theorem exists_short_isDeTurckOn_weighted_gradient_bound_of_value_bound
    (S : YMHSetting n 𝔤 V) {κ T M : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (h₀ : ∀ r ∈ Ioc 0 T, ∀ x, r ^ (κ / 2) * ‖U r x‖ ≤ M) :
    ∃ τ ∈ Ioc 0 T, ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ r ∈ Ioc 0 τ, ∀ x j,
      r ^ ((1 + κ) / 2) * ‖torusPartial j (U r) x‖ ≤ M₁ := by
  obtain ⟨C, hC, hK⟩ := norm_flatHeatEvolutionPartial_uniform (E := OneFormVal 𝔤)
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let P := C * (12 * β) * roughVolterraConstant (1 / 2) (1 / 2)
  let Q := C * (4 * β ^ 2) * roughVolterraConstant (1 / 2) 0
  let γ := (1 - κ) / 2
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hT.le (κ / 2))
    (norm_nonneg (U T 0))).trans (h₀ T ⟨hT, le_rfl⟩ 0)
  have hP : 0 ≤ P := by
    have := roughVolterraConstant_nonneg (1 / 2) (1 / 2)
    dsimp only [P]
    positivity
  have hQ : 0 ≤ Q := by
    have := roughVolterraConstant_nonneg (1 / 2) 0
    dsimp only [Q]
    positivity
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  obtain ⟨τ, hτ, hRate⟩ := exists_short_two_power_rate (L := P * M) (M := 0) (δ := 1)
    hT hγ (by norm_num)
  simp only [zero_mul, add_zero] at hRate
  let N := 2 * (C * M + Q * M ^ 3)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨τ, hτ, 2 ^ ((1 + κ) / 2) * N,
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hN, fun t ht x j => ?_⟩
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have htT : t ≤ T := ht.2.trans hτ.2
  have ha₁ : a ≤ 1 := hat.le.trans (htT.trans hT₁)
  have hDa : t - a = a := by dsimp [a]; ring
  have hTwo : t = 2 * a := by dsimp [a]; ring
  let A := M * a ^ (-(κ / 2))
  have hA : 0 ≤ A := mul_nonneg hM (Real.rpow_nonneg ha.le _)
  have hVal (r : ℝ) (hr : r ∈ Icc a t) (x : Torus2) : ‖U r x‖ ≤ A :=
    (unweight_rpow (ha.trans_le hr.1) (h₀ r ⟨ha.trans_le hr.1, hr.2.trans htT⟩ x)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hr.1 (by linarith)) hM)
  let Y := sSup (shiftedGradientValues U a t)
  have hB := shiftedGradientValues_bddAbove S ha hat htT hU
  have hEnd (y : Torus2) (k : Fin 2) :
      (t - a) ^ (1 / 2 : ℝ) * ‖torusPartial k (U t) y‖ ≤ Y :=
    le_csSup hB ⟨t, ⟨hat, le_rfl⟩, y, k, rfl⟩
  have hY : 0 ≤ Y := (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hat.le) (1 / 2 : ℝ))
    (norm_nonneg (torusPartial 0 (U t) 0))).trans (hEnd 0 0)
  have hEst : Y ≤ C * A + P * A * (t - a) ^ (1 / 2 : ℝ) * Y + Q * A ^ 3 * (t - a) :=
    shiftedGradientSup_le_of_value_bound S ha hat htT hA hC hU hVal hK
  rw [hDa] at hEst
  have hSmall : P * A * a ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    have hEq : P * A * a ^ (1 / 2 : ℝ) = (P * M) * a ^ γ := by
      dsimp only [A]
      rw [show P * (M * a ^ (-(κ / 2))) * a ^ (1 / 2 : ℝ) =
        P * M * (a ^ (-(κ / 2)) * a ^ (1 / 2 : ℝ)) by ring, ← Real.rpow_add ha]
      rw [show -(κ / 2) + 1 / 2 = γ by dsimp only [γ]; ring]
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le (hat.le.trans ht.2) hγ.le)
      (mul_nonneg hP hM)).trans hRate
  have hAbsorb : Y ≤ 2 * (C * A + Q * A ^ 3 * a) := by
    have h := mul_le_mul_of_nonneg_right hSmall hY
    linarith only [hEst, h]
  have hUnits : a ^ (κ / 2) * A = M := by
    dsimp only [A]
    rw [show a ^ (κ / 2) * (M * a ^ (-(κ / 2))) =
      M * (a ^ (κ / 2) * a ^ (-(κ / 2))) by ring,
      ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
  have hCube : a ^ (κ / 2) * (A ^ 3 * a) = M ^ 3 * a ^ (1 - κ) := by
    have hPow : (a ^ (-(κ / 2))) ^ 3 = a ^ (-(3 * κ / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      rw [show -(κ / 2) * (↑(3 : ℕ) : ℝ) = -(3 * κ / 2) by norm_num; ring]
    rw [show A ^ 3 = M ^ 3 * (a ^ (-(κ / 2))) ^ 3 by dsimp [A]; ring, hPow]
    conv_lhs => rw [show a ^ (κ / 2) * (M ^ 3 * a ^ (-(3 * κ / 2)) * a) =
      M ^ 3 * ((a ^ (κ / 2) * a ^ (-(3 * κ / 2))) * a) by ring]
    rw [← Real.rpow_add ha]
    conv_lhs => rhs; rhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    rw [show κ / 2 + -(3 * κ / 2) + 1 = 1 - κ by ring]
  have hPow : a ^ (1 - κ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow ha.le ha₁ (show 0 ≤ 1 - κ by linarith)
  have hWeighted : a ^ (κ / 2) * Y ≤ N := by
    calc
      _ ≤ a ^ (κ / 2) * (2 * (C * A + Q * A ^ 3 * a)) :=
        mul_le_mul_of_nonneg_left hAbsorb (Real.rpow_nonneg ha.le _)
      _ = 2 * (C * (a ^ (κ / 2) * A) + Q * (a ^ (κ / 2) * (A ^ 3 * a))) := by ring
      _ = 2 * (C * M + (Q * M ^ 3) * a ^ (1 - κ)) := by rw [hUnits, hCube]; ring
      _ ≤ N := by
        dsimp only [N]
        have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg hQ (pow_nonneg hM 3))
        linarith only [h]
  have hWeightSplit :
      t ^ ((1 + κ) / 2) * ‖torusPartial j (U t) x‖ =
        2 ^ ((1 + κ) / 2) *
          (a ^ (κ / 2) * ((t - a) ^ (1 / 2 : ℝ) * ‖torusPartial j (U t) x‖)) := by
    generalize ‖torusPartial j (U t) x‖ = m
    rw [hDa, hTwo, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
    rw [← mul_assoc (a ^ (κ / 2)), ← Real.rpow_add ha,
      show κ / 2 + 1 / 2 = (1 + κ) / 2 by ring]
    ring
  rw [hWeightSplit]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hEnd x j) (Real.rpow_nonneg ha.le _)).trans hWeighted)
    (Real.rpow_nonneg (by norm_num) _)

/-- The weighted first jet is bounded on the whole positive slab whenever
the weighted value is bounded. The part separated from zero is compact. -/
theorem isDeTurckOn_weighted_gradient_bound_of_value_bound
    (S : YMHSetting n 𝔤 V) {κ T M : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (h₀ : ∀ r ∈ Ioc 0 T, ∀ x, r ^ (κ / 2) * ‖U r x‖ ≤ M) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ r ∈ Ioc 0 T, ∀ x j,
      r ^ ((1 + κ) / 2) * ‖torusPartial j (U r) x‖ ≤ M₁ := by
  obtain ⟨τ, hτ, M₁, hM₁, hNear⟩ :=
    exists_short_isDeTurckOn_weighted_gradient_bound_of_value_bound S hκ hκ₁ hT hT₁ hU h₀
  let a := τ / 2
  have ha : 0 < a := half_pos hτ.1
  have hat : a < τ := half_lt_self hτ.1
  have hGap := sub_pos.mpr hat
  have haT : a < T := hat.trans_le hτ.2
  obtain ⟨B, hB⟩ := shiftedGradientValues_bddAbove S ha haT le_rfl hU
  let C := T ^ ((1 + κ) / 2) * (B * (τ - a) ^ (-(1 / 2 : ℝ)))
  refine ⟨max M₁ C, hM₁.trans (le_max_left _ _), fun r hr x j => ?_⟩
  by_cases h : r ≤ τ
  · exact (hNear r ⟨hr.1, h⟩ x j).trans (le_max_left _ _)
  · have har := hat.trans (lt_of_not_ge h)
    have hw : (r - a) ^ (1 / 2 : ℝ) * ‖torusPartial j (U r) x‖ ≤ B :=
      hB ⟨r, ⟨har, hr.2⟩, x, j, rfl⟩
    have hB₀ := (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr har.le) (1 / 2 : ℝ))
      (norm_nonneg (torusPartial j (U r) x))).trans hw
    have hj := (unweight_rpow (sub_pos.mpr har) hw).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hGap (sub_le_sub_right (le_of_not_ge h) a) (by norm_num))
        hB₀)
    have hc : r ^ ((1 + κ) / 2) * ‖torusPartial j (U r) x‖ ≤ C :=
      mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2 (by linarith)) hj (norm_nonneg _)
        (Real.rpow_nonneg hT.le _)
    exact hc.trans (le_max_right _ _)

/-- Two positive-time DeTurck solutions with a common represented negative
Hölder trace and finite weighted values agree on a common short interval. -/
theorem exists_short_isDeTurckOn_eq_of_common_trace_of_value_bounds
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (U s))
    (hRep' : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W' s) (U' s))
    {M₀ M₀' : ℝ}
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀') :
    ∃ τ ∈ Ioc 0 T, EqOn U U' (Ioc 0 τ) := by
  obtain ⟨_, _, h₁⟩ :=
    isDeTurckOn_weighted_gradient_bound_of_value_bound S hκ hκ₁ hT hT₁ hU h₀
  obtain ⟨_, _, h₁'⟩ :=
    isDeTurckOn_weighted_gradient_bound_of_value_bound S hκ hκ₁ hT hT₁ hU' h₀'
  exact exists_short_isDeTurckOn_eq_of_common_trace S hκ hκ₁ hT hT₁ hU hU'
    hW hW' hEq hRep hRep' h₀ h₁ h₀' h₁'

end YangMillsGlobal.Proofs.RoughDeTurckResearch
