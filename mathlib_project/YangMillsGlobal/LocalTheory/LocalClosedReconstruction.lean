/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Reconstruction on the closed cylinder

Internal helpers for the dyadic block sums and their uniform convergence in §8.5.
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem block_enorm_le_solNorm {φ : ℕ → ℝ → Torus2 → E}
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖φ j t x‖ₑ ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) * solNorm act B T α 0 φ := by
  have hpoint : ‖φ j t x‖ₑ ≤ weightedWordSup act B T 0 (φ j) [] := by
    simpa only [spaceTimeDerivativeWord, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      using enorm_spaceTimeDerivativeWord_le_weightedWordSup (act := act) (B := B) 0 (φ j) [] ht x
  have hword : weightedWordSup act B T 0 (φ j) [] ≤
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) * solBlockNorm act B T α 0 ((2 : ℝ) ^ j) (φ j) := by
    simpa only [show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero] using
      weightedWordSup_le_scaled_solBlockNorm act B (T := T) (α := α) (η := 0)
        (M := (2 : ℝ) ^ j) (by positivity) (φ j) [] (by decide)
  exact hpoint.trans (hword.trans (mul_le_mul_right ((solNorm_le_iff α 0 φ).1 le_rfl j hj) _))

private theorem exists_closed_reconstruction {φ : ℕ → ℝ → Torus2 → E} {c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hφ : solNorm act B T α 0 φ < ⊤)
    (hearly : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → φ j t = 0) :
    ∃ G : C(Icc (0 : ℝ) T × Torus2, E),
      (∀ x (ht : (0 : ℝ) ∈ Icc 0 T), G (⟨0, ht⟩, x) = 0) ∧
      ∀ p : Icc (0 : ℝ) T × Torus2, 0 < (p.1 : ℝ) →
        HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => φ j p.1 p.2) (G p) := by
  classical
  let J := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let block (j : J) (p : Icc (0 : ℝ) T × Torus2) : E :=
    if 0 < (p.1 : ℝ) then φ j p.1 p.2 else 0
  have htime : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hblock (j : J) : Continuous (block j) := by
    have hnorm := (solNorm_le_iff (act := act) (B := B) α 0 φ).1 le_rfl j j.property
    have hcont := (isParabolicC10On_of_solBlockNorm_ne_top (hnorm.trans_lt hφ).ne [] (by decide)).1
    have hpos : ContinuousOn (block j) {p | 0 < (p.1 : ℝ)} := by
      refine (hcont.comp (htime.prodMk continuous_snd).continuousOn ?_).congr ?_
      · exact fun p hp => ⟨⟨hp, p.1.property.2⟩, mem_univ _⟩
      · exact fun _ hp => ite_eq_left hp
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : 0 < (p.1 : ℝ)
    · exact (hpos p hp).continuousAt ((isOpen_Ioi.preimage htime).mem_nhds hp)
    · have hp0 : (p.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.1.property.1
      have hnear : {q | (q.1 : ℝ) < c / ((2 : ℝ) ^ (j : ℕ)) ^ 2} ∈ 𝓝 p :=
        (isOpen_Iio.preimage htime).mem_nhds (show (p.1 : ℝ) < _ by rw [hp0]; positivity)
      have hconst : ContinuousAt (fun _ : Icc (0 : ℝ) T × Torus2 => (0 : E)) p :=
        continuousAt_const
      refine hconst.congr ?_
      filter_upwards [hnear] with q hq
      by_cases hq0 : 0 < (q.1 : ℝ)
      · simp only [block, ite_eq_left hq0,
          hearly j j.property q.1 ⟨hq0, q.1.property.2⟩ hq, Pi.zero_apply]
      · simp only [block, ite_eq_right hq0]
  let weight (j : ℕ) := ((2 : ℝ) ^ j) ^ (-α)
  have hweight : Summable weight := by
    have heq (j : ℕ) : weight j = ((2 : ℝ) ^ (-α)) ^ j := by
      change ((2 : ℝ) ^ j) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ j
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    simpa only [← heq] using summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hα))
  have hmajor := (hweight.subtype (fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j)).mul_right
    (solNorm act B T α 0 φ).toReal
  have hle (j : J) (p : Icc (0 : ℝ) T × Torus2) :
      ‖block j p‖ ≤ weight j * (solNorm act B T α 0 φ).toReal := by
    by_cases hp : 0 < (p.1 : ℝ)
    · have h := block_enorm_le_solNorm (act := act) (B := B) (α := α) (φ := φ) j.property
        ⟨hp, p.1.property.2⟩ p.2
      have hfin : ENNReal.ofReal (weight j) * solNorm act B T α 0 φ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.ne
      have hw : 0 ≤ weight j := by positivity
      simpa only [block, ite_eq_left hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, toReal_enorm]
        using ENNReal.toReal_mono hfin h
    · rw [show block j p = 0 from ite_eq_right hp, norm_zero]
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  refine ⟨⟨fun p => ∑' j : J, block j p, continuous_tsum hblock hmajor hle⟩, ?_, ?_⟩
  · intro x ht
    change (∑' j : J, block j (⟨0, ht⟩, x)) = 0
    simp [block]
  · intro p hp
    have hs := Summable.of_nonneg_of_le (fun j : J => norm_nonneg (block j p))
      (fun j => hle j p) hmajor
    change HasSum (fun j : J => φ j p.1 p.2) (∑' j : J, block j p)
    simpa only [block, ite_eq_left hp] using hs.of_norm.hasSum

/-- Internal (L10668–10697). Dyadic block families with finite and convergent `solNorm` at a
positive exponent, vanishing early, reconstruct to continuous fields on the closed cylinder that
vanish at time zero; the reconstructions converge uniformly. -/
theorem exists_closedCylinder_blockReconstruction
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α c : ℝ) (f : ℕ → ℕ → ℝ → Torus2 → E) (v : ℕ → ℝ → Torus2 → E) :
    0 < T → T ≤ 1 / 128 → 0 < α → 0 < c →
    (∀ m, VanishesEarly T c (f m)) →
    (∀ m, solNorm act B T α 0 (f m) < ⊤) → solNorm act B T α 0 v < ⊤ →
    Tendsto (fun m => solNorm act B T α 0 (f m - v)) atTop (𝓝 0) →
    ∃ (F : ℕ → C(Icc (0 : ℝ) T × Torus2, E)) (U : C(Icc (0 : ℝ) T × Torus2, E)),
      (∀ x (ht : (0 : ℝ) ∈ Icc 0 T), (∀ m, F m (⟨0, ht⟩, x) = 0) ∧
        U (⟨0, ht⟩, x) = 0) ∧
      (∀ p : Icc (0 : ℝ) T × Torus2, 0 < (p.1 : ℝ) →
        (∀ m, HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          f m j p.1 p.2) (F m p)) ∧
        HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => v j p.1 p.2) (U p)) ∧
      Tendsto F atTop (𝓝 U) := by
  intro hT hT' hα hc hearly hf hv hconv
  have hEarlyLimit (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (t : ℝ) (ht : t ∈ Ioc 0 T)
      (htc : t < c / ((2 : ℝ) ^ j) ^ 2) : v j t = 0 := by
    funext x
    have hlim : Tendsto (fun _ : ℕ => ‖v j t x‖ₑ) atTop (𝓝 0) := by
      have hupper : Tendsto (fun m => ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α)) *
          solNorm act B T α 0 (f m - v)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => bot_le) (fun m => ?_)
      simpa only [Pi.sub_apply, hearly m j hj t ⟨ht.1.le, ht.2⟩ htc, Pi.zero_apply, zero_sub,
        enorm_neg] using block_enorm_le_solNorm (act := act) (B := B) (α := α)
          (φ := f m - v) hj ht x
    exact enorm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
  choose F hF using fun m => exists_closed_reconstruction hα hc (hf m)
    (fun j hj t ht htc => hearly m j hj t ⟨ht.1.le, ht.2⟩ htc)
  obtain ⟨U, hU⟩ := exists_closed_reconstruction hα hc hv hEarlyLimit
  refine ⟨F, U, fun x ht => ⟨fun m => (hF m).1 x ht, hU.1 x ht⟩,
    fun p hp => ⟨fun m => (hF m).2 p hp, hU.2 p hp⟩, ?_⟩
  obtain ⟨C, hC⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := E)
    (lam := 1 - α) (sub_lt_self 1 hα)
  let K := ENNReal.ofReal C * ENNReal.ofReal (T ^ (α / 2))
  let bound (m : ℕ) := K * solNorm act B T α 0 (f m - v)
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hK)
  have hreal : Tendsto (fun m => (bound m).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ bound) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbound
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hreal (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [(tendsto_order.1 hbound).2 ⊤ ENNReal.zero_lt_top] with m hm
  refine (ContinuousMap.dist_le ENNReal.toReal_nonneg).2 fun p => ?_
  by_cases hp : 0 < (p.1 : ℝ)
  · let J := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
    have hsum : HasSum (fun j : J => (f m - v) j p.1 p.2) (F m p - U p) :=
      ((hF m).2 p hp).sub (hU.2 p hp)
    have hsup : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖∑' j : J, (f m - v) j t x‖ₑ) ≤ bound m := by
      simpa only [J, bound, K, sub_sub_cancel] using hC act B T (f m - v) hT hT'
    have hpoint : ‖F m p - U p‖ₑ ≤ bound m := by
      rw [← hsum.tsum_eq]
      exact (le_iSup₂_of_le (p.1 : ℝ) (show (p.1 : ℝ) ∈ Ioc 0 T from ⟨hp, p.1.property.2⟩)
        (le_iSup (fun x => ‖∑' j : J, (f m - v) j p.1 x‖ₑ) p.2)).trans hsup
    simpa only [dist_eq_norm, toReal_enorm] using ENNReal.toReal_mono hm.ne hpoint
  · have hp0 : (p.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.1.property.1
    have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have heq : p = (⟨0, hzero⟩, p.2) := Prod.ext (Subtype.ext hp0) rfl
    rw [heq, (hF m).1, hU.1, dist_self]
    exact ENNReal.toReal_nonneg

end YangMillsGlobal.Proofs
