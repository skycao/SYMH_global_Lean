/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import YangMillsGlobal.Heat.PositiveTimeParametrix
public import Mathlib.Topology.MetricSpace.Holder
import YangMillsGlobal.Gauge.RoughGaugeAction

/-! # Differentiation of Hölder fields in the negative Hölder norm -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem norm_comp_sub_flatHeatEvolution_le_of_holderWith
    {t β L : ℝ≥0} (ht : (0 : ℝ) < t) (hβ₀ : 0 < β) (hβ₂ : (β : ℝ) ≤ 2)
    (f : C(Torus2, E)) (hf : HolderWith L β f) :
    ‖f - flatHeatEvolution t f‖ ≤ Real.pi ^ 2 * (L : ℝ) * (t : ℝ) ^ ((β : ℝ) / 2) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖f x - flatHeatEvolution t f x‖ ≤ _
  rw [norm_sub_rev, flatHeatEvolution_apply_pos ht]
  let k := torusHeatKernel (t : ℝ)
  have hk : Continuous k := continuous_torusHeatKernel ht
  have hx : Continuous (fun z : Torus2 => f (x - z)) :=
    f.continuous.comp (continuous_const.sub continuous_id)
  have hmass : (∫ z : Torus2, k z • f x) = f x := by
    rw [integral_smul_const, integral_torusHeatKernel ht, one_smul]
  have hrep : (∫ z : Torus2, k z • f (x - z)) - f x =
      ∫ z : Torus2, k z • (f (x - z) - f x) := by
    calc
      _ = (∫ z : Torus2, k z • f (x - z)) - ∫ z : Torus2, k z • f x :=
        congrArg (fun v => (∫ z : Torus2, k z • f (x - z)) - v) hmass.symm
      _ = _ := by
        simp_rw [smul_sub]
        exact (integral_sub (integrable_of_continuous_torus (hk.smul hx))
          (integrable_of_continuous_torus (hk.smul continuous_const))).symm
  rw [hrep]
  have hInt : Integrable (fun z : Torus2 => k z * ‖z‖ ^ (β : ℝ)) :=
    integrable_of_continuous_torus (hk.mul (continuous_norm.rpow_const
      fun z => Or.inr (show 0 ≤ (β : ℝ) from β.property)))
  calc
    _ ≤ ∫ z : Torus2, (L : ℝ) * (k z * ‖z‖ ^ (β : ℝ)) := by
      apply norm_integral_le_of_norm_le (hInt.const_mul _)
      filter_upwards with z
      have hdist : dist (x - z) x = ‖z‖ := by
        rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg]
      have hdiff : ‖f (x - z) - f x‖ ≤ (L : ℝ) * ‖z‖ ^ (β : ℝ) := by
        simpa only [← dist_eq_norm, hdist] using hf.dist_le (x - z) x
      rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos ht z).le,
        mul_left_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiff (torusHeatKernel_pos ht z).le
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm (Real.pi ^ 2) (L : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (integral_torusHeatKernel_mul_norm_rpow_le ht
          (NNReal.coe_pos.mpr hβ₀) hβ₂) L.property

private theorem flatHeatEvolutionPartial_double (j : Fin 2) {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) :
    flatHeatEvolutionPartial j (2 * (t : ℝ)) f =
      flatHeatEvolutionPartial j t (flatHeatEvolution t f) := by
  have hsum : (0 : ℝ) < ((t + t : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact add_pos ht ht
  have hcoe : ((t + t : ℝ≥0) : ℝ) = 2 * (t : ℝ) := by
    rw [NNReal.coe_add, two_mul]
  ext x
  rw [← hcoe, flatHeatEvolutionPartial_eq_torusPartial j hsum,
    flatHeatEvolutionPartial_eq_torusPartial j ht, flatHeatEvolution_add]

private theorem le_of_geometric_recurrence {F : ℕ → ℝ} {A B r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hB : ∀ k, F k ≤ B)
    (hF : ∀ k, F k ≤ A + r * F (k + 1)) :
    F 0 ≤ A / (1 - r) := by
  let K := A / (1 - r)
  have hK : A + r * K = K := by
    dsimp only [K]
    field_simp [ne_of_gt (sub_pos.mpr hr₁)]
    ring
  have hN (n : ℕ) : ∀ k, F k ≤ K + r ^ n * (B - K) := by
    induction n with
    | zero =>
        intro k
        simpa only [pow_zero, one_mul, add_sub_cancel] using hB k
    | succ n ih =>
        intro k
        calc
          F k ≤ A + r * F (k + 1) := hF k
          _ ≤ A + r * (K + r ^ n * (B - K)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (ih (k + 1)) hr₀) A
          _ = (A + r * K) + r ^ (n + 1) * (B - K) := by rw [pow_succ]; ring
          _ = _ := by rw [hK]
  have hr : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hlim : Tendsto (fun n : ℕ => K + r ^ n * (B - K)) atTop (𝓝 K) := by
    simpa only [zero_mul, add_zero] using (hr.mul_const (B - K)).const_add K
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => hN n 0)

/-- The coordinate derivative of the heat evolution has a uniform weighted bound
in terms of the Hölder constant of the initial field. -/
theorem exists_scaled_norm_flatHeatEvolutionPartial_le_of_holderWith (j : Fin 2) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ≥0} (f : C(Torus2, E)), HolderWith L (1 - κ).toNNReal f →
      ∀ (t : ℝ≥0), 0 < (t : ℝ) →
      (t : ℝ) ^ (κ / 2) * ‖flatHeatEvolutionPartial j t f‖ ≤ C * (L : ℝ) := by
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ (sub_nonneg.mpr hκ₁.le)
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by rw [hβcast]; linarith)
  have hβ₂ : (β : ℝ) ≤ 2 := by rw [hβcast]; linarith
  obtain ⟨M, hM, hD⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
  let r : ℝ := 2 ^ (-(κ / 2))
  have hrpos : 0 < r := by dsimp only [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨M * Real.pi ^ 2 / (1 - r), by positivity, ?_⟩
  intro L f hf t ht
  let A := M * Real.pi ^ 2 * (L : ℝ)
  let tN (n : ℕ) : ℝ≥0 := 2 ^ n * t
  have htN₀ (n : ℕ) : 0 < (tN n : ℝ) := by dsimp [tN]; positivity
  have htN (n : ℕ) : (t : ℝ) ≤ tN n := by
    change (t : ℝ) ≤ ((2 : ℝ≥0) ^ n * t : ℝ≥0)
    push_cast
    exact le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hsucc (n : ℕ) : (tN (n + 1) : ℝ) = 2 * (tN n : ℝ) := by
    simp only [tN, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, pow_succ]
    ring
  let F (n : ℕ) := (tN n : ℝ) ^ (κ / 2) * ‖flatHeatEvolutionPartial j (tN n) f‖
  let B := M * (t : ℝ) ^ ((κ - 1) / 2) * ‖f‖
  have hB (n : ℕ) : F n ≤ B := by
    have hpow : (tN n : ℝ) ^ ((κ - 1) / 2) ≤ (t : ℝ) ^ ((κ - 1) / 2) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : (κ - 1) / 2 ≤ 0)
        ht (htN₀ n) (htN n)
    calc
      F n ≤ (tN n : ℝ) ^ (κ / 2) * (M * (tN n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (((flatHeatEvolutionPartial j (tN n)).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hD (tN n) (htN₀ n)) (norm_nonneg _))) (by positivity)
      _ = M * (tN n : ℝ) ^ ((κ - 1) / 2) * ‖f‖ := by
        rw [show (κ - 1) / 2 = κ / 2 + -(1 / 2 : ℝ) by ring, Real.rpow_add (htN₀ n)]
        ring
      _ ≤ B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) (norm_nonneg _)
  have hstep (n : ℕ) : F n ≤ A + r * F (n + 1) := by
    let P := flatHeatEvolutionPartial (E := E) j (tN n)
    let g := flatHeatEvolution (tN n) f
    have hg : P g = flatHeatEvolutionPartial j (tN (n + 1)) f := by
      rw [hsucc, flatHeatEvolutionPartial_double j (htN₀ n)]
    have hsplit : ‖P f‖ ≤ ‖P (f - g)‖ + ‖P g‖ := by
      have heq : P (f - g) + P g = P f := by rw [← map_add, sub_add_cancel]
      exact heq ▸ norm_add_le (P (f - g)) (P g)
    have happrox := norm_comp_sub_flatHeatEvolution_le_of_holderWith (htN₀ n) hβ₀ hβ₂ f hf
    have herror : ‖P (f - g)‖ ≤
        (M * (tN n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Real.pi ^ 2 * (L : ℝ) * (tN n : ℝ) ^ ((1 - κ) / 2)) := by
      have hp : ‖P‖ ≤ M * (tN n : ℝ) ^ (-(1 / 2 : ℝ)) := hD (tN n) (htN₀ n)
      rw [hβcast] at happrox
      exact (P.le_opNorm _).trans (mul_le_mul hp happrox (norm_nonneg _) (by positivity))
    have helapsed : (tN n : ℝ) ^ (κ / 2) = r * (tN (n + 1) : ℝ) ^ (κ / 2) := by
      rw [hsucc, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (htN₀ n).le]
      dsimp only [r]
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), neg_add_cancel,
        Real.rpow_zero, one_mul]
    calc
      F n ≤ (tN n : ℝ) ^ (κ / 2) * (‖P (f - g)‖ + ‖P g‖) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ (tN n : ℝ) ^ (κ / 2) *
          ((M * (tN n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Real.pi ^ 2 * (L : ℝ) * (tN n : ℝ) ^ ((1 - κ) / 2)) + ‖P g‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left herror _) (by positivity)
      _ = _ := by
        rw [mul_add, hg]
        dsimp only [F]
        rw [← mul_assoc r, ← helapsed]
        congr 1
        calc
          _ = A * ((tN n : ℝ) ^ (κ / 2) * (tN n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (tN n : ℝ) ^ ((1 - κ) / 2)) := by dsimp only [A]; ring
          _ = A := by
            rw [← Real.rpow_add (htN₀ n), ← Real.rpow_add (htN₀ n),
              show κ / 2 + -(1 / 2 : ℝ) + (1 - κ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have h := le_of_geometric_recurrence hrpos.le hr₁ hB hstep
  have hA : A / (1 - r) = M * Real.pi ^ 2 / (1 - r) * (L : ℝ) := by dsimp only [A]; ring
  rw [hA] at h
  simpa only [F, tN, pow_zero, one_mul] using h

/-- A spatial derivative maps a periodic `(1-κ)`-Hölder field into the frozen
negative Hölder norm, with a bound proportional to its Hölder seminorm. -/
theorem exists_negHolderNorm_torusPartial_le_of_holderWith (j : Fin 2) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ≥0} (f : C(Torus2, E)), HolderWith L (1 - κ).toNNReal f →
      ContDiff ℝ 1 (f ∘ torusProj) → ∀ U : TestDual E, IsRepresentedBy U (torusPartial j f) →
      negHolderNorm (-κ) U ≤ ENNReal.ofReal (C * (L : ℝ)) := by
  obtain ⟨C, hC₀, hScaled⟩ :=
    exists_scaled_norm_flatHeatEvolutionPartial_le_of_holderWith (E := E) j hκ₀ hκ₁
  refine ⟨C, hC₀, ?_⟩
  intro L f hf hC U hU
  let f' : C(Torus2, E) := ⟨torusPartial j f, continuous_torusPartial hC j⟩
  have hdist : IsDistribution U := hU.isDistribution (integrable_of_continuous_torus f'.continuous)
  rw [negHolderNorm, ite_eq_left ⟨neg_lt_zero.mpr hκ₀, hdist⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  let t' := t.toNNReal
  have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have hpos : (0 : ℝ) < t' := ht' ▸ ht.1
  have hheat : heatFlow t U x = flatHeatEvolutionPartial j t f x := by
    calc
      _ = flatHeatEvolution t' f' x := (flatHeatEvolution_eq_heatFlow ht.1 f' hU x).symm
      _ = flatHeatEvolutionPartial j (t' : ℝ) f x :=
        congrArg (fun v : C(Torus2, E) => v x) (flatHeatEvolution_torusPartial_eq j hpos f hC)
      _ = _ := congrArg (fun s : ℝ => flatHeatEvolutionPartial j s f x) ht'
  have hpow : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
  rw [hheat, neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul hpow]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left ((flatHeatEvolutionPartial j t f).norm_coe_le_norm x)
    hpow).trans (by
      rw [← ht']
      exact hScaled f hf t' hpos)

end YangMillsGlobal

end
