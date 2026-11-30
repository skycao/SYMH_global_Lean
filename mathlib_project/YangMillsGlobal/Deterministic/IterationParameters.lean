/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Scalar parameters for the deterministic iteration -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal.Proofs

/-- Internal (#103; TeX L2491–2526, L7235–7322 and L7324–7690). The scalar
inequalities used in the one-step deterministic energy estimates. -/
structure IterationParameterBounds (γ₀ γ₁ a ϰ : ℝ) : Prop where
  gammaZero_gt : 2 < γ₀
  gammaOne_gt : 4 < γ₁
  gammaOne_lt : γ₁ < 5
  a_pos : 0 < a
  base_pos : 0 < ϰ
  kappa_pos : 0 < kappaOf ϰ
  kappa_le_a : kappaOf ϰ ≤ a
  kappa_lt_half : kappaOf ϰ < 1 / 2
  r_ge_four : 4 ≤ rOf ϰ
  inv_r : 1 / rOf ϰ = (kappaOf ϰ) ^ 2
  inv_r_lt : 1 / rOf ϰ < kappaOf ϰ / 2
  rough_cutoff_gain : 0 < (1 - kappaOf ϰ) / 2 - 3 * a
  curvature_young : 20 * a + 3 * kappaOf ϰ ≤ 1
  current_gamma_gain : 50 * a < γ₁ - 4
  current_small_case : 10 * a + 4 / 5 + kappaOf ϰ ≤ 1
  current_error_gain : kappaOf ϰ + 10 * a ≤ γ₁ - 4
  regular_smallness_gain : γ₁ - 4 + 1 / rOf ϰ + 11 * a ≤ (γ₀ - 2) / 100
  rough_smallness_gain : γ₁ - 4 + 13 * a ≤ (1 - kappaOf ϰ) / 2
  jet_gain_nonneg : 0 ≤ (γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ
  jet_second_term : (γ₀ - 2) / 50 - 2 / rOf ϰ + kappaOf ϰ + 4 * a ≤ 1
  derivative_rough_error :
    kappaOf ϰ / 2 + (31 / 10 : ℝ) * a + ((γ₀ - 2) / 50 - 2 * a - 2 / rOf ϰ) ≤ 1 / 2
  heat_comparison_gain : 1 / 3 ≤ (1 - kappaOf ϰ) / 2 - (201 / 100 : ℝ) * a
  pairing_heat_error : γ₁ - 4 ≤ 1 / 3 - kappaOf ϰ / 2 - a
  pairing_young :
    -1 + kappaOf ϰ ≤ (((γ₁ - 4) / 2) * (γ₁ + 2) - (γ₁ - 1)) / 3
  crude_curl_square : 1 + 5 * a ≤ 7 / 4
  crude_curl_pairing : 3 / 2 + 3 * a + kappaOf ϰ / 2 ≤ 7 / 4
  crude_bracket_pairing : 1 + 5 * a + kappaOf ϰ ≤ 7 / 4
  crude_higgs_pairing :
    (1 / 2 - (γ₀ - 2) / 100) * (γ₁ - 1) + kappaOf ϰ / 2 + 2 * a ≤ 7 / 4

/-- Internal (#103; TeX L2491–2526, L7235–7322 and L7324–7690). The scalar
inequalities hold under the nested small-parameter choices of §3. -/
theorem eventually_iterationParameterBounds_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      IterationParameterBounds γ₀ γ₁ a ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ₀
  have hγ₀pos : 2 < γ₀ := hγ₀.1
  have hγ₀upper : γ₀ < 3 := hγ₀.2
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < 4 + (γ₀ - 2) / 200 by linarith)]
    with γ₁ hγ₁
  have hγ₁pos : 4 < γ₁ := hγ₁.1
  have hγ₁upper : γ₁ < 4 + (γ₀ - 2) / 200 := hγ₁.2
  have hγ₁small : γ₁ < 17 / 4 := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
    min (1 / 1000) (min ((γ₁ - 4) / 100) ((γ₀ - 2) / 10000)) by
      exact lt_min (by norm_num) (lt_min (by linarith) (by linarith)))] with a ha
  have hapos : 0 < a := ha.1
  obtain ⟨hasmall, haγ₁, haγ₀⟩ := lt_min_iff.mp ha.2 |>.imp_right lt_min_iff.mp
  filter_upwards [Ioo_mem_nhdsGT hapos] with ϰ hϰ
  have hϰpos : 0 < ϰ := hϰ.1
  have hϰupper : ϰ < a := hϰ.2
  have hκpos : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκa : kappaOf ϰ ≤ a := by
    have hϰone : ϰ ≤ 1 := by linarith
    exact (show ϰ ^ (64 : ℕ) ≤ ϰ ^ (1 : ℕ) from
      pow_le_pow_of_le_one hϰpos.le hϰone (by norm_num)).trans (by simpa using hϰupper.le)
  have hκhalf : kappaOf ϰ < 1 / 2 := by linarith
  have hInv : 1 / rOf ϰ = (kappaOf ϰ) ^ 2 := by
    change 1 / ϰ ^ (-(128 : ℤ)) = (ϰ ^ (64 : ℕ)) ^ 2
    rw [one_div, zpow_neg, inv_inv, ← pow_mul]
    rfl
  have hInvPos : 0 ≤ 1 / rOf ϰ := by rw [hInv]; positivity
  have hInvLt : 1 / rOf ϰ < kappaOf ϰ / 2 := by
    rw [hInv, pow_two, ← mul_one_div]
    exact mul_lt_mul_of_pos_left hκhalf hκpos
  have hTwoInv : 2 / rOf ϰ = 2 * (1 / rOf ϰ) := (mul_one_div _ _).symm
  have hr : 4 ≤ rOf ϰ := by
    have hrpos : 0 < rOf ϰ := by unfold rOf; positivity
    have hquarter : 1 / rOf ϰ ≤ 1 / 4 := by linarith
    have hmul := (div_le_iff₀ hrpos).mp hquarter
    linarith only [hmul]
  have hPairingSq : 0 ≤ (γ₁ - 4) ^ 2 := sq_nonneg _
  have hHiggsProduct : (1 / 2 - (γ₀ - 2) / 100) * (γ₁ - 1) ≤ (1 / 2) * (γ₁ - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨hγ₀pos, hγ₁pos, by linarith, hapos, hϰpos, hκpos, hκa, hκhalf, hr,
    hInv, hInvLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [hTwoInv]
  all_goals linarith

/-- Internal (#103; TeX L2517–2526 and L7290–7305). One positive cutoff
suffices for a finite family of positive-power smallness bounds. -/
theorem exists_iteration_cutoff_internal {m : ℕ} (p A b : Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (hA : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 < b i) :
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ t ∈ Ioc 0 T₀, ∀ i, A i * t ^ (p i) ≤ b i := by
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, A i * t ^ (p i) ≤ b i := by
    apply Filter.eventually_all.2
    intro i
    have hScale : 0 < max 1 (A i) := zero_lt_one.trans_le (le_max_left _ _)
    have hLim : Tendsto (fun t : ℝ => t ^ (p i)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (hp i).ne'] using
        (Real.continuousAt_rpow_const 0 (p i) (.inr (hp i).le)).tendsto.mono_left
          nhdsWithin_le_nhds
    filter_upwards [hLim.eventually_lt_const (div_pos (hb i) hScale)] with t ht
    calc
      _ ≤ A i * (b i / max 1 (A i)) := mul_le_mul_of_nonneg_left ht.le (hA i)
      _ ≤ max 1 (A i) * (b i / max 1 (A i)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (hb i).le hScale.le)
      _ = b i := mul_div_cancel₀ _ hScale.ne'
  obtain ⟨u, hu, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hNear
  refine ⟨min u (1 / 128), ⟨lt_min hu (by norm_num), min_le_right _ _⟩, ?_⟩
  intro t ht
  exact hsmall ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

end YangMillsGlobal.Proofs
