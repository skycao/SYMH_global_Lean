module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.CovariantAnsatz

/-! # Pointwise estimates for weighted solution spaces

Internal helpers for issue #105, from `Yang-Mills_Global.tex` §7.1 (L8298–8337)
and §7.2 (L8834–8836).
-/

public section

namespace YangMillsGlobal

/-- Internal (L8306 "by interpolation", L8834–8836): for `a, b ≥ 0` and `0 ≤ w ≤ 1`,
`min(a, b) ≤ a^w b^{1-w}`, since `min(a,b) = min(a,b)^w min(a,b)^{1-w}` and `rpow` is monotone
in the base for nonnegative exponents. -/
theorem min_le_rpow_mul_rpow_one_sub {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hw' : w ≤ 1) :
    min a b ≤ a ^ w * b ^ (1 - w) := by
  have hmin : 0 ≤ min a b := le_min ha hb
  calc
    min a b = (min a b) ^ (w + (1 - w)) := by
      rw [show w + (1 - w) = 1 by ring, Real.rpow_one]
    _ = (min a b) ^ w * (min a b) ^ (1 - w) :=
      Real.rpow_add_of_nonneg hmin hw (sub_nonneg.mpr hw')
    _ ≤ a ^ w * b ^ (1 - w) :=
      mul_le_mul (Real.rpow_le_rpow hmin (min_le_left _ _) hw)
        (Real.rpow_le_rpow hmin (min_le_right _ _) (sub_nonneg.mpr hw'))
        (Real.rpow_nonneg hmin _) (Real.rpow_nonneg ha _)

/-- Internal (L8305–8306, `local:lem-solution-spaces-hoelder`, interpolation between `β = 0` and
`β = 2`): a Banach-valued `f` bounded by `A` and `L`-Lipschitz on `S` is `θ`-Hölder there with
constant `2^{1-θ} A^{1-θ} L^θ`, by `min_le_rpow_mul_rpow_one_sub` applied to
`‖f t - f s‖ ≤ min(2A, L|t - s|)`. -/
theorem norm_sub_le_of_norm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {S : Set ℝ} {A L θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hA : ∀ t ∈ S, ‖f t‖ ≤ A)
    (hL : ∀ t ∈ S, ∀ s ∈ S, ‖f t - f s‖ ≤ L * |t - s|) :
    ∀ t ∈ S, ∀ s ∈ S,
      ‖f t - f s‖ ≤ 2 ^ (1 - θ) * A ^ (1 - θ) * L ^ θ * |t - s| ^ θ := by
  intro t ht s hs
  have hA0 := (norm_nonneg (f t)).trans (hA t ht)
  by_cases hts : t = s
  · subst s
    rcases hθ.eq_or_lt with rfl | hθpos
    · simp only [sub_self, norm_zero, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
      positivity
    · simp [Real.zero_rpow hθpos.ne']
  have hlag := (norm_nonneg (f t - f s)).trans (hL t ht s hs)
  have hL0 := nonneg_of_mul_nonneg_left hlag (abs_pos.mpr (sub_ne_zero.mpr hts))
  have hbound : ‖f t - f s‖ ≤ 2 * A := by
    calc
      ‖f t - f s‖ ≤ ‖f t‖ + ‖f s‖ := norm_sub_le _ _
      _ ≤ 2 * A := by linarith only [hA t ht, hA s hs]
  calc
    ‖f t - f s‖ ≤ min (L * |t - s|) (2 * A) := le_min (hL t ht s hs) hbound
    _ ≤ (L * |t - s|) ^ θ * (2 * A) ^ (1 - θ) :=
      min_le_rpow_mul_rpow_one_sub hlag (by positivity) hθ hθ'
    _ = _ := by
      rw [Real.mul_rpow hL0 (abs_nonneg _), Real.mul_rpow (by norm_num) hA0]
      ring

/-- Internal (L8308–8313, proof of `local:lem-solution-spaces-hoelder`, "`t^{-1} ≲ M²` on the
support of `φ_M`", where `φ_M(t) = 0` for `t ≪ M⁻²` is read as `t < c M⁻²` for some `c > 0`):
for `t ≥ c M⁻²`, `t^{-η/2-1} = t^{-η/2} t^{-1} ≤ c⁻¹ M² t^{-η/2}` (`c = 1/16` for the
`χ_M`-support convention gives `16 M²`). -/
theorem rpow_neg_half_sub_one_le_of_le {M t c η : ℝ} (hc : 0 < c) (hM : 0 < M)
    (ht : c / M ^ 2 ≤ t) :
    t ^ (-η / 2 - 1) ≤ M ^ 2 / c * t ^ (-η / 2) := by
  have ht0 := (div_pos hc (sq_pos_of_pos hM)).trans_le ht
  have hinv : t⁻¹ ≤ M ^ 2 / c := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) ht
  rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

/-- Internal (L8329–8337, proof of `local:lem-sol-different-regularities-weights`): if
`α₁ + η₁ ≤ α₂ + η₂` and `η₂ ≤ η₁`, then on times `t ≥ c N⁻²` and for `N ≥ N_lo`,
`N^{α₁} t^{-η₁/2} ≤ C T^{(α₂+η₂-(α₁+η₁))/2} N^{α₂} t^{-η₂/2}` with `C` independent of `T, N, t`:
`t^{(η₂-η₁)/2} ≤ c^{(η₂-η₁)/2} N^{η₁-η₂}` (nonpositive exponent), then
`N^{α₁+η₁-α₂-η₂} ≤ (128T)^{(α₂+η₂-α₁-η₁)/2}` by `rpow_neg_le_of_isGreatest_lowScale_le`. -/
theorem exists_rpow_mul_rpow_neg_le_of_isGreatest_lowScale {α₁ α₂ η₁ η₂ c : ℝ}
    (hαη : α₁ + η₁ ≤ α₂ + η₂) (hη : η₂ ≤ η₁) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ T Nlo N t : ℝ, 0 < T →
      IsGreatest
        {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo →
      Nlo ≤ N → c / N ^ 2 ≤ t →
      N ^ α₁ * t ^ (-η₁ / 2) ≤
        C * T ^ ((α₂ + η₂ - (α₁ + η₁)) / 2) * N ^ α₂ * t ^ (-η₂ / 2) := by
  let a := α₂ + η₂ - (α₁ + η₁)
  let b := (η₂ - η₁) / 2
  have ha : 0 ≤ a := sub_nonneg.mpr hαη
  have hb : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) (by norm_num)
  refine ⟨c ^ b * (128 : ℝ) ^ (a / 2), by positivity, ?_⟩
  intro T Nlo N t hT hNlo hN ht
  have hNlo0 : 0 < Nlo := by
    obtain ⟨j, rfl⟩ := hNlo.1.1
    positivity
  have hN0 := hNlo0.trans_le hN
  have htbase : 0 < c / N ^ 2 := by positivity
  have ht0 := htbase.trans_le ht
  have htime : t ^ b ≤ c ^ b * N ^ (η₁ - η₂) := by
    refine (Real.rpow_le_rpow_of_nonpos htbase ht hb).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hc.le (by positivity), ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_natCast_mul hN0.le]
    congr 2
    dsimp [b]
    ring
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT hNlo ha hN
  rw [Real.mul_rpow (by norm_num) hT.le] at hscale
  calc
    N ^ α₁ * t ^ (-η₁ / 2) = N ^ α₁ * t ^ b * t ^ (-η₂ / 2) := by
      rw [mul_assoc, ← Real.rpow_add ht0]
      congr 2
      dsimp [b]
      ring
    _ ≤ N ^ α₁ * (c ^ b * N ^ (η₁ - η₂)) * t ^ (-η₂ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime (by positivity)) (by positivity)
    _ = c ^ b * N ^ (-a) * N ^ α₂ * t ^ (-η₂ / 2) := by
      congr 1
      calc
        _ = c ^ b * (N ^ α₁ * N ^ (η₁ - η₂)) := by ring
        _ = c ^ b * (N ^ (-a) * N ^ α₂) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          congr 2
          dsimp [a]
          ring
        _ = _ := by ring
    _ ≤ _ := by
      simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hscale
          (show 0 ≤ N ^ α₂ * t ^ (-η₂ / 2) by positivity))
        (Real.rpow_nonneg hc.le b)

end YangMillsGlobal
