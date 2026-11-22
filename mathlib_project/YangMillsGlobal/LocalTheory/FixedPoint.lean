module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct

/-!
# Exponent closure of the local self-map estimate

Internal helper for #105, `Yang-Mills_Global.tex` L10610–10632 (`local:eq-main-self-map`).
-/

public section

open Set Filter
open scoped Topology

namespace YangMillsGlobal

/-- Internal (L10610–10632, closure of `local:eq-main-self-map`): with `λ₁ = ϰ²`, `λ₂ = ϰ`
(`prelim:eq-parameters`) and `γ₀ > 2` chosen before `ϰ` (R-027 (7), (9)), for every constant `C`
and all sufficiently small `T`, the right-hand side of `local:eq-main-self-map` evaluated at
`ξ = ‖Ξ‖ ≤ T^{-λ₁}`, `h = ‖Φ₀⁺‖_{L^r} + ‖Φ̃₀‖ ≤ 2T^{-1/γ₀}`, `R = ‖𝓡‖ ≤ C T^{-1/γ₀-λ₂}`,
`Y = ‖𝒴‖ ≤ T^{-1/γ₀-λ₂}` is at most the ball radius `T^{-1/γ₀-λ₂}`. Each of the six terms is
`O(T^{e})` with `e + 1/γ₀ + ϰ > 0`, using `1/γ₀ < 1/2`, `2ϰ² < ϰ` and `ϰ² + ϰ < 1/2 - 1/γ₀`. -/
theorem eventually_mainSelfMap_exponent_closure {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ C : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
      ∀ ξ h R Y : ℝ, 0 ≤ ξ → 0 ≤ h → 0 ≤ R → 0 ≤ Y →
        ξ ≤ T ^ (-ϰ ^ 2) → h ≤ 2 * T ^ (-(1 / γ₀)) →
        R ≤ C * T ^ (-(1 / γ₀) - ϰ) → Y ≤ T ^ (-(1 / γ₀) - ϰ) →
        C * (T ^ ((1 / 2 : ℝ) - ϰ ^ 2) * ξ ^ 3
            + T ^ (-ϰ ^ 2) * ξ * (h + T ^ (1 / 2 : ℝ) * R + T ^ (1 / 2 : ℝ) * Y)
            + T ^ ((1 / 2 : ℝ) - ϰ ^ 2) * R * (h + T ^ (1 / 2 : ℝ) * R)
            + T ^ ((1 / 2 : ℝ) - ϰ ^ 2) * (ξ + T ^ (1 / 2 : ℝ) * R) *
                (h + ξ + T ^ (1 / 2 : ℝ) * R) ^ 2
            + T ^ ((1 / 2 : ℝ) - ϰ ^ 2) * (h + ξ + T ^ (1 / 2 : ℝ) * R)
            + T ^ ((1 / 2 : ℝ) - ϰ ^ 2) * ξ ^ 2 * (h + T ^ (1 / 2 : ℝ) * R)) ≤
          T ^ (-(1 / γ₀) - ϰ) := by
  let g : ℝ := 1 / γ₀
  have hγ : 0 < γ₀ := by linarith
  have hg : 0 < g := div_pos zero_lt_one hγ
  have hg_lt : g < 1 / 2 := by
    dsimp only [g]
    apply (div_lt_iff₀ hγ).2
    linarith
  have hinterval : (0 : ℝ) < min (1 / 4) (min g ((1 / 2 - g) / 2)) := by
    exact lt_min (by norm_num) (lt_min hg (by linarith))
  filter_upwards [Ioo_mem_nhdsGT hinterval] with ϰ hϰ
  have hϰpos : 0 < ϰ := hϰ.1
  have hϰbounds : ϰ < (1 / 4 : ℝ) ∧ ϰ < g ∧ ϰ < (1 / 2 - g) / 2 := by
    simpa only [lt_min_iff] using hϰ.2
  let s := ϰ ^ 2
  let a : ℝ := 1 / 2 - s
  let b := -g - ϰ
  -- The ball radius has exponent b, and all six terms gain at least δ.
  let δ : ℝ := ϰ / 2
  let e := b + δ
  have hδ : 0 < δ := half_pos hϰpos
  have hs : 0 ≤ s := sq_nonneg _
  have hs_le : s ≤ ϰ / 4 := by
    calc
      s = ϰ * ϰ := pow_two _
      _ ≤ ϰ * (1 / 4) := mul_le_mul_of_nonneg_left hϰbounds.1.le hϰpos.le
      _ = ϰ / 4 := by ring
  have hs_g : s ≤ g := by linarith only [hs_le, hϰbounds.2.1, hϰpos]
  have hgap : 2 * ϰ < 1 / 2 - g := by linarith only [hϰbounds.2.2]
  intro C
  let c := max C 1
  have hCc : C ≤ c := le_max_left _ _
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  let K : ℝ := c * (1 + (3 + c) + c * (2 + c) + (1 + c) * (3 + c) ^ 2 + (3 + c) + (2 + c))
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨min 1 (K⁻¹ ^ δ⁻¹), lt_min zero_lt_one (by positivity), ?_⟩
  intro T hT hT₀ ξ h R Y hξ₀ hh₀ hR₀ hY₀ hξ hh hR hY
  have hT_le_one : T ≤ 1 := hT₀.trans (min_le_left _ _)
  have hpow_nonneg (p : ℝ) : 0 ≤ T ^ p := Real.rpow_nonneg hT.le _
  have hpow {p q : ℝ} (hpq : q ≤ p) : T ^ p ≤ T ^ q :=
    Real.rpow_le_rpow_of_exponent_ge hT hT_le_one hpq
  have hTδ : T ^ δ ≤ K⁻¹ :=
    (Real.rpow_le_rpow hT.le (hT₀.trans (min_le_right _ _)) hδ.le).trans_eq
      (Real.rpow_inv_rpow (inv_nonneg.mpr hK.le) hδ.ne')
  have hsmall : K * T ^ δ ≤ 1 := by
    simpa only [mul_inv_cancel₀ hK.ne'] using mul_le_mul_of_nonneg_left hTδ hK.le
  have hR_c : R ≤ c * T ^ b :=
    hR.trans (mul_le_mul_of_nonneg_right hCc (hpow_nonneg b))
  -- The time-weighted terms are bounded, and ξ grows no faster than T^(-g).
  have hweighted : T ^ ((1 / 2 : ℝ) + b) ≤ 1 := by
    calc
      _ ≤ T ^ (0 : ℝ) := hpow (by dsimp only [b]; linarith only [hgap, hϰpos])
      _ = 1 := Real.rpow_zero T
  have hweightedR : T ^ (1 / 2 : ℝ) * R ≤ c := by
    calc
      _ ≤ T ^ (1 / 2 : ℝ) * (c * T ^ b) := mul_le_mul_of_nonneg_left hR_c (hpow_nonneg _)
      _ = c * T ^ ((1 / 2 : ℝ) + b) := by rw [Real.rpow_add hT]; ring
      _ ≤ c := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hweighted hc.le
  have hweightedY : T ^ (1 / 2 : ℝ) * Y ≤ 1 := by
    rw [Real.rpow_add hT] at hweighted
    exact (mul_le_mul_of_nonneg_left hY (hpow_nonneg _)).trans hweighted
  have hone (p : ℝ) (hp : 0 ≤ p) : 1 ≤ T ^ (-p) := by
    rw [← Real.rpow_zero T]
    exact hpow (neg_nonpos.mpr hp)
  have hξ_g : ξ ≤ T ^ (-g) := hξ.trans (hpow (neg_le_neg hs_g))
  have hweightedR_g : T ^ (1 / 2 : ℝ) * R ≤ c * T ^ (-g) :=
    hweightedR.trans (le_mul_of_one_le_right hc.le (hone g hg.le))
  have hweightedY_g : T ^ (1 / 2 : ℝ) * Y ≤ T ^ (-g) := hweightedY.trans (hone g hg.le)
  have hhR : h + T ^ (1 / 2 : ℝ) * R ≤ (2 + c) * T ^ (-g) := by
    rw [add_mul]
    exact add_le_add hh hweightedR_g
  have hhRY : h + T ^ (1 / 2 : ℝ) * R + T ^ (1 / 2 : ℝ) * Y ≤ (3 + c) * T ^ (-g) := by
    calc
      _ ≤ (2 + c) * T ^ (-g) + T ^ (-g) := add_le_add hhR hweightedY_g
      _ = _ := by ring
  have hξR : ξ + T ^ (1 / 2 : ℝ) * R ≤ (1 + c) * T ^ (-s) := by
    rw [add_mul, one_mul]
    exact add_le_add hξ (hweightedR.trans (le_mul_of_one_le_right hc.le (hone s hs)))
  have hhξR : h + ξ + T ^ (1 / 2 : ℝ) * R ≤ (3 + c) * T ^ (-g) := by
    calc
      _ = h + T ^ (1 / 2 : ℝ) * R + ξ := add_right_comm _ _ _
      _ ≤ (2 + c) * T ^ (-g) + T ^ (-g) := add_le_add hhR hξ_g
      _ = _ := by ring
  have h₁ : T ^ a * ξ ^ 3 ≤ T ^ e := by
    calc
      _ ≤ T ^ a * (T ^ (-s)) ^ 3 := by gcongr
      _ = T ^ (a + -s + -s + -s) := by simp only [Real.rpow_add hT]; ring
      _ ≤ _ := hpow (by dsimp only [a, e, b, δ]; linarith only [hg, hs_le, hgap])
  have h₂ : T ^ (-s) * ξ * (h + T ^ (1 / 2 : ℝ) * R + T ^ (1 / 2 : ℝ) * Y) ≤
      (3 + c) * T ^ e := by
    calc
      _ ≤ T ^ (-s) * T ^ (-s) * ((3 + c) * T ^ (-g)) := by gcongr
      _ = (3 + c) * T ^ (-s + -s + -g) := by simp only [Real.rpow_add hT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hpow (by dsimp only [e, b, δ]; linarith only [hs_le])) (by positivity)
  have h₃ : T ^ a * R * (h + T ^ (1 / 2 : ℝ) * R) ≤ c * (2 + c) * T ^ e := by
    calc
      _ ≤ T ^ a * (c * T ^ b) * ((2 + c) * T ^ (-g)) := by gcongr
      _ = c * (2 + c) * T ^ (a + b + -g) := by simp only [Real.rpow_add hT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hpow (by dsimp only [a, e, δ]; linarith only [hs_le, hgap, hϰpos])) (by positivity)
  have h₄ : T ^ a * (ξ + T ^ (1 / 2 : ℝ) * R) * (h + ξ + T ^ (1 / 2 : ℝ) * R) ^ 2 ≤
      (1 + c) * (3 + c) ^ 2 * T ^ e := by
    calc
      _ ≤ T ^ a * ((1 + c) * T ^ (-s)) * (((3 + c) * T ^ (-g)) ^ 2) := by gcongr
      _ = (1 + c) * (3 + c) ^ 2 * T ^ (a + -s + -g + -g) := by
        simp only [Real.rpow_add hT]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hpow (by dsimp only [a, e, b, δ]; linarith only [hs_le, hg_lt])) (by positivity)
  have h₅ : T ^ a * (h + ξ + T ^ (1 / 2 : ℝ) * R) ≤ (3 + c) * T ^ e := by
    calc
      _ ≤ T ^ a * ((3 + c) * T ^ (-g)) := by gcongr
      _ = (3 + c) * T ^ (a + -g) := by simp only [Real.rpow_add hT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hpow (by dsimp only [a, e, b, δ]; linarith only [hs_le, hϰpos])) (by positivity)
  have h₆ : T ^ a * ξ ^ 2 * (h + T ^ (1 / 2 : ℝ) * R) ≤ (2 + c) * T ^ e := by
    calc
      _ ≤ T ^ a * (T ^ (-s)) ^ 2 * ((2 + c) * T ^ (-g)) := by gcongr
      _ = (2 + c) * T ^ (a + -s + -s + -g) := by simp only [Real.rpow_add hT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hpow (by dsimp only [a, e, b, δ]; linarith only [hs_le, hϰbounds.1])) (by positivity)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆
  calc
    _ ≤ c * (T ^ e + (3 + c) * T ^ e + c * (2 + c) * T ^ e + (1 + c) * (3 + c) ^ 2 * T ^ e
          + (3 + c) * T ^ e + (2 + c) * T ^ e) :=
      (mul_le_mul_of_nonneg_right hCc (by positivity)).trans
        (mul_le_mul_of_nonneg_left hsum hc.le)
    _ = T ^ b * (K * T ^ δ) := by
      rw [show T ^ e = T ^ b * T ^ δ from Real.rpow_add hT _ _]
      dsimp only [K]
      ring
    _ ≤ T ^ b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall (hpow_nonneg b)

open scoped BigOperators

/-- Internal (L10660–10663, proof of `local:eq-main-R-estimate`): for `λ < 1`,
`∑_{N ≥ N_lo} N^{-(1-λ)} ≲ T^{(1-λ)/2}` uniformly in `0 < T` (with N_lo as in
`local:eq-N-lo`): the dyadic tail `sum_dyadic_tail_rpow_neg_le` gives `≲ N_lo^{-(1-λ)}`, and
`rpow_neg_le_of_isGreatest_lowScale_le` (at `N = N_lo`) gives
`N_lo^{-(1-λ)} ≤ (128T)^{(1-λ)/2} = 128^{(1-λ)/2} T^{(1-λ)/2}`. -/
theorem sum_dyadic_ge_lowScale_rpow_le {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ Nlo : ℝ,
      IsGreatest
        {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))}
        Nlo →
      ∀ L : ℕ,
        (∑ j ∈ (Finset.range L).filter (fun j => Nlo ≤ (2 : ℝ) ^ j),
          ((2 : ℝ) ^ j) ^ (-(1 - lam))) ≤ C * T ^ ((1 - lam) / 2) := by
  have hb : 0 < 1 - lam := sub_pos.mpr hlam
  obtain ⟨Ctail, hCtail, htail⟩ := sum_dyadic_tail_rpow_neg_le hb
  refine ⟨Ctail * (128 : ℝ) ^ ((1 - lam) / 2), mul_pos hCtail (by positivity), ?_⟩
  intro T hT Nlo hNlo L
  have hNlo_pos : 0 < Nlo := by
    obtain ⟨j, rfl⟩ := hNlo.1.1
    exact pow_pos (by norm_num) j
  calc
    _ ≤ Ctail * Nlo ^ (-(1 - lam)) := htail Nlo hNlo_pos L
    _ ≤ Ctail * (128 * T) ^ ((1 - lam) / 2) := by
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_of_isGreatest_lowScale_le hT hNlo hb.le le_rfl) hCtail.le
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le, mul_assoc]

end YangMillsGlobal
