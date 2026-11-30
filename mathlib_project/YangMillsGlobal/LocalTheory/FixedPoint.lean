/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.LocalTheory.SolutionNorms
public import YangMillsGlobal.LocalTheory.SolutionNormSeries

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct

/-!
# Exponent closure of the local self-map estimate

Internal helpers for #105, `Yang-Mills_Global.tex` L10610–10632 (`local:eq-main-self-map`), and
the contraction argument of §8.5: the abstract fixed point, the ball of `local:eq-ball`
(L10575–10588), the dyadic decomposition `local:eq-Duhamel-N` (L7896–7898), and the
reconstruction and limit steps of `local:eq-main-R-estimate` (L10647–10665).
These include absolute summability of reconstruction (L10659–10664, L10688–10696),
preservation of the norm bound under norm convergence (L10647–10665), and the
Cauchy estimate for cutoff fixed points (L10609–10610, L10696).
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

open scoped ENNReal NNReal
open MeasureTheory

/-! ## J8-F: the contraction argument and the ball of `local:eq-ball` -/

section AbstractContraction

/-- Internal (L10609–10610, "`Γ_ε` is a contraction" ⇒ fixed point; `local:prop-main#single-cutoff-
fixed-point`): the Banach fixed-point argument for an `ℝ≥0∞`-valued distance `d` that is
symmetric, satisfies the triangle inequality and is finite on `S`, with `S` sequentially complete
for `d`. Picard iteration from any point of `S`: `d(Γ^{n+1}x, Γ^n x) ≤ q^n d(Γx, x)`, a geometric
`ℝ≥0∞` series (`ENNReal.tsum_geometric`, `q < 1`), so the iterates are `d`-Cauchy; their limit `x`
is in `S`; `d(Γx, x) ≤ d(Γx, Γx_n) + d(Γx_n, x) ≤ q d(x, x_n) + d(x_{n+1}, x) → 0`. Uniqueness up to
`d = 0` among `d`-fixed points of `S`: `d(x, y) ≤ q d(x, y)` with `d(x, y) < ⊤`. The conclusion is
"up to `d = 0`" because the solution norms see only `(0, T]` and the blocks `N ≥ N_lo`
(`eq_zero_of_solNorm_eq_zero` turns it into equality there). -/
theorem exists_fixedPoint_of_contraction {X : Type*} (d : X → X → ℝ≥0∞) {S : Set X}
    (hS : S.Nonempty) (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hfin : ∀ x ∈ S, ∀ y ∈ S, d x y ≠ ⊤)
    (hcomplete : ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      Tendsto (fun p : ℕ × ℕ => d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0) →
      ∃ x ∈ S, Tendsto (fun n => d (u n) x) atTop (𝓝 0))
    (Γ : X → X) (hΓ : ∀ x ∈ S, Γ x ∈ S) {q : ℝ≥0} (hq : q < 1)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, d (Γ x) (Γ y) ≤ q * d x y) :
    ∃ x ∈ S, d (Γ x) x = 0 ∧ ∀ y ∈ S, d (Γ y) y = 0 → d x y = 0 := by
  obtain ⟨x₀, hx₀⟩ := hS
  let u : ℕ → X := fun n => Nat.rec x₀ (fun _ x => Γ x) n
  have hsucc (n : ℕ) : u (n + 1) = Γ (u n) := rfl
  have hu : ∀ n, u n ∈ S := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih => exact hΓ _ ih
  let r : ℝ≥0∞ := q
  let a := d (u 1) (u 0)
  have hr : r < 1 := ENNReal.coe_lt_one_iff.mpr hq
  have ha : a ≠ ⊤ := hfin _ (hu 1) _ (hu 0)
  have hstep : ∀ n : ℕ, d (u (n + 1)) (u n) ≤ r ^ n * a := by
    intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc
        d (u (n + 2)) (u (n + 1)) ≤ r * d (u (n + 1)) (u n) :=
          hcontr _ (hu (n + 1)) _ (hu n)
        _ ≤ r * (r ^ n * a) := mul_le_mul_right ih _
        _ = r ^ (n + 1) * a := by rw [pow_succ', mul_assoc]
  have hchain (n : ℕ) : ∀ k : ℕ,
      d (u (n + k + 1)) (u n) ≤ (r ^ n * a) * ∑ j ∈ Finset.range (k + 1), r ^ j := by
    intro k
    induction k with
    | zero => simpa using hstep n
    | succ k ih =>
      calc
        d (u (n + (k + 1) + 1)) (u n) ≤
            d (u (n + (k + 1) + 1)) (u (n + k + 1)) + d (u (n + k + 1)) (u n) :=
          htri _ _ _
        _ ≤ r ^ (n + k + 1) * a + (r ^ n * a) * ∑ j ∈ Finset.range (k + 1), r ^ j :=
          add_le_add (by simpa only [Nat.add_assoc] using hstep (n + k + 1)) ih
        _ = _ := by
          have hpow : r ^ (n + k + 1) = r ^ n * r ^ (k + 1) := by
            rw [Nat.add_assoc, pow_add]
          rw [hpow, Finset.sum_range_succ (fun j : ℕ => r ^ j) (k + 1), mul_add]
          ac_rfl
  let tail (n : ℕ) := (r ^ n * a) * (1 - r)⁻¹
  have htail (n k : ℕ) : d (u (n + k + 1)) (u n) ≤ tail n := by
    refine (hchain n k).trans (mul_le_mul_right ?_ _)
    rw [← ENNReal.tsum_geometric]
    exact sum_le_tsum (Finset.range (k + 1))
  have hinv : (1 - r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
    have hscaled := ENNReal.Tendsto.mul_const hpow (Or.inr ha)
    simpa only [tail, zero_mul] using
      ENNReal.Tendsto.mul_const hscaled (Or.inr hinv)
  have hcauchy : Tendsto (fun p : ℕ × ℕ => d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    have htwo : Tendsto (fun n => tail n + tail n) atTop (𝓝 0) := by
      simpa only [add_zero] using htail_lim.add htail_lim
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htwo ε hε
    -- Compare both iterates through u N, using only paths of positive length.
    have hlater (n : ℕ) (hn : N + 1 ≤ n) : d (u n) (u N) ≤ tail N := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      simpa only [Nat.add_right_comm N k 1] using htail N k
    refine eventually_prod_iff.mpr
      ⟨(N + 1 ≤ ·), eventually_ge_atTop _, (N + 1 ≤ ·), eventually_ge_atTop _, ?_⟩
    intro n hn m hm
    calc
      d (u n) (u m) ≤ d (u n) (u N) + d (u N) (u m) := htri _ _ _
      _ ≤ tail N + tail N := add_le_add (hlater n hn) (hsymm _ _ ▸ hlater m hm)
      _ ≤ ε := hN N le_rfl
  obtain ⟨x, hx, hlim⟩ := hcomplete u hu hcauchy
  have hfix : d (Γ x) x = 0 := by
    have hscaled : Tendsto (fun n => r * d (u n) x) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hlim (Or.inr (show r ≠ ⊤ from ENNReal.coe_ne_top))
    have hshift : Tendsto (fun n => d (u (n + 1)) x) atTop (𝓝 0) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hbound : Tendsto (fun n => r * d (u n) x + d (u (n + 1)) x) atTop (𝓝 0) := by
      simpa only [add_zero] using hscaled.add hshift
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hbound fun n => ?_) bot_le
    calc
      d (Γ x) x ≤ d (Γ x) (u (n + 1)) + d (u (n + 1)) x := htri _ _ _
      _ ≤ r * d (u n) x + d (u (n + 1)) x := by
        refine add_le_add ?_ le_rfl
        rw [hsucc, hsymm (u n) x]
        exact hcontr _ hx _ (hu n)
  refine ⟨x, hx, hfix, fun y hy hfix' => ?_⟩
  have hle : d x y ≤ r * d x y := by
    calc
      d x y ≤ d x (Γ x) + (d (Γ x) (Γ y) + d (Γ y) y) :=
        (htri x (Γ x) y).trans (add_le_add le_rfl (htri (Γ x) (Γ y) y))
      _ = d (Γ x) (Γ y) := by rw [hsymm x (Γ x), hfix, hfix', zero_add, add_zero]
      _ ≤ r * d x y := hcontr _ hx _ hy
  by_contra hne
  exact hle.not_gt ((ENNReal.mul_lt_mul_left hne (hfin _ hx _ hy) hr).trans_eq (one_mul _))

/-- Internal (L10610 with `local:prop-main#fixed-points`: "at fixed `T` a uniform contraction
`q < 1` allows the factor `(1−q)⁻¹` in comparing fixed points"; used for the dyadic Cauchy
property in `ε` and for the data dependence): if `Γ` is a `q`-contraction on `S`, `x ∈ S` is a
`d`-fixed point of `Γ` and `x' ∈ S` one of `Γ'`, then `d(x, x') ≤ (1 − q)⁻¹ d(Γx', Γ'x')`.
`d(x, x') ≤ d(x, Γx) + d(Γx, Γx') + d(Γx', Γ'x') + d(Γ'x', x')`, finiteness on `S`, then
`ENNReal.le_div_iff_mul_le`-type rearrangement. -/
theorem le_inv_one_sub_mul_of_fixedPoints {X : Type*} (d : X → X → ℝ≥0∞) {S : Set X}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hfin : ∀ x ∈ S, ∀ y ∈ S, d x y ≠ ⊤) (Γ Γ' : X → X) {q : ℝ≥0} (hq : q < 1)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, d (Γ x) (Γ y) ≤ q * d x y) {x x' : X} (hx : x ∈ S)
    (hx' : x' ∈ S) (hfix : d (Γ x) x = 0) (hfix' : d (Γ' x') x' = 0) :
    d x x' ≤ ((1 - q : ℝ≥0) : ℝ≥0∞)⁻¹ * d (Γ x') (Γ' x') := by
  have hle : d x x' ≤ d (Γ x') (Γ' x') + (q : ℝ≥0∞) * d x x' := by
    calc
      d x x' ≤ d x (Γ x) + (d (Γ x) (Γ x') + (d (Γ x') (Γ' x') + d (Γ' x') x')) :=
        (htri x (Γ x) x').trans (add_le_add le_rfl ((htri (Γ x) (Γ x') x').trans
          (add_le_add le_rfl (htri (Γ x') (Γ' x') x'))))
      _ = d (Γ x') (Γ' x') + d (Γ x) (Γ x') := by
        rw [hsymm x (Γ x), hfix, hfix', zero_add, add_zero, add_comm]
      _ ≤ _ := add_le_add le_rfl (hcontr x hx x' hx')
  have hpos : (0 : ℝ≥0∞) < ((1 - q : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (tsub_pos_of_lt hq)
  rw [mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.coe_ne_top),
    ENNReal.coe_sub, ENNReal.coe_one, mul_comm, ENNReal.sub_mul (fun _ _ => hfin x hx x' hx'),
    one_mul, tsub_le_iff_right]
  exact hle

/-- Internal, TeX L10609–10610 and L10696. Uniform two-cutoff defects on the common
ball imply that the fixed points are Cauchy. Use `le_inv_one_sub_mul_of_fixedPoints`
and continuity of multiplication by the finite inverse gap. -/
theorem tendsto_fixedPoints_dist_zero_of_uniform_defect {X : Type*} (d : X → X → ℝ≥0∞)
    {s : Set X} (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hfin : ∀ x ∈ s, ∀ y ∈ s, d x y ≠ ⊤)
    (Γ : ℕ → X → X) (u : ℕ → X) (hu : ∀ k, u k ∈ s)
    (hfix : ∀ k, d (Γ k (u k)) (u k) = 0) {q : ℝ≥0} (hq : q < 1)
    (hcontr : ∀ k, ∀ x ∈ s, ∀ y ∈ s, d (Γ k x) (Γ k y) ≤ q * d x y)
    (defect : ℕ × ℕ → ℝ≥0∞) (hdefect : ∀ p : ℕ × ℕ, ∀ x ∈ s,
      d (Γ p.1 x) (Γ p.2 x) ≤ defect p)
    (hlim : Tendsto defect (atTop ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
  let c : ℝ≥0∞ := ((1 - q : ℝ≥0) : ℝ≥0∞)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hq).ne')
  have hmajor : Tendsto (fun p => c * defect p) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := c) hlim (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ => bot_le) (fun p => ?_)
  exact (le_inv_one_sub_mul_of_fixedPoints d hsymm htri hfin (Γ p.1) (Γ p.2) hq
    (hcontr p.1) (hu p.1) (hu p.2) (hfix p.1) (hfix p.2)).trans
      (mul_le_mul_right (hdefect p (u p.2) (hu p.2)) c)

end AbstractContraction

section SeqNorm

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem weighted_enorm_le_solNorm {α η : ℝ} {φ : ℕ → ℝ → Torus2 → E}
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    (x : Torus2) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ α) * (ENNReal.ofReal (t ^ (-η / 2)) * ‖φ j t x‖ₑ) ≤
      solNorm act B T α η φ := by
  have hw : ([] : List (Option (Fin 2))) ∈ spaceTimeWords (0 : Fin 11) := by
    simp [spaceTimeWords]
  have hpoint : ENNReal.ofReal (t ^ (-η / 2)) * ‖φ j t x‖ₑ ≤
      weightedWordSup act B T η (φ j) [] := by
    unfold weightedWordSup
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl))
  have hblock : ENNReal.ofReal (((2 : ℝ) ^ j) ^ α) * weightedWordSup act B T η (φ j) [] ≤
      solBlockNorm act B T α η ((2 : ℝ) ^ j) (φ j) := by
    simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using
      weightedWordSup_le_solBlockNorm (act := act) (B := B) (T := T) α η ((2 : ℝ) ^ j) (φ j) 0 hw
  exact (mul_le_mul_right hpoint _).trans (hblock.trans ((solNorm_le_iff α η φ).mp le_rfl j hj))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal (separation for `exists_fixedPoint_of_contraction`): a family with `S^{α,η}`-norm `0`
vanishes at every admissible block on `(0, T]`. The `m = 0` term of `solBlockNorm` is
`(2^j)^α · sup_{t,x} t^{−η/2} ‖φ_j‖ₑ = 0` with positive weights (`weightedWordSup_le_solBlockNorm`
at the empty word, `Real.rpow_pos_of_pos`). -/
theorem eq_zero_of_solNorm_eq_zero {α η : ℝ} {φ : ℕ → ℝ → Torus2 → E}
    (h : solNorm act B T α η φ = 0) {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
    ∀ t ∈ Ioc (0 : ℝ) T, φ j t = 0 := by
  intro t ht
  funext x
  change φ j t x = 0
  have hspace : ENNReal.ofReal (((2 : ℝ) ^ j) ^ α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) α)).ne'
  have htime : ENNReal.ofReal (t ^ (-η / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht.1 _)).ne'
  simpa only [h, nonpos_iff_eq_zero, mul_eq_zero, hspace, htime, false_or, enorm_eq_zero] using
    weighted_enorm_le_solNorm (act := act) (B := B) (α := α) (η := η) (φ := φ) hj ht x

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal (`local:eq-main-R-estimate#uniform-reconstruction`, L10659–10664): for `λ < 1`,
`sup_{(0,T]×𝕋²} ‖∑_{N ≥ N_lo} R_N‖ ≲ T^{(1−λ)/2} ‖R_⋆‖_{S^{1−λ,0}}`, uniformly in `0 < T ≤ 1/128`,
the action and the background, with the junk `tsum` value `0` also covered. Pointwise
`‖∑' R_j‖ₑ ≤ ∑' ‖R_j‖ₑ` (`enorm_tsum_le_tsum_enorm`), the `m = 0` term
`(2^j)^{1−λ} ‖R_j‖_∞ ≤ ‖R_j‖_{S_{2^j}^{1−λ,0}}`, then
`∑_{2^j ≥ N_lo} (2^j)^{−(1−λ)} ≤ C T^{(1−λ)/2}` (`sum_dyadic_ge_lowScale_rpow_le`, finite partial
sums, `ENNReal.tsum_le_of_sum_range_le`-type passage). -/
theorem iSup_enorm_tsum_le_rpow_mul_solNorm {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
      (φ : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 →
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, φ j t x‖ₑ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lam) / 2)) *
          solNorm act B T (1 - lam) 0 φ := by
  classical
  obtain ⟨C, hC, hdyadic⟩ := sum_dyadic_ge_lowScale_rpow_le hlam
  refine ⟨C, fun act B T φ hT hT' => ?_⟩
  let J : Set ℕ := {j | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let weight (j : ℕ) := ((2 : ℝ) ^ j) ^ (-(1 - lam))
  have hseries : (∑' j : J, ENNReal.ofReal (weight j)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lam) / 2)) := by
    rw [tsum_subtype J (fun j => ENNReal.ofReal (weight j))]
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    simp only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter]
    rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_sum_of_nonneg]
    · exact ENNReal.ofReal_le_ofReal (hdyadic T hT _ (isGreatest_lowDyadicScale hT hT') L)
    · intro j _
      exact Real.rpow_nonneg (by positivity) _
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  have hpoint (j : J) : ‖φ j t x‖ₑ ≤ ENNReal.ofReal (weight j) *
      solNorm act B T (1 - lam) 0 φ := by
    have hbase : 0 < (2 : ℝ) ^ (j : ℕ) := by positivity
    have hpower := Real.rpow_pos_of_pos hbase (1 - lam)
    have hscaled : ENNReal.ofReal (((2 : ℝ) ^ (j : ℕ)) ^ (1 - lam)) * ‖φ j t x‖ₑ ≤
        solNorm act B T (1 - lam) 0 φ := by
      simpa only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
        weighted_enorm_le_solNorm (act := act) (B := B) (α := 1 - lam) (η := 0)
          (φ := φ) j.property ht x
    rw [show weight j = (((2 : ℝ) ^ (j : ℕ)) ^ (1 - lam))⁻¹ from Real.rpow_neg hbase.le _,
      ENNReal.ofReal_inv_of_pos hpower, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpower).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hscaled)
  calc
    ‖∑' j : J, φ j t x‖ₑ ≤ ∑' j : J, ‖φ j t x‖ₑ := enorm_tsum_le_tsum_enorm
    _ ≤ ∑' j : J, ENNReal.ofReal (weight j) * solNorm act B T (1 - lam) 0 φ := tsum_le_tsum hpoint
    _ = (∑' j : J, ENNReal.ofReal (weight j)) * solNorm act B T (1 - lam) 0 φ :=
      ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left hseries _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal, TeX L10659–10664 and L10688–10696. The finite sequence norm gives
absolute pointwise summability of the reconstruction. Use `weightedWordSup_le_solBlockNorm`,
`solNorm_le_iff` and `sum_dyadic_ge_lowScale_rpow_le`. -/
theorem summable_norm_reconstruction_of_solNorm_ne_top
    {lam : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (hlam : lam < 1)
    (φ : ℕ → ℝ → Torus2 → E) (hφ : solNorm act B T (1 - lam) 0 φ ≠ ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    Summable fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖φ j t x‖ := by
  classical
  let J : Set ℕ := {j | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let weight (j : ℕ) := ((2 : ℝ) ^ j) ^ (-(1 - lam))
  have hweight : Summable fun j : J => weight j := by
    obtain ⟨C, _, hdyadic⟩ := sum_dyadic_ge_lowScale_rpow_le hlam
    apply (summable_subtype_iff_indicator (s := J) (f := weight)).2
    refine summable_of_sum_range_le (c := C * T ^ ((1 - lam) / 2))
      (fun j => indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) j) fun L => ?_
    simpa only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter, weight] using
      hdyadic T hT _ (isGreatest_lowDyadicScale hT hT') L
  refine Summable.of_nonneg_of_le (fun j : J => norm_nonneg _) ?_
    (hweight.mul_right (solNorm act B T (1 - lam) 0 φ).toReal)
  intro j
  have hbase : 0 < (2 : ℝ) ^ (j : ℕ) := by positivity
  have hpow := Real.rpow_pos_of_pos hbase (1 - lam)
  have hscaled : ENNReal.ofReal (((2 : ℝ) ^ (j : ℕ)) ^ (1 - lam)) * ‖φ j t x‖ₑ ≤
      solNorm act B T (1 - lam) 0 φ := by
    simpa only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      weighted_enorm_le_solNorm (α := 1 - lam) (η := 0) (act := act) (B := B)
        (φ := φ) j.property ht x
  change ‖φ j t x‖ ≤ weight j * (solNorm act B T (1 - lam) 0 φ).toReal
  rw [show weight j = (((2 : ℝ) ^ (j : ℕ)) ^ (1 - lam))⁻¹ from Real.rpow_neg hbase.le _,
    mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpow]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow.le, toReal_enorm, mul_comm] using
    ENNReal.toReal_mono hφ hscaled

end SeqNorm

section DuhamelSupportFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Internal (`local:eq-Duhamel-N`, L7896–7898): for `0 < T ≤ 1/128` and `t ∈ (0, T]`, the full
Duhamel integral is the sum of the blocks over the admissible scales `N = 2^j ≥ N_lo`
(`hasSum_dyadicDuhamel_lag` of block D, whose terms with `2^j < N_lo` vanish by
`dyadicCutoffN_eq_zero_of_lt_lowDyadicScale`; `hasSum_subtype_iff_of_support_subset`). -/
theorem hasSum_dyadicDuhamel_ge_lowDyadicScale (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {Ψ : ℝ → Torus2 → E} {T t : ℝ} (hT : 0 < T)
    (hT1 : T ≤ 1 / 128) (ht : t ∈ Ioc (0 : ℝ) T) {x : Torus2}
    (hint : IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (Ψ z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
        dyadicDuhamel K χ ((2 : ℝ) ^ (j : ℕ)) Ψ t x)
      (∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), K z.1 z.2 t x (Ψ z.1 z.2)) := by
  have hsum := (hasSum_dyadicDuhamel_lag K hχ (ht.2.trans (hT1.trans (by norm_num))) hint).2
  have hsupport : Function.support (fun j : ℕ => dyadicDuhamel K χ ((2 : ℝ) ^ j) Ψ t x) ⊆
      {j : ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ j} := by
    intro j hj
    change lowDyadicScale T ≤ (2 : ℝ) ^ j
    by_contra! hj'
    apply (Function.mem_support.mp hj)
    unfold dyadicDuhamel
    calc
      _ = ∫ _ in Ioo 0 t ×ˢ (univ : Set Torus2), (0 : E) := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
        have hlag : t - z.1 ≤ T := (sub_le_self _ hz.1.1.le).trans ht.2
        simp [dyadicKernel, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT1 hlag hj']
      _ = 0 := integral_zero _ _
  exact (hasSum_subtype_iff_of_support_subset hsupport).2 hsum

end DuhamelSupportFixedPoint

section Ball

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

omit [Fintype ι] in
/-- Internal (`local:eq-ball`, L10575–10588; completeness and closedness for the contraction,
DEPGRAPH SOURCE_GAP of `local:prop-main#single-cutoff-fixed-point`): for a finite family of
components (the five unknowns `X^w, X^b, Φ_X, Y, Φ_Y` with their actions and exponents
`(1−ϱ₁, 0)`, `(1+ϱ₂, −λ)`), a sequence in the supported ball — every component norm
`≤ R < ⊤` and every block `N = 2^j` vanishing at the times `t ∈ (0, T]` with `t ≤ c/N²` — that is
Cauchy for `max_i ‖u_i − v_i‖_{S^{α_i,η_i}}` converges in that distance to a point of the same
ball. Blockwise `exists_tendsto_solBlockNorm_sub` (block D, `M = 2^j > 0`) for the admissible
blocks (the zero field for the others), uniformity in `j` from the supremum, the bound `≤ R` by
`solBlockNorm_le_liminf` (lower semicontinuity), the support by pointwise limits on `(0, T]`.
`hB` as in block D (`IsYMFlowOn.exists_bound`). -/
theorem exists_tendsto_of_cauchy_solNormBall (act : ∀ i, 𝔤 →ₗ[ℝ] E i →ₗ[ℝ] E i)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (α η : ι → ℝ) {R : ℝ≥0} {c : ℝ}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    {u : ℕ → ∀ i, ℕ → ℝ → Torus2 → E i}
    (hR : ∀ n i, solNorm (act i) B T (α i) (η i) (u n i) ≤ R)
    (hsupp : ∀ n i j, ∀ t ∈ Ioc (0 : ℝ) T, t ≤ c / ((2 : ℝ) ^ j) ^ 2 → u n i j t = 0)
    (hcau : Tendsto (fun p : ℕ × ℕ => ⨆ i, solNorm (act i) B T (α i) (η i) (u p.1 i - u p.2 i))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ v : ∀ i, ℕ → ℝ → Torus2 → E i,
      (∀ i, solNorm (act i) B T (α i) (η i) (v i) ≤ R) ∧
      (∀ i j, ∀ t ∈ Ioc (0 : ℝ) T, t ≤ c / ((2 : ℝ) ^ j) ^ 2 → v i j t = 0) ∧
      Tendsto (fun n => ⨆ i, solNorm (act i) B T (α i) (η i) (u n i - v i)) atTop (𝓝 0) := by
  classical
  let J := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let blockNorm (i : ι) (j : J) := solBlockNorm (act i) B T (α i) (η i) ((2 : ℝ) ^ (j : ℕ))
  have hblock_le (i : ι) (j : J) (φ : ℕ → ℝ → Torus2 → E i) :
      blockNorm i j (φ j) ≤ solNorm (act i) B T (α i) (η i) φ :=
    (solNorm_le_iff (α i) (η i) φ).1 le_rfl j j.property
  have hblockR (i : ι) (j : J) (n : ℕ) : blockNorm i j (u n i j) ≤ R :=
    (hblock_le i j _).trans (hR n i)
  have hclass (i : ι) (j : J) (n : ℕ) : IsParabolicC10On (act i) B T (u n i j) :=
    isParabolicC10On_of_solBlockNorm_ne_top ((hblockR i j n).trans_lt ENNReal.coe_lt_top).ne
  have hpair_le (i : ι) (j : J) (p : ℕ × ℕ) :
      blockNorm i j (u p.1 i j - u p.2 i j) ≤
        ⨆ k, solNorm (act k) B T (α k) (η k) (u p.1 k - u p.2 k) :=
    (hblock_le i j (u p.1 i - u p.2 i)).trans
      (le_iSup (fun k => solNorm (act k) B T (α k) (η k) (u p.1 k - u p.2 k)) i)
  have hblockCauchy (i : ι) (j : J) :
      Tendsto (fun p : ℕ × ℕ => blockNorm i j (u p.1 i j - u p.2 i j))
        (atTop ×ˢ atTop) (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (ENNReal.tendsto_nhds_zero.1 hcau ε hε).mono fun p hp => (hpair_le i j p).trans hp
  have hM (j : J) : 0 < (2 : ℝ) ^ (j : ℕ) := pow_pos (by norm_num) _
  have hlimit (i : ι) (j : J) : ∃ ψ : ℝ → Torus2 → E i,
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => u n i j t x) atTop (𝓝 (ψ t x)) := by
    obtain ⟨ψ, _, hpoint, _⟩ :=
      exists_tendsto_solBlockNorm_sub (hM j) hB (hclass i j) (hblockCauchy i j)
    exact ⟨ψ, hpoint⟩
  choose vBlock hpoint using hlimit
  let v (i : ι) (j : ℕ) :=
    if hj : lowDyadicScale T ≤ (2 : ℝ) ^ j then vBlock i ⟨j, hj⟩ else 0
  have hwords (i : ι) (j : J) (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10)
      (a : ℝ) (ha : 0 < a) :
      UniformCauchySeqOn
        (fun n => Function.uncurry (spaceTimeDerivativeWord (act i) B T (u n i j) w))
        atTop (Icc a T ×ˢ univ) :=
    uniformCauchySeqOn_spaceTimeDerivativeWord_of_solBlockNorm (hM j) (hclass i j)
      (hblockCauchy i j) hw ha
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    refine (solNorm_le_iff (α i) (η i) _).2 fun j hj => ?_
    let k : J := ⟨j, hj⟩
    have hle : blockNorm i k (vBlock i k) ≤ R :=
      (solBlockNorm_le_liminf (α i) (η i) _ hB (hclass i k) (hpoint i k) (hwords i k)).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall (hblockR i k)))
    simpa only [v, dite_eq_left hj] using hle
  · intro i j t ht htc
    by_cases hj : lowDyadicScale T ≤ (2 : ℝ) ^ j
    · simp only [v, dite_eq_left hj]
      funext x
      have hzero : Tendsto (fun n => u n i j t x) atTop (𝓝 (0 : E i)) := by
        simpa only [hsupp _ i j t ht htc, Pi.zero_apply] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E i)) atTop (𝓝 0))
      exact tendsto_nhds_unique (hpoint i ⟨j, hj⟩ t ht x) hzero
    · simp only [v, dite_eq_right hj, Pi.zero_apply]
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε' := ENNReal.tendsto_nhds_zero.1 hcau ε hε
    rw [prod_atTop_atTop_eq, eventually_atTop] at hε'
    obtain ⟨⟨N, M⟩, hNM⟩ := hε'
    refine (eventually_ge_atTop N).mono fun n hn => iSup_le fun i => ?_
    refine (solNorm_le_iff (α i) (η i) _).2 fun j hj => ?_
    let k : J := ⟨j, hj⟩
    have hdiffWords (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10)
        (a : ℝ) (ha : 0 < a) :
        UniformCauchySeqOn
          (fun m => Function.uncurry (spaceTimeDerivativeWord (act i) B T (u n i k - u m i k) w))
          atTop (Icc a T ×ˢ univ) := by
      have hconst : UniformCauchySeqOn
          (fun _ : ℕ => Function.uncurry (spaceTimeDerivativeWord (act i) B T (u n i k) w))
          atTop (Icc a T ×ˢ univ) := by
        intro U hU
        exact Eventually.of_forall fun _ z _ => refl_mem_uniformity hU
      have hsub := hconst.sub (hwords i k w hw a ha)
      intro U hU
      filter_upwards [hsub U hU] with p hp z hz
      have ht : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hz.1.1, hz.1.2⟩
      simpa only [Function.uncurry, spaceTimeDerivativeWord_sub (hclass i k n)
        (hclass i k p.1) hw z.1 ht, spaceTimeDerivativeWord_sub (hclass i k n)
        (hclass i k p.2) hw z.1 ht, Pi.sub_apply] using hp z hz
    have hle : blockNorm i k (u n i k - vBlock i k) ≤ ε :=
      (solBlockNorm_le_liminf (α i) (η i) _ hB (fun m => (hclass i k n).sub (hclass i k m))
        (fun t ht x => tendsto_const_nhds.sub (hpoint i k t ht x)) hdiffWords).trans
        (liminf_le_of_frequently_le' ((eventually_ge_atTop M).mono fun m hm =>
          (hpair_le i k (n, m)).trans (hNM (n, m) ⟨hn, hm⟩)).frequently)
    simpa only [Pi.sub_apply, v, dite_eq_left hj] using hle

end Ball

section SeqNormLimit

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

/-- Internal (`local:eq-main-R-estimate#limit-preservation`, L10665 "by taking the limit
`ε → 0`"): a bound `‖φ_n‖_{S^{α,η}} ≤ C` along a filter passes to the blockwise limit `ψ` when every
admissible block is in the class, converges pointwise on `(0, T]` and has uniformly Cauchy words
on every `[a, T] × 𝕋²` (`solBlockNorm_le_liminf` of block D at each block, `liminf` of an
eventually bounded sequence, `solNorm_le_iff`). -/
theorem solNorm_le_of_tendsto {κι : Type*} {l : Filter κι} [l.NeBot] (α η : ℝ)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    {φ : κι → ℕ → ℝ → Torus2 → E} {ψ : ℕ → ℝ → Torus2 → E} {C : ℝ≥0∞}
    (hbound : ∀ᶠ n in l, solNorm act B T α η (φ n) ≤ C)
    (hφ : ∀ n j, lowDyadicScale T ≤ (2 : ℝ) ^ j → IsParabolicC10On act B T (φ n j))
    (hlim : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Tendsto (fun n => φ n j t x) l (𝓝 (ψ j t x)))
    (hc : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ w : List (Option (Fin 2)),
      parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
        UniformCauchySeqOn
          (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n j) w)) l
          (Icc a T ×ˢ univ)) :
    solNorm act B T α η ψ ≤ C := by
  refine (solNorm_le_iff α η ψ).2 fun j hj => ?_
  refine (solBlockNorm_le_liminf α η ((2 : ℝ) ^ j) hB
    (fun n => hφ n j hj) (hlim j hj) (hc j hj)).trans ?_
  exact liminf_le_of_frequently_le'
    (hbound.mono fun n hn => (solNorm_le_iff α η (φ n)).1 hn j hj).frequently

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal, TeX L10647–10665. Pass an eventual uniform sequence bound to a
limit in that norm. Use `solNorm_add_le` and order-closedness in `ℝ≥0∞`. -/
theorem solNorm_le_of_solNorm_sub_tendsto_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    (α η : ℝ) {u : ι → ℕ → ℝ → Torus2 → E} {v : ℕ → ℝ → Torus2 → E} {R : ℝ≥0∞}
    (hR : ∀ᶠ i in l, solNorm act B T α η (u i) ≤ R)
    (hlim : Tendsto (fun i => solNorm act B T α η (v - u i)) l (𝓝 0)) :
    solNorm act B T α η v ≤ R := by
  have h := hlim.add (tendsto_const_nhds (x := R))
  rw [zero_add] at h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  filter_upwards [hR] with i hi
  calc
    solNorm act B T α η v ≤ solNorm act B T α η (v - u i) + solNorm act B T α η (u i) := by
      simpa only [sub_add_cancel] using
        (solNorm_add_le (act := act) (B := B) (T := T) α η (v - u i) (u i))
    _ ≤ _ := add_le_add le_rfl hi

end SeqNormLimit

end YangMillsGlobal
