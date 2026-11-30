/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Rat.Denumerable

/-! # The function `H_m(x) = (x^β + β m)^{1/β}` (Step 2 of the Z-lemma)

Deterministic content of Step 2 of the proof of Lemma `prelim:lem-Z-supermartingale-bound`
(`Yang-Mills_Global.tex`, L3691–3695, L3715–3721, L3752–3755). For `0 < β ≤ 1` and `m : ℕ` the
function `H_m(x) = (x^β + β m)^{1/β}` on `[0, ∞]`

* reduces to the identity for `m = 0` (`zH_zero`);
* is monotone (`zH_monotone`);
* is an infimum of countably many affine functions `a i + b i * x` with `a i, b i ∈ [0, ∞]`
  (`zH_eq_iInf_affine`), which encodes its concavity in a form suitable for conditional Jensen;
* satisfies `H_{m+1}(z^p - z^{p - β p}) ≤ H_m(z^p)` for `z ≥ 1` (`zH_succ_ofReal_le`);
* satisfies `z^r (β m)^{(p-r)/(β p)} ≤ H_m(z^p)` for `0 < r < p` (`zH_ofReal_rpow_ge`).

Internal helper; not a source-facing statement.

The affine representation uses the tangent lines at positive rational points: for `t > 0`,
`c = β m` and `y ≥ 0`, the two-term Hölder inequality gives
`(y^β + c)^{1/β} ≤ (t^β + c)^{(1-β)/β} (c + t^{β-1} y)`, with equality at `y = t`. -/

public section

namespace YangMillsGlobal

open scoped ENNReal
open Filter Topology

/-- `H_m(x) = (x^β + β m)^{1/β}` on `[0, ∞]` (source L3691–3693). -/
noncomputable def zH (β : ℝ) (m : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  (x ^ β + ENNReal.ofReal (β * m)) ^ (1 / β)

/-- On finite arguments, `zH` is the real formula. -/
theorem zH_ofReal {β : ℝ} (hβ : 0 < β) (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    zH β m (ENNReal.ofReal y) = ENNReal.ofReal ((y ^ β + β * m) ^ (1 / β)) := by
  unfold zH
  rw [ENNReal.ofReal_rpow_of_nonneg hy hβ.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

theorem zH_zero {β : ℝ} (hβ : 0 < β) (x : ℝ≥0∞) : zH β 0 x = x := by
  unfold zH
  rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, add_zero, one_div,
    ENNReal.rpow_rpow_inv hβ.ne']

theorem zH_monotone {β : ℝ} (hβ : 0 < β) (m : ℕ) : Monotone (zH β m) := by
  intro x y h
  unfold zH
  exact ENNReal.rpow_le_rpow (add_le_add_left (ENNReal.rpow_le_rpow h hβ.le) _)
    (by positivity)

/-- Two-term Hölder inequality: for `0 < β ≤ 1`, nonnegative `aᵢ, bᵢ` and `b₁ + b₂ > 0`,
`a₁^β b₁^{1-β} + a₂^β b₂^{1-β} ≤ (a₁ + a₂)^β (b₁ + b₂)^{1-β}`. -/
theorem zH_holder_two {β a₁ a₂ b₁ b₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hT : 0 < b₁ + b₂) :
    a₁ ^ β * b₁ ^ (1 - β) + a₂ ^ β * b₂ ^ (1 - β) ≤ (a₁ + a₂) ^ β * (b₁ + b₂) ^ (1 - β) := by
  rcases (add_nonneg ha₁ ha₂).eq_or_lt with hS | hS
  · have h1 : a₁ = 0 := by linarith
    have h2 : a₂ = 0 := by linarith
    subst h1 h2
    rw [Real.zero_rpow hβ0.ne', zero_mul, zero_mul, add_zero]
    positivity
  · have hβ1' : 0 ≤ 1 - β := by linarith
    have hSβ : 0 < (a₁ + a₂) ^ β := Real.rpow_pos_of_pos hS β
    have hTβ : 0 < (b₁ + b₂) ^ (1 - β) := Real.rpow_pos_of_pos hT _
    have e : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ β * b ^ (1 - β) =
        (a₁ + a₂) ^ β * (b₁ + b₂) ^ (1 - β) *
          ((a / (a₁ + a₂)) ^ β * (b / (b₁ + b₂)) ^ (1 - β)) := by
      intro a b ha hb
      rw [Real.div_rpow ha hS.le, Real.div_rpow hb hT.le]
      field_simp
    rw [e a₁ b₁ ha₁ hb₁, e a₂ b₂ ha₂ hb₂, ← mul_add]
    have amgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (a / (a₁ + a₂)) ^ β * (b / (b₁ + b₂)) ^ (1 - β) ≤
          β * (a / (a₁ + a₂)) + (1 - β) * (b / (b₁ + b₂)) := by
      intro a b ha hb
      exact Real.geom_mean_le_arith_mean2_weighted hβ0.le hβ1' (by positivity)
        (by positivity) (by ring)
    have hsum : β * (a₁ / (a₁ + a₂)) + (1 - β) * (b₁ / (b₁ + b₂)) +
        (β * (a₂ / (a₁ + a₂)) + (1 - β) * (b₂ / (b₁ + b₂))) = 1 := by
      field_simp
      ring
    calc (a₁ + a₂) ^ β * (b₁ + b₂) ^ (1 - β) *
          ((a₁ / (a₁ + a₂)) ^ β * (b₁ / (b₁ + b₂)) ^ (1 - β) +
            (a₂ / (a₁ + a₂)) ^ β * (b₂ / (b₁ + b₂)) ^ (1 - β))
        ≤ (a₁ + a₂) ^ β * (b₁ + b₂) ^ (1 - β) *
          (β * (a₁ / (a₁ + a₂)) + (1 - β) * (b₁ / (b₁ + b₂)) +
            (β * (a₂ / (a₁ + a₂)) + (1 - β) * (b₂ / (b₁ + b₂)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (amgm a₁ b₁ ha₁ hb₁) (amgm a₂ b₂ ha₂ hb₂))
            (by positivity)
      _ = (a₁ + a₂) ^ β * (b₁ + b₂) ^ (1 - β) := by rw [hsum, mul_one]

/-- Tangent-line bound for the real function `y ↦ (y^β + c)^{1/β}` at `t > 0`. -/
theorem zH_real_le_tangent {β c t y : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 ≤ c)
    (ht : 0 < t) (hy : 0 ≤ y) :
    (y ^ β + c) ^ (1 / β) ≤ (t ^ β + c) ^ ((1 - β) / β) * (c + t ^ (β - 1) * y) := by
  have hX : 0 < t ^ β + c := by have := Real.rpow_pos_of_pos ht β; linarith
  have hS : 0 ≤ t ^ (β - 1) * y + c := by have := Real.rpow_pos_of_pos ht (β - 1); positivity
  have hol := zH_holder_two hβ0 hβ1 (mul_nonneg (Real.rpow_pos_of_pos ht (β - 1)).le hy) hc
    (Real.rpow_pos_of_pos ht β).le hc hX
  have e1 : (t ^ (β - 1) * y) ^ β * (t ^ β) ^ (1 - β) = y ^ β := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hy, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, mul_comm (t ^ ((β - 1) * β)), mul_assoc,
      ← Real.rpow_add ht]
    have : (β - 1) * β + β * (1 - β) = 0 := by ring
    rw [this, Real.rpow_zero, mul_one]
  have e2 : c ^ β * c ^ (1 - β) = c := by
    rw [← Real.rpow_add' hc (by norm_num), add_sub_cancel, Real.rpow_one]
  rw [e1, e2] at hol
  calc (y ^ β + c) ^ (1 / β)
      ≤ ((t ^ (β - 1) * y + c) ^ β * (t ^ β + c) ^ (1 - β)) ^ (1 / β) :=
        Real.rpow_le_rpow (by positivity) hol (by positivity)
    _ = (t ^ β + c) ^ ((1 - β) / β) * (c + t ^ (β - 1) * y) := by
        rw [Real.mul_rpow (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv hS hβ0.ne', ← Real.rpow_mul hX.le, mul_comm (1 - β) β⁻¹,
          ← div_eq_inv_mul, add_comm (t ^ (β - 1) * y) c, mul_comm]

/-- The tangent line at `t ≥ 0` touches the graph: equality at `y = t`. -/
theorem zH_tangent_self {β c t : ℝ} (hβ0 : 0 < β) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (t ^ β + c) ^ ((1 - β) / β) * (c + t ^ (β - 1) * t) = (t ^ β + c) ^ (1 / β) := by
  have h1 : t ^ (β - 1) * t = t ^ β := by
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [mul_zero, Real.zero_rpow hβ0.ne']
    · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have hX : 0 ≤ t ^ β + c := by positivity
  have hsum : (1 - β) / β + 1 = 1 / β := by field_simp; ring
  rw [h1, add_comm c, ← hsum, Real.rpow_add' hX (by rw [hsum]; positivity), Real.rpow_one]

theorem zH_eq_iInf_affine {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    ∃ a b : ℕ → ℝ≥0∞, ∀ x : ℝ≥0∞, zH β m x = ⨅ i, (a i + b i * x) := by
  have hc : 0 ≤ β * (m : ℝ) := by positivity
  set c : ℝ := β * (m : ℝ) with hc_def
  let T : ℕ → ℝ := fun n =>
    if 0 < ((Denumerable.ofNat ℚ n : ℚ) : ℝ) then ((Denumerable.ofNat ℚ n : ℚ) : ℝ) else 1
  have hT : ∀ n, 0 < T n := by
    intro n
    simp only [T]
    split_ifs with h
    exacts [h, one_pos]
  have hTq : ∀ q : ℚ, 0 < (q : ℝ) → T (Denumerable.eqv ℚ q) = q := by
    intro q hq
    have hq' : Denumerable.ofNat ℚ (Denumerable.eqv ℚ q) = q :=
      (Denumerable.eqv ℚ).symm_apply_apply q
    simp only [T, hq', hq, ite_true]
  let G : ℝ → ℝ → ℝ := fun t y => (t ^ β + c) ^ ((1 - β) / β) * (c + t ^ (β - 1) * y)
  have hXpos : ∀ n, 0 < T n ^ β + c := fun n => by
    have := Real.rpow_pos_of_pos (hT n) β; linarith
  have haR : ∀ n, 0 ≤ (T n ^ β + c) ^ ((1 - β) / β) * c := fun n =>
    mul_nonneg (Real.rpow_pos_of_pos (hXpos n) _).le hc
  have hbR : ∀ n, 0 < (T n ^ β + c) ^ ((1 - β) / β) * T n ^ (β - 1) := fun n =>
    mul_pos (Real.rpow_pos_of_pos (hXpos n) _) (Real.rpow_pos_of_pos (hT n) _)
  refine ⟨fun n => ENNReal.ofReal ((T n ^ β + c) ^ ((1 - β) / β) * c),
    fun n => ENNReal.ofReal ((T n ^ β + c) ^ ((1 - β) / β) * T n ^ (β - 1)), ?_⟩
  have hline : ∀ n (y : ℝ), 0 ≤ y →
      ENNReal.ofReal ((T n ^ β + c) ^ ((1 - β) / β) * c) +
        ENNReal.ofReal ((T n ^ β + c) ^ ((1 - β) / β) * T n ^ (β - 1)) * ENNReal.ofReal y =
      ENNReal.ofReal (G (T n) y) := by
    intro n y hy
    rw [← ENNReal.ofReal_mul (hbR n).le, ← ENNReal.ofReal_add (haR n)
      (mul_nonneg (hbR n).le hy)]
    congr 1
    simp only [G]
    ring
  intro x
  induction x using ENNReal.recTopCoe with
  | top =>
    have hb : ∀ n, ENNReal.ofReal ((T n ^ β + c) ^ ((1 - β) / β) * T n ^ (β - 1)) ≠ 0 :=
      fun n => (ENNReal.ofReal_pos.mpr (hbR n)).ne'
    have htop : zH β m ⊤ = ⊤ := by
      unfold zH
      rw [ENNReal.top_rpow_of_pos hβ0, top_add,
        ENNReal.top_rpow_of_pos (by positivity)]
    rw [htop]
    simp only [ENNReal.mul_top (hb _), add_top, iInf_const]
  | coe r =>
    rw [← ENNReal.ofReal_coe_nnreal]
    have hy : 0 ≤ (r : ℝ) := r.2
    set y : ℝ := (r : ℝ)
    rw [zH_ofReal hβ0 m hy, ← hc_def]
    apply le_antisymm
    · refine le_iInf fun n => ?_
      rw [hline n y hy]
      exact ENNReal.ofReal_le_ofReal (zH_real_le_tangent hβ0 hβ1 hc (hT n) hy)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hcont1 : ContinuousAt (fun t : ℝ => t ^ (β - 1) * y) y := by
        rcases hy.eq_or_lt with h | h
        · rw [← h]
          simp only [mul_zero]
          exact continuousAt_const
        · exact (Real.continuousAt_rpow_const _ _ (Or.inl h.ne')).mul continuousAt_const
      have hcont : ContinuousAt (fun t => G t y) y := by
        simp only [G]
        refine ContinuousAt.mul ?_ (continuousAt_const.add hcont1)
        refine ContinuousAt.rpow_const ?_ (Or.inr (by
          exact div_nonneg (by linarith) hβ0.le))
        exact (Real.continuousAt_rpow_const _ _ (Or.inr hβ0.le)).add continuousAt_const
      have hGy : G y y = (y ^ β + c) ^ (1 / β) := zH_tangent_self hβ0 hc hy
      have hlim : Tendsto (fun t => G t y) (𝓝[>] y) (𝓝 ((y ^ β + c) ^ (1 / β))) := by
        rw [← hGy]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hε' : (y ^ β + c) ^ (1 / β) < (y ^ β + c) ^ (1 / β) + (ε : ℝ) := by
        have : (0 : ℝ) < ε := hε
        linarith
      have hev := hlim.eventually (gt_mem_nhds hε')
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
      have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt hy hq1
      have hGq : G q y < (y ^ β + c) ^ (1 / β) + (ε : ℝ) := hsub ⟨hq1, hq2⟩
      have hH : 0 ≤ (y ^ β + c) ^ (1 / β) := by positivity
      calc ⨅ i, (ENNReal.ofReal ((T i ^ β + c) ^ ((1 - β) / β) * c) +
            ENNReal.ofReal ((T i ^ β + c) ^ ((1 - β) / β) * T i ^ (β - 1)) *
              ENNReal.ofReal y)
          ≤ ENNReal.ofReal ((T (Denumerable.eqv ℚ q) ^ β + c) ^ ((1 - β) / β) * c) +
            ENNReal.ofReal ((T (Denumerable.eqv ℚ q) ^ β + c) ^ ((1 - β) / β) *
              T (Denumerable.eqv ℚ q) ^ (β - 1)) * ENNReal.ofReal y :=
            iInf_le (fun i => (ENNReal.ofReal ((T i ^ β + c) ^ ((1 - β) / β) * c) +
              ENNReal.ofReal ((T i ^ β + c) ^ ((1 - β) / β) * T i ^ (β - 1)) *
                ENNReal.ofReal y)) (Denumerable.eqv ℚ q)
        _ = ENNReal.ofReal (G q y) := by rw [hline _ y hy, hTq q hq0]
        _ ≤ ENNReal.ofReal ((y ^ β + c) ^ (1 / β) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal hGq.le
        _ = ENNReal.ofReal ((y ^ β + c) ^ (1 / β)) + ε := by
            rw [ENNReal.ofReal_add hH ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

theorem zH_succ_ofReal_le {β p : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp : 0 < p) (m : ℕ)
    {z : ℝ} (hz : 1 ≤ z) :
    zH β (m + 1) (ENNReal.ofReal (z ^ p - z ^ (p - β * p))) ≤
      zH β m (ENNReal.ofReal (z ^ p)) := by
  have hz0 : 0 < z := by linarith
  have hw1 : 1 ≤ z ^ (β * p) := Real.one_le_rpow hz (by positivity)
  have hw0 : 0 < z ^ (β * p) := by linarith
  have hx : z ^ p - z ^ (p - β * p) = z ^ p * (1 - (z ^ (β * p))⁻¹) := by
    rw [Real.rpow_sub hz0, mul_sub, mul_one, div_eq_mul_inv]
  have hinv : (z ^ (β * p))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hd : 0 ≤ 1 - (z ^ (β * p))⁻¹ := sub_nonneg.mpr hinv
  have hxd : 0 ≤ z ^ p - z ^ (p - β * p) := by rw [hx]; positivity
  rw [zH_ofReal hβ0 _ hxd, zH_ofReal hβ0 _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have key : (z ^ p - z ^ (p - β * p)) ^ β ≤ (z ^ p) ^ β - β := by
    rw [hx, Real.mul_rpow (by positivity) hd, ← Real.rpow_mul hz0.le, mul_comm p β]
    have bern := rpow_one_add_le_one_add_mul_self
      (s := -(z ^ (β * p))⁻¹) (by linarith) hβ0.le hβ1
    rw [← sub_eq_add_neg] at bern
    calc z ^ (β * p) * (1 - (z ^ (β * p))⁻¹) ^ β
        ≤ z ^ (β * p) * (1 + β * -(z ^ (β * p))⁻¹) :=
          mul_le_mul_of_nonneg_left bern hw0.le
      _ = z ^ (β * p) - β := by field_simp; ring
  push_cast
  linarith

theorem zH_ofReal_rpow_ge {β p r : ℝ} (hβ0 : 0 < β) (hr0 : 0 < r) (hrp : r < p) (m : ℕ)
    {z : ℝ} (hz : 0 ≤ z) :
    ENNReal.ofReal (z ^ r * (β * m) ^ ((p - r) / (β * p))) ≤
      zH β m (ENNReal.ofReal (z ^ p)) := by
  have hp : 0 < p := hr0.trans hrp
  rw [zH_ofReal hβ0 m (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hA : 0 ≤ (z ^ p) ^ β := by positivity
  have hB : 0 ≤ β * (m : ℝ) := by positivity
  have he1 : 0 ≤ r / (β * p) := by positivity
  have he2 : 0 ≤ (p - r) / (β * p) := div_nonneg (by linarith) (by positivity)
  have hzr : z ^ r = ((z ^ p) ^ β) ^ (r / (β * p)) := by
    rw [← Real.rpow_mul hz, ← Real.rpow_mul hz]
    congr 1
    field_simp
  have hsum : 1 / β = r / (β * p) + (p - r) / (β * p) := by field_simp; ring
  have hsplit : ((z ^ p) ^ β + β * m) ^ (1 / β) =
      ((z ^ p) ^ β + β * m) ^ (r / (β * p)) * ((z ^ p) ^ β + β * m) ^ ((p - r) / (β * p)) := by
    rw [hsum, Real.rpow_add' (by positivity) (by rw [← hsum]; positivity)]
  rw [hzr, hsplit]
  exact mul_le_mul (Real.rpow_le_rpow hA (le_add_of_nonneg_right hB) he1)
    (Real.rpow_le_rpow hB (le_add_of_nonneg_left hA) he2) (by positivity) (by positivity)

end YangMillsGlobal

end
