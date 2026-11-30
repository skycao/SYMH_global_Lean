/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds

/-! # Midpoint bounds for mixed spatial kernel words

Combine terminal and source Gaussian estimates with independent prefactors for the mixed
spatial bounds in `Yang-Mills_Global.tex` (L4714–4743). The midpoint calculation follows
L4873–4909 and L4919–4928.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (terminal row). A spatial terminal word with empty source word is the ordered
covariant derivative of the terminal kernel column. -/
theorem mixedKernelRow_terminal_map_some_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) (T s t : ℝ) (y : Torus2)
    (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act B K T (w.map some) [] 0 s y t x =
      covariantDerivativeKernelWord act (B t) (K s y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem spaceTimeDerivativeWord_map_some_horizon_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T T' : ℝ) (φ : ℝ → Torus2 → F) (w : List (Fin 2)) :
    spaceTimeDerivativeWord act B T φ (w.map some) =
      spaceTimeDerivativeWord act B T' φ (w.map some) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, spaceTimeDerivativeWord, ih]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (horizon independence). The source and terminal spatial words are independent of
the time horizon. -/
theorem mixedKernelRow_spatial_horizon_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) (T T' s t : ℝ)
    (w v : List (Fin 2)) (y x : Torus2) :
    mixedKernelRow act B K T (w.map some) v 0 s y t x =
      mixedKernelRow act B K T' (w.map some) v 0 s y t x := by
  simp only [mixedKernelRow, List.replicate_zero, List.nil_append,
    spaceTimeDerivativeWord_map_some_horizon_eq (kernelSourceAction act) B T T',
    spaceTimeDerivativeWord_map_some_horizon_eq (kernelTerminalAction act) B T T']

/-- Internal (curvature powers). Bound the power of one plus an extended nonnegative
curvature norm by a constant times one plus its power. -/
theorem ennreal_one_add_pow_le (M : ℝ≥0∞) (k : ℕ) :
    (1 + M) ^ k ≤ 2 ^ k * (1 + M ^ k) := by
  rcases le_total M 1 with hM | hM
  · calc
      (1 + M) ^ k ≤ (1 + 1 : ℝ≥0∞) ^ k := pow_le_pow_left' (add_le_add_right hM 1) k
      _ = 2 ^ k := by norm_num
      _ ≤ 2 ^ k * (1 + M ^ k) := by
        simpa only [mul_one] using mul_le_mul_right (le_self_add : 1 ≤ 1 + M ^ k) (2 ^ k)
  · calc
      (1 + M) ^ k ≤ (2 * M) ^ k := by
        rw [two_mul]
        exact pow_le_pow_left' (add_le_add_left hM M) k
      _ = 2 ^ k * M ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + M ^ k) := mul_le_mul_right le_add_self _

/-- Internal (M1).
TeX L4873–4909 (midpoint composition, here with arbitrary one-sided factors in place of
the horizon factor of `mixedKernelRow_le_of_oneSided_gaussians`). -/
theorem norm_mixedKernelRow_le_of_midpoint_factors
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c) (k m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} {K : OperatorKernel E},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
        (Ioc 0 T ×ˢ univ) →
      IsPositiveGapSmooth K T →
      (∀ {a b r : ℝ}, 0 < a → a < b → b < r → r ≤ T →
        ∀ x y : Torus2, K a y r x = ∫ z, (K b z r x).comp (K a y b z)) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ (w v : List (Fin 2)), w.length = k → v.length = m →
      ∀ (y x : Torus2) (Φ₁ Φ₂ : ℝ≥0∞),
        (∀ z : Torus2, ‖mixedKernelRow act B K T (w.map some) [] 0 ((s + t) / 2) z t x‖ₑ ≤
          Φ₁ * ENNReal.ofReal ((t - (s + t) / 2) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-(c * dist x z ^ 2 / (t - (s + t) / 2))))) →
        (∀ z : Torus2, ‖mixedKernelRow act B K T [] v 0 s y ((s + t) / 2) z‖ₑ ≤
          Φ₂ * ENNReal.ofReal ((min s ((s + t) / 2 - s)) ^ (-(m : ℝ) / 2) *
            ((s + t) / 2 - s)⁻¹ * Real.exp (-(c * dist z y ^ 2 / ((s + t) / 2 - s))))) →
        ‖mixedKernelRow act B K T (w.map some) v 0 s y t x‖ₑ ≤
          ENNReal.ofReal D * Φ₁ * Φ₂ * ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
            (t - s) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c / 2 * dist x y ^ 2 / (t - s)))) := by
  obtain ⟨C, hC, hgaussian⟩ := integral_gaussian_mul_gaussian_half_le hc
  let β : ℝ := -((k : ℝ) + 2) / 2
  let γ : ℝ := -(m : ℝ) / 2
  let scale := C * ((1 / 2 : ℝ) ^ β * (1 / 2 : ℝ) ^ γ * 2)
  have hscalePos : 0 < scale := by dsimp only [scale]; positivity
  refine ⟨scale, hscalePos, ?_⟩
  intro B T K hB hK hcomp s t hs hst ht hlag w v _hw _hv y x Φ₁ Φ₂ hterm hsource
  let r := (s + t) / 2
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hhalf : 0 < τ / 2 := by positivity
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrs : r - s = τ / 2 := by dsimp only [r, τ]; ring
  have htr : t - r = τ / 2 := by dsimp only [r, τ]; ring
  let g (u v : Torus2) := Real.exp (-(c * dist u v ^ 2 / (τ / 2)))
  let e := Real.exp (-(c / 2 * dist x y ^ 2 / τ))
  let a₁ := (τ / 2) ^ β
  let a₂ := (min s (τ / 2)) ^ γ * (τ / 2)⁻¹
  have ha₁ : 0 ≤ a₁ := Real.rpow_nonneg hhalf.le _
  have ha₂ : 0 ≤ a₂ :=
    mul_nonneg (Real.rpow_nonneg (le_min hs.le hhalf.le) _) (inv_nonneg.mpr hhalf.le)
  let A₁ := Φ₁ * ENNReal.ofReal a₁
  let A₂ := Φ₂ * ENNReal.ofReal a₂
  let L (z : Torus2) := mixedKernelRow act B K T (w.map some) [] 0 r z t x
  let R (z : Torus2) := mixedKernelRow act B K T [] v 0 s y r z
  have hL (z : Torus2) : ‖L z‖ₑ ≤ A₁ * ENNReal.ofReal (g x z) := by
    dsimp only [A₁]
    rw [mul_assoc, ← ENNReal.ofReal_mul ha₁]
    have h := hterm z
    change ‖L z‖ₑ ≤ Φ₁ * ENNReal.ofReal
      ((t - r) ^ β * Real.exp (-(c * dist x z ^ 2 / (t - r)))) at h
    rwa [htr] at h
  have hR (z : Torus2) : ‖R z‖ₑ ≤ A₂ * ENNReal.ofReal (g z y) := by
    dsimp only [A₂]
    rw [mul_assoc, ← ENNReal.ofReal_mul ha₂]
    have h := hsource z
    change ‖R z‖ₑ ≤ Φ₂ * ENNReal.ofReal
      ((min s (r - s)) ^ γ * (r - s)⁻¹ * Real.exp (-(c * dist z y ^ 2 / (r - s)))) at h
    rwa [hrs] at h
  have hmid := (mixedKernelRow_eq_integral_midpoint act hB hK hcomp
    hs hsr hrt ht (w.map some) v (Nat.zero_le 1) y x).2
  change mixedKernelRow act B K T (w.map some) v 0 s y t x = ∫ z, (L z).comp (R z) at hmid
  let f (z : Torus2) := g x z * g z y
  have hf : Continuous f := by dsimp only [f, g]; fun_prop
  have hfnonneg (z : Torus2) : 0 ≤ f z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfe := ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hfnonneg)
  have hbound (z : Torus2) : ‖(L z).comp (R z)‖ₑ ≤ (A₁ * A₂) * ENNReal.ofReal (f z) := by
    calc
      _ ≤ ‖L z‖ₑ * ‖R z‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((L z).opNorm_comp_le (R z))
      _ ≤ (A₁ * ENNReal.ofReal (g x z)) * (A₂ * ENNReal.ofReal (g z y)) :=
        mul_le_mul' (hL z) (hR z)
      _ = _ := by
        dsimp only [f]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        ac_rfl
  -- Halving the lag changes the cutoff power and contributes a factor two to the inverse lag.
  have hmin : (1 / 2 : ℝ) * min s τ ≤ min s (τ / 2) := by
    apply le_min
    · linarith only [min_le_left s τ, hs]
    · linarith only [min_le_right s τ]
  have hminPos : 0 < min s τ := lt_min hs hτ
  have hγ : γ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hcut : (min s (τ / 2)) ^ γ ≤ (1 / 2 : ℝ) ^ γ * (min s τ) ^ γ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hminPos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmin hγ
  have hpow : a₁ = (1 / 2 : ℝ) ^ β * τ ^ β := by
    dsimp only [a₁]
    rw [show τ / 2 = 1 / 2 * τ by ring, Real.mul_rpow (by norm_num) hτ.le]
  have hinv : (τ / 2)⁻¹ * τ = 2 := by field_simp
  have hscale : a₁ * a₂ * (C * τ * e) ≤ scale * ((min s τ) ^ γ * τ ^ β * e) := by
    calc
      _ = (C * a₁ * (min s (τ / 2)) ^ γ) * ((τ / 2)⁻¹ * τ) * e := by
        dsimp only [a₂]
        ring
      _ ≤ (C * ((1 / 2 : ℝ) ^ β * τ ^ β) * ((1 / 2 : ℝ) ^ γ * (min s τ) ^ γ)) *
          2 * e := by
        rw [hpow, hinv]
        gcongr
      _ = _ := by dsimp only [scale]; ring
  calc
    ‖mixedKernelRow act B K T (w.map some) v 0 s y t x‖ₑ ≤
        ∫⁻ z, ‖(L z).comp (R z)‖ₑ := by
      rw [hmid]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (A₁ * A₂) * ENNReal.ofReal (f z) := lintegral_mono hbound
    _ = (A₁ * A₂) * ENNReal.ofReal (∫ z, f z) := by
      rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal, ← hfe]
    _ ≤ (A₁ * A₂) * ENNReal.ofReal (C * τ * e) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hgaussian hτ hlag x y)) _
    _ = (Φ₁ * Φ₂) * ENNReal.ofReal (a₁ * a₂ * (C * τ * e)) := by
      dsimp only [A₁, A₂]
      rw [ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂), ENNReal.ofReal_mul ha₁]
      ac_rfl
    _ ≤ (Φ₁ * Φ₂) * ENNReal.ofReal (scale * ((min s τ) ^ γ * τ ^ β * e)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hscale) _
    _ = _ := by
      change _ = ENNReal.ofReal scale * Φ₁ * Φ₂ *
        ENNReal.ofReal ((min s τ) ^ γ * τ ^ β * e)
      rw [ENNReal.ofReal_mul hscalePos.le]
      ac_rfl

end YangMillsGlobal.Proofs

end
