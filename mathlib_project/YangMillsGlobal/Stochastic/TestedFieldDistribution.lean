/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Gauge.FourierDensity

import Mathlib.Tactic.Module

/-!
# Fourier synthesis of distributions from polynomially bounded coordinates

Internal, deterministic support for issue #106 (fixed-time tested stochastic field; consumed
by #107). Given cosine and sine coordinate sequences `ξc ξs : (Fin 2 → ℤ) → E` in a complete
real normed space with polynomial growth of order `m`, the real Fourier series
`φ ↦ Σ_k (2π)⁻² (a_k(φ) ξc k + b_k(φ) ξs k)` (`a_k = testCosCoeff φ k`, `b_k = testSinCoeff φ k`;
the normalization of `testFourierTerm` and of the frozen `heatFlow`) converges absolutely on
every test function and defines an `E`-valued `TestDual` of finite order `m + 4`.
-/

public section

open MeasureTheory Filter Topology

namespace YangMillsGlobal

section FourierSynthesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_testFunction_mul_add (θ φ ψ : testFunctions) :
    (∫ x, (θ : Torus2 → ℝ) x * ((φ + ψ : testFunctions) : Torus2 → ℝ) x) =
      (∫ x, (θ : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x) +
        ∫ x, (θ : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x := by
  have hφ : Integrable fun x => (θ : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x :=
    integrable_of_continuous_torus ((continuous_testFunction θ).mul (continuous_testFunction φ))
  have hψ : Integrable fun x => (θ : Torus2 → ℝ) x * (ψ : Torus2 → ℝ) x :=
    integrable_of_continuous_torus ((continuous_testFunction θ).mul (continuous_testFunction ψ))
  simp only [Submodule.coe_add, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

private theorem integral_testFunction_mul_smul (θ φ : testFunctions) (c : ℝ) :
    (∫ x, (θ : Torus2 → ℝ) x * ((c • φ : testFunctions) : Torus2 → ℝ) x) =
      c * ∫ x, (θ : Torus2 → ℝ) x * (φ : Torus2 → ℝ) x := by
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem testCosCoeff_add (φ ψ : testFunctions) (k : Fin 2 → ℤ) :
    testCosCoeff (φ + ψ) k = testCosCoeff φ k + testCosCoeff ψ k :=
  integral_testFunction_mul_add (trigCos k) φ ψ

theorem testSinCoeff_add (φ ψ : testFunctions) (k : Fin 2 → ℤ) :
    testSinCoeff (φ + ψ) k = testSinCoeff φ k + testSinCoeff ψ k :=
  integral_testFunction_mul_add (trigSin k) φ ψ

theorem testCosCoeff_smul (c : ℝ) (φ : testFunctions) (k : Fin 2 → ℤ) :
    testCosCoeff (c • φ) k = c * testCosCoeff φ k :=
  integral_testFunction_mul_smul (trigCos k) φ c

theorem testSinCoeff_smul (c : ℝ) (φ : testFunctions) (k : Fin 2 → ℤ) :
    testSinCoeff (c • φ) k = c * testSinCoeff φ k :=
  integral_testFunction_mul_smul (trigSin k) φ c

/-- The `k`-th term `(2π)⁻² (a_k(φ) ξc k + b_k(φ) ξs k)`, normalized as `testFourierTerm`. -/
@[expose] noncomputable def fourierSynthesisTerm (ξc ξs : (Fin 2 → ℤ) → E)
    (φ : testFunctions) (k : Fin 2 → ℤ) : E :=
  (2 * Real.pi)⁻¹ ^ 2 • (testCosCoeff φ k • ξc k + testSinCoeff φ k • ξs k)

theorem fourierSynthesisTerm_add (ξc ξs : (Fin 2 → ℤ) → E) (φ ψ : testFunctions)
    (k : Fin 2 → ℤ) :
    fourierSynthesisTerm ξc ξs (φ + ψ) k =
      fourierSynthesisTerm ξc ξs φ k + fourierSynthesisTerm ξc ξs ψ k := by
  simp only [fourierSynthesisTerm, testCosCoeff_add, testSinCoeff_add]
  module

theorem fourierSynthesisTerm_smul (ξc ξs : (Fin 2 → ℤ) → E) (r : ℝ) (φ : testFunctions)
    (k : Fin 2 → ℤ) :
    fourierSynthesisTerm ξc ξs (r • φ) k = r • fourierSynthesisTerm ξc ξs φ k := by
  simp only [fourierSynthesisTerm, testCosCoeff_smul, testSinCoeff_smul]
  module

theorem norm_fourierSynthesisTerm_le {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (φ : testFunctions) (k : Fin 2 → ℤ) :
    ‖fourierSynthesisTerm ξc ξs φ k‖ ≤ (2 * Real.pi)⁻¹ ^ 2 * max C 0 *
      ((|testCosCoeff φ k| + |testSinCoeff φ k|) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) := by
  have hW0 : 0 ≤ (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by positivity
  have hC : C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m ≤
      max C 0 * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hW0
  have h1 : ‖testCosCoeff φ k • ξc k‖ ≤
      |testCosCoeff φ k| * (max C 0 * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hc k).trans hC) (abs_nonneg _)
  have h2 : ‖testSinCoeff φ k • ξs k‖ ≤
      |testSinCoeff φ k| * (max C 0 * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hs k).trans hC) (abs_nonneg _)
  have hπ : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ 2 := by positivity
  unfold fourierSynthesisTerm
  rw [norm_smul, Real.norm_of_nonneg hπ]
  calc
    (2 * Real.pi)⁻¹ ^ 2 * ‖testCosCoeff φ k • ξc k + testSinCoeff φ k • ξs k‖ ≤
        (2 * Real.pi)⁻¹ ^ 2 *
          (|testCosCoeff φ k| * (max C 0 * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) +
            |testSinCoeff φ k| * (max C 0 * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hπ
    _ = _ := by ring

variable [CompleteSpace E]

theorem summable_fourierSynthesisTerm {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (φ : testFunctions) : Summable (fourierSynthesisTerm ξc ξs φ) :=
  Summable.of_norm_bounded
    ((summable_abs_testCoeff_mul_pow φ m).mul_left ((2 * Real.pi)⁻¹ ^ 2 * max C 0))
    (norm_fourierSynthesisTerm_le hc hs φ)

/-- The Fourier synthesis of polynomially bounded coordinates as an `E`-valued test dual. -/
@[expose] noncomputable def fourierSynthesis {m : ℕ} {C : ℝ} (ξc ξs : (Fin 2 → ℤ) → E)
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :
    TestDual E where
  toFun φ := ∑' k, fourierSynthesisTerm ξc ξs φ k
  map_add' φ ψ := by
    have h := (summable_fourierSynthesisTerm hc hs φ).hasSum.add
      (summable_fourierSynthesisTerm hc hs ψ).hasSum
    have he : fourierSynthesisTerm ξc ξs (φ + ψ) =
        fun k => fourierSynthesisTerm ξc ξs φ k + fourierSynthesisTerm ξc ξs ψ k :=
      funext (fourierSynthesisTerm_add ξc ξs φ ψ)
    rw [← he] at h
    exact h.tsum_eq
  map_smul' r φ := by
    have h := (summable_fourierSynthesisTerm hc hs φ).hasSum.const_smul r
    have he : fourierSynthesisTerm ξc ξs (r • φ) =
        fun k => r • fourierSynthesisTerm ξc ξs φ k :=
      funext (fourierSynthesisTerm_smul ξc ξs r φ)
    rw [← he] at h
    exact h.tsum_eq

theorem fourierSynthesis_apply {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (φ : testFunctions) :
    fourierSynthesis ξc ξs hc hs φ = ∑' k, fourierSynthesisTerm ξc ξs φ k := rfl

theorem hasSum_fourierSynthesis {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (φ : testFunctions) :
    HasSum (fourierSynthesisTerm ξc ξs φ) (fourierSynthesis ξc ξs hc hs φ) := by
  rw [fourierSynthesis_apply]
  exact (summable_fourierSynthesisTerm hc hs φ).hasSum

/-- The constant of `tsum_abs_testCoeff_mul_pow_le_cNorm` at order `m`. -/
@[expose] noncomputable def fourierSynthesisConst (m : ℕ) : ℝ :=
  3 ^ (m + 4) * (2 * (volume : Measure Torus2).real Set.univ) *
    ∑' k : Fin 2 → ℤ, ((1 + |(k 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k 1 : ℝ)|) ^ 2)⁻¹

theorem norm_fourierSynthesis_le {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (φ : testFunctions) :
    ‖fourierSynthesis ξc ξs hc hs φ‖ ≤
      (2 * Real.pi)⁻¹ ^ 2 * max C 0 * (fourierSynthesisConst m * cNorm (m + 4) φ) := by
  have hX := summable_abs_testCoeff_mul_pow φ m
  have hC0 : 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * max C 0 :=
    mul_nonneg (by positivity) (le_max_right C 0)
  rw [fourierSynthesis_apply]
  calc
    ‖∑' k, fourierSynthesisTerm ξc ξs φ k‖ ≤
        ∑' k : Fin 2 → ℤ, (2 * Real.pi)⁻¹ ^ 2 * max C 0 *
          ((|testCosCoeff φ k| + |testSinCoeff φ k|) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :=
      tsum_of_norm_bounded (hX.mul_left ((2 * Real.pi)⁻¹ ^ 2 * max C 0)).hasSum
        (norm_fourierSynthesisTerm_le hc hs φ)
    _ = (2 * Real.pi)⁻¹ ^ 2 * max C 0 *
          ∑' k : Fin 2 → ℤ, (|testCosCoeff φ k| + |testSinCoeff φ k|) *
            (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := tsum_mul_left
    _ ≤ (2 * Real.pi)⁻¹ ^ 2 * max C 0 * (fourierSynthesisConst m * cNorm (m + 4) φ) :=
      mul_le_mul_of_nonneg_left (tsum_abs_testCoeff_mul_pow_le_cNorm φ m) hC0

theorem isDistribution_fourierSynthesis {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :
    IsDistribution (fourierSynthesis ξc ξs hc hs) :=
  ⟨m + 4, (2 * Real.pi)⁻¹ ^ 2 * max C 0 * fourierSynthesisConst m, fun φ =>
    (norm_fourierSynthesis_le hc hs φ).trans_eq (by ring)⟩

/-- Internal (deterministic Fourier synthesis). -/
theorem exists_testDual_of_coeff_growth (m : ℕ) (C : ℝ) (ξc ξs : (Fin 2 → ℤ) → E)
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :
    ∃ u : TestDual E, IsDistribution u ∧
      (∀ φ : testFunctions, HasSum (fourierSynthesisTerm ξc ξs φ) (u φ)) ∧
      ∀ φ : testFunctions,
        ‖u φ‖ ≤ (2 * Real.pi)⁻¹ ^ 2 * max C 0 * (fourierSynthesisConst m * cNorm (m + 4) φ) :=
  ⟨fourierSynthesis ξc ξs hc hs, isDistribution_fourierSynthesis hc hs,
    hasSum_fourierSynthesis hc hs, norm_fourierSynthesis_le hc hs⟩

end FourierSynthesis

section FourierExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-order distribution is the sum of its values on the Fourier terms of the test. -/
theorem IsDistribution.hasSum_apply_testFourierTerm {v : TestDual E} (hv : IsDistribution v)
    (φ : testFunctions) : HasSum (fun k => v (testFourierTerm φ k)) (v φ) := by
  obtain ⟨m, C, hC⟩ := hv
  have hle (s : Finset (Fin 2 → ℤ)) : ‖v φ - ∑ k ∈ s, v (testFourierTerm φ k)‖ ≤
      C * cNorm m ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) := by
    simpa only [map_sub, map_sum, Submodule.coe_sub, Submodule.coe_sum] using
      hC (φ - ∑ k ∈ s, testFourierTerm φ k)
  have ht := (tendsto_cNorm_sub_sum_testFourierTerm φ m).const_mul C
  rw [mul_zero] at ht
  have hT : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, v (testFourierTerm φ k)) atTop
      (𝓝 (v φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun s => (norm_sub_rev _ _).trans_le (hle s)) ht
  exact hT

variable [CompleteSpace E]

/-- Normalization check: coordinates that are the mode values of a distribution `v`
synthesize `v`. -/
theorem fourierSynthesis_eq_of_isDistribution {m : ℕ} {C : ℝ} {ξc ξs : (Fin 2 → ℤ) → E}
    (hc : ∀ k : Fin 2 → ℤ, ‖ξc k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    (hs : ∀ k : Fin 2 → ℤ, ‖ξs k‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m)
    {v : TestDual E} (hv : IsDistribution v)
    (hvc : ∀ k, v (trigCos k) = ξc k) (hvs : ∀ k, v (trigSin k) = ξs k) :
    fourierSynthesis ξc ξs hc hs = v := by
  refine LinearMap.ext fun φ => ?_
  have h2 := hv.hasSum_apply_testFourierTerm φ
  have he : (fun k => v (testFourierTerm φ k)) = fourierSynthesisTerm ξc ξs φ := by
    funext k
    simp only [testFourierTerm, fourierSynthesisTerm, map_smul, map_add, hvc, hvs]
  rw [he] at h2
  exact (hasSum_fourierSynthesis hc hs φ).unique h2

end FourierExpansion

end YangMillsGlobal
