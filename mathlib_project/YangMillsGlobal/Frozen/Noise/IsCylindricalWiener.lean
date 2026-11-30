/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isCylindricalWiener_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Filtration
public import YangMillsGlobal.Frozen.Analysis.CNorm
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.Torus2

/-!
# Cylindrical Wiener processes on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L1016–1018, L1108 (independent space-time white noises ξ, ζ),
L9252–9259 (`local:notation-Y-valued-objects`: the 𝒴-valued white noise and its covariance);
pathwise noise model R-015, R-018.
Approval: `formalization/RULINGS.md#A-005`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YangMillsGlobal

/-- `W` is a `Y`-valued cylindrical Wiener process on 𝕋² with respect to the filtration `𝓕`
under `P` (R-015, R-018 D4–D5): for every ω, the W(ω, t) are `Y`-valued distributions on 𝕋²,
of an order and with a constant uniform for t in each [0, T]; W(ω, 0) = 0; t ↦ W(ω, t)(φ) is
continuous; W is adapted; and for s ≤ t the increment W(t) − W(s) is centred Gaussian with
covariance (t − s)⟨Φ, Ψ⟩_{L²(𝕋²; Y)}, tested on finite sums Φ = Σᵢ φᵢ yᵢ, and independent of 𝓕_s.
With L² taken for Lebesgue measure on [0, 2π)², ξ = ∂_t W is the `Y`-valued space-time white
noise with covariance δ^{mn} e_m ⊗ e_n (L9255). Only times t ≥ 0 matter; `Y` is
finite-dimensional (it is 𝔤² ⊕ V in all uses). -/
structure IsCylindricalWiener {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Ω → ℝ → TestDual Y) : Prop where
  /-- The W(ω, t), t ∈ [0, T], are distributions of a common order with a common constant. -/
  isDistribution : ∀ ω (T : ℝ≥0), ∃ (k : ℕ) (C : ℝ),
    ∀ t : ℝ≥0, t ≤ T → ∀ φ : testFunctions, ‖W ω t φ‖ ≤ C * cNorm k φ
  /-- W starts at 0. -/
  zero : ∀ ω, W ω 0 = 0
  /-- Continuous paths, tested against each test function. -/
  continuous : ∀ ω (φ : testFunctions), Continuous fun t : ℝ≥0 => W ω t φ
  /-- W is adapted to 𝓕. -/
  adapted : ∀ (t : ℝ≥0) (φ : testFunctions), Measurable[𝓕 t, borel Y] fun ω => W ω t φ
  /-- Gaussian increments with covariance (t − s)⟨Φ, Ψ⟩_{L²(𝕋²; Y)}, Φ = Σᵢ φᵢ yᵢ. -/
  gaussian : ∀ (s t : ℝ≥0), s ≤ t → ∀ (n : ℕ) (φ : Fin n → testFunctions) (y : Fin n → Y),
    P.map (fun ω => ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i)) (y i)) =
      gaussianReal 0 (Real.toNNReal (((t : ℝ) - s) *
        ∫ x, ‖∑ i, (φ i : Torus2 → ℝ) x • y i‖ ^ 2))
  /-- The increments after s are independent of 𝓕_s. -/
  indep : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (⨆ φ : testFunctions, (borel Y).comap fun ω => W ω t φ - W ω s φ) (𝓕 s) P

end YangMillsGlobal

end
