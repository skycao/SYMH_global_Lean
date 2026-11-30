/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.CutoffEnhancedAnsatz
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.VanishesEarly
public import YangMillsGlobal.Frozen.Local.YKernel

import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

/-! # Early support and linear reconstruction of the cutoff ansatz -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" F => (ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F)

private theorem cutoffAnsatz_pathwiseResponse_eq_zero (w : ℝ → TestDual E)
    (K : ℝ → Torus2 → E →L[ℝ] E) {t : ℝ}
    (hK : ∀ s ∈ Icc 0 t, ∀ y, K s y = 0) :
    pathwiseResponse w K t = 0 := by
  by_cases ht : 0 < t
  · rw [pathwiseResponse, ite_eq_left ht]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    rw [noisePathIntegral_eq_of_zero_upper_strip w K le_rfl hr.2
      (fun s hs y => hK s ⟨hr.1.le.trans hs.1, hs.2⟩ y)]
    simp [noisePathIntegral]
  · simp [pathwiseResponse, ht]

private theorem cutoffAnsatz_linearBlock_vanishesEarly (K : Kernel E) (w : ℝ → TestDual E)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (T : ℝ) (m : ℕ) :
    VanishesEarly T (1 / 16) (cutoffLinearBlock K χ ρ w m) := by
  intro j _ t _ ht
  funext x
  have hKernel :
      (fun s y => rhoEps ρ ((2 : ℝ) ^ m)⁻¹ (t - s) •
        dyadicKernel K χ ((2 : ℝ) ^ j) t x s y) =
      lagLocalizedCovariantHeatKernel K ρ χ ((2 : ℝ) ^ m)⁻¹ ((2 : ℝ) ^ j) t x := by
    funext s y
    exact (lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel K ρ χ
      ((2 : ℝ) ^ m)⁻¹ ((2 : ℝ) ^ j) t x s y).symm
  rw [cutoffLinearBlock, hKernel]
  apply cutoffAnsatz_pathwiseResponse_eq_zero
  intro s hs y
  apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ.2.2.1
  intro h
  have hN : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have ht' := (lt_div_iff₀ hN).mp ht
  have h' := mul_le_mul_of_nonneg_left (sub_le_self t hs.1) hN.le
  rw [mul_comm t] at ht'
  exact (not_lt_of_ge h.1) (h'.trans_lt ht')

/-- Internal (#105/#106; L7848–7873, L10586). The five blocks of the frozen cutoff ansatz vanish
on their early strips, for every noise path. -/
theorem cutoffEnhancedAnsatz_vanishesEarly (S : YMHSetting n 𝔤 V) :
  ∀ (B : ℝ → Torus2 → Conn) (T : ℝ) {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
    ∀ (ρ : ℝ → ℝ) (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Y) (m : ℕ),
      let input := cutoffEnhancedAnsatz S B T χ ρ q p w m
      VanishesEarly T (1 / 16) input.linearConn ∧ VanishesEarly T (1 / 16) input.linearHiggs ∧
        VanishesEarly T (1 / 16) input.quadraticConn ∧
        VanishesEarly T (1 / 16) input.quadraticHiggsCurrent ∧
        VanishesEarly T (1 / 16) input.quadraticMixed := by
  intro B T χ hχ ρ q p w m input
  refine ⟨cutoffAnsatz_linearBlock_vanishesEarly q (fun s => noiseConn (w s)) hχ T m,
    cutoffAnsatz_linearBlock_vanishesEarly p (fun s => noiseHiggs (w s)) hχ T m, ?_, ?_, ?_⟩
  · intro j _ t _ ht
    funext x
    dsimp only [input, cutoffEnhancedAnsatz, cutoffQuadraticConn]
    exact dyadicDuhamel_eq_zero_of_le hχ q _ _ (by simpa only [div_div] using ht.le) x
  · intro j _ t _ ht
    funext x
    dsimp only [input, cutoffEnhancedAnsatz, cutoffQuadraticHiggsCurrent]
    exact dyadicDuhamel_eq_zero_of_le hχ q _ _ (by simpa only [div_div] using ht.le) x
  · intro j _ t _ ht
    funext x
    dsimp only [input, cutoffEnhancedAnsatz, cutoffQuadraticMixed]
    exact dyadicDuhamel_eq_zero_of_le hχ p _ _ (by simpa only [div_div] using ht.le) x

/-- Internal (#105/#106; L7848–7873). The capped linear part of the enhanced data equals the
frozen `cutoffLinearSum`. -/
theorem localAssembly_cappedLinear_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (q p' : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Y) (m : ℕ) :
    let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m
      (cutoffEnhancedAnsatz S B T χ ρ q p w m)
    linSum T (m + 1) D.ansatz.linear = cutoffLinearSum T χ ρ q p w m := by
  dsimp only [linSum, cutoffLinearSum]
  funext t x
  refine Finset.sum_congr rfl fun j hj => ?_
  have hcap : j ≤ m + 1 := Nat.lt_succ_iff.mp
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  simp only [makeEnhancedData, EnhancedAnsatz.linear, ite_eq_left hcap, cutoffEnhancedAnsatz]

end YangMillsGlobal.Proofs

end
