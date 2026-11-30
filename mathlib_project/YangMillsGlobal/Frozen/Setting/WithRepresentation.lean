/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `withRepresentation_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # YMHSetting.withRepresentation -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

/-- Keep the connection data of `S` and equip `W` with the given orthogonal
representation, its infinitesimal action, and zero mass. -/
@[expose] def YMHSetting.withRepresentation : YMHSetting n 𝔤 W where
  G := S.G
  isClosed_G := S.isClosed_G
  isConnected_G := S.isConnected_G
  ι := S.ι
  ι_injective := S.ι_injective
  mem_range_ι := S.mem_range_ι
  bracket := S.bracket
  ι_bracket := S.ι_bracket
  inner_Ad := S.inner_Ad
  ρ := ρW
  continuous_ρ := hρW
  ρStar := dρW
  ρ_exp := hExp
  mass := 0
  mass_symm := by simp
  mass_invariant := by simp

end YangMillsGlobal

end
