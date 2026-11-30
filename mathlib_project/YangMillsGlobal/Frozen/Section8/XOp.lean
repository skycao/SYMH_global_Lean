/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `xOp_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.XBlackForcing
public import YangMillsGlobal.Frozen.Section8.XWhiteForcing
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # xOp -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The joint connection contribution `𝒳_K(W) = 𝒳^w_K(W) + 𝒳^b_K(W)` (L8117–8118). -/
@[expose] noncomputable def xOp (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) :
    ℕ → ℝ → Torus2 → Y := fun k t x =>
  dyadicDuhamel K χ ((2 : ℝ) ^ k) (xWhiteForcing S B T θ J g W) t x +
    dyadicDuhamel K χ ((2 : ℝ) ^ k) (xBlackForcing S B T θ J g W) t x

end YangMillsGlobal

end
