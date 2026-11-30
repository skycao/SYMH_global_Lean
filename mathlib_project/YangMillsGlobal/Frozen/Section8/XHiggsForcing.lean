/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `xHiggsForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.CappedScales
public import YangMillsGlobal.Frozen.Section8.LinDeriv
public import YangMillsGlobal.Frozen.Section8.LowScales
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # xHiggsForcing -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The low-high Higgs forcing `2 W^j_⋆ ≺ ∇_j φ_lin` of `local:eq-phixop-K` (L8113). -/
@[expose] noncomputable def xHiggsForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y := fun t x =>
  ∑ k ∈ cappedScales T J, ∑ l' ∈ lowScales T θ k,
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W l' t x).fst j) (linDeriv S B g j k t x).snd)

end YangMillsGlobal

end
