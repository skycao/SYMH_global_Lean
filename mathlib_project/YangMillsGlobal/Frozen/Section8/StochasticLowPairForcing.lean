/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `stochasticLowPairForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Section8.LinDeriv
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # stochasticLowPairForcing -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The forcing with low stochastic frequency (L8147 and L8181)
uses a stochastic scale `M` and an unknown scale `N` with `M ≪_θ N`. It has
`[W_{j,N}, 2∇^jΨ_M − ∇Ψ_{j,M}] + 𝐁(φ_{W,N} ⊗ ∇φ_{lin,M})` on `𝔤²` and
`2 W^j_N ∇_jφ_{lin,M}` on `V`. -/
@[expose] noncomputable def stochasticLowPairForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((W N t x).fst j) ((linDeriv S B g j M t x).fst a) -
          S.bracket ((W N t x).fst j) ((linDeriv S B g a M t x).fst j))) +
      bil S ((W N t x).snd ⊗ₜ[ℝ] (linDeriv S B g a M t x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W N t x).fst j) (linDeriv S B g j M t x).snd)

end YangMillsGlobal

end
