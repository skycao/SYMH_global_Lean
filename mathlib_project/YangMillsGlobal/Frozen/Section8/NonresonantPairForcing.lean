/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `nonresonantPairForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # nonresonantPairForcing -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The nonresonant forcing (L8149–8150 and L8182) uses a stochastic
scale `M` and an unknown scale `N` with `M ≁_θ N`. It has
`[Ψ^j_M, 2∇_jW_N − ∇W_{j,N}] + 𝐁(φ_{lin,M} ⊗ ∇φ_{W,N})` on `𝔤²` and
`2 Ψ^j_M ∇_jφ_{W,N}` on `V`. -/
@[expose] noncomputable def nonresonantPairForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((g M t x).fst j) ((covD (yAct S) (B t) j (W N t) x).fst a) -
          S.bracket ((g M t x).fst j) ((covD (yAct S) (B t) a (W N t) x).fst j))) +
      bil S ((g M t x).snd ⊗ₜ[ℝ] (covD (yAct S) (B t) a (W N t) x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((g M t x).fst j) (covD (yAct S) (B t) j (W N t) x).snd)

end YangMillsGlobal

end
