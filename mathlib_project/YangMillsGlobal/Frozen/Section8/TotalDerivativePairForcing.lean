/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `totalDerivativePairForcing_v1` (see frozen-anchors.json). Do not edit.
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

/-! # totalDerivativePairForcing -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The resonant total-derivative forcing (L8143–8145 and L8180) has
`−2∇^j[W_N, Ψ^j_M] + ∇[W^j_N, Ψ_{j,M}] − ∇𝐁(φ_{W,N} ⊗ φ_{lin,M})` on `𝔤²` and
`2∇_j(Ψ^j_M φ_{W,N})` on `V`. Each derivative is a covariant derivative of the pair product. -/
@[expose] noncomputable def totalDerivativePairForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  (∑ j : Fin 2, covD (yAct S) (B t) j (fun y =>
      yInl (WithLp.toLp 2 (fun a : Fin 2 =>
        (-2 : ℝ) • S.bracket ((W N t y).fst a) ((g M t y).fst j)) : OneFormVal 𝔤)) x) +
    (∑ a : Fin 2, covD (yAct S) (B t) a (fun y =>
      yInl (WithLp.toLp 2 (Pi.single a
        ((∑ j : Fin 2, S.bracket ((W N t y).fst j) ((g M t y).fst j)) -
          bil S ((W N t y).snd ⊗ₜ[ℝ] (g M t y).snd))) : OneFormVal 𝔤)) x) +
    ∑ j : Fin 2, covD (yAct S) (B t) j (fun y =>
      yInr ((2 : ℝ) • S.ρStar ((g M t y).fst j) (W N t y).snd)) x

end YangMillsGlobal

end
