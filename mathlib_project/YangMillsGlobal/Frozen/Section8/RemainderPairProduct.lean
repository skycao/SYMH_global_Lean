/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `remainderPairProduct_v1` (see frozen-anchors.json). Do not edit.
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

/-! # remainderPairProduct -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The bilinear remainder forcing uses blocks of a single sequence `U` at scales
`M` and `N` (L8152 and L8184). It has
`[U_{j,M}, 2∇^jU_N − ∇U^j_N] + 𝐁(φ_{U,M} ⊗ ∇φ_{U,N})` on `𝔤²` and
`2 U^j_M ∇_jφ_{U,N}` on `V`. -/
@[expose] noncomputable def remainderPairProduct (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (U : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((U M t x).fst j) ((covD (yAct S) (B t) j (U N t) x).fst a) -
          S.bracket ((U M t x).fst j) ((covD (yAct S) (B t) a (U N t) x).fst j))) +
      bil S ((U M t x).snd ⊗ₜ[ℝ] (covD (yAct S) (B t) a (U N t) x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((U M t x).fst j) (covD (yAct S) (B t) j (U N t) x).snd)

end YangMillsGlobal

end
