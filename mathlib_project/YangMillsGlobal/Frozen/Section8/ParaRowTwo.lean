/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `paraRowTwo_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Section8.BlockSum
public import YangMillsGlobal.Frozen.Section8.LinDeriv
public import YangMillsGlobal.Frozen.Section8.ResonantPairs
public import YangMillsGlobal.Frozen.Section8.XHiggsOp
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # paraRowTwo -/

public section

namespace YangMillsGlobal

open scoped TensorProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The second connection paracontrolled forcing and its counterterm (L8139–8140). -/
@[expose] noncomputable def paraRowTwo (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (cst : ℝ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun k : Fin 2 =>
    (2 : ℝ) • (∑' v : ResonantPairs T θ,
      bil S ((xHiggsOp S B T θ J g W K χ v.1.1 t x).snd ⊗ₜ[ℝ] (linDeriv S B g k v.1.2 t x).snd)) +
    cst • casimirGV S (stdOrthonormalBasis ℝ V) ((blockSum T W t x).fst k)) : OneFormVal 𝔤)

end YangMillsGlobal

end
