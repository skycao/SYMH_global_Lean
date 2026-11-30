/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `countertermRowForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # countertermRowForcing -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The counterterm forcing (L8159 and L8189) has `−(1/8π) Cov^𝔤_V(u)` on `𝔤²`
and `−𝖬 φ_u` on `V`. -/
@[expose] noncomputable def countertermRowForcing (S : YMHSetting n 𝔤 V) (u : ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (-(1 / (8 * Real.pi)) : ℝ) • casimirGV S (stdOrthonormalBasis ℝ V) ((u t x).fst a)) :
        OneFormVal 𝔤) +
    yInr (-(S.mass (u t x).snd))

end YangMillsGlobal

end
