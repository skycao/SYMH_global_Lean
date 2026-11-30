/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modWindowP_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.Prepared

/-! # modWindowP -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V}

/-- Internal (#98; TeX L14169–14258). The Higgs kernel shifted to start at time `h`. -/
@[expose] noncomputable def modWindowP (d : Prepared S) (h : ℝ) :
    ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V :=
  fun s y t x => d.p (h + s) y (h + t) x

end YangMillsGlobal

end
