-- Frozen definition anchor `diagBlockLin_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.DiagBlock
public import YangMillsGlobal.Frozen.Setting.OneFormVal

/-! # diagBlockLin -/

public section

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- X acting diagonally on E², as a linear map (L5392). -/
@[expose] noncomputable def diagBlockLin (T : E →ₗ[ℝ] E) : OneFormVal E →ₗ[ℝ] OneFormVal E where
  toFun := diagBlock T
  map_add' w z := by
    refine PiLp.ext fun i => ?_
    simp [diagBlock]
  map_smul' c w := by
    refine PiLp.ext fun i => ?_
    simp [diagBlock]

end YangMillsGlobal

end
