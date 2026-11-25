-- Frozen definition anchor `matrixOf_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # YMHSetting.matrixOf -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- Ambient matrix of a gauge-group element (pointwise `gaugeMatrix`). -/
@[expose] def matrixOf (k : S.G) : Matrix (Fin n) (Fin n) ℝ :=
  ((k : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

end YMHSetting

end YangMillsGlobal

end
