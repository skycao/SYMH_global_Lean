module

-- Frozen definition anchor `Modified_Input_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.Section11.TestedWienerPath
public import YangMillsGlobal.Frozen.Noise.NoiseSpace

/-! # Input -/

@[expose] public section

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; L14227–14238). The ordinary tested-path input at a modified restart. -/
abbrev Input (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ) :=
  RestartState S ϰ a ε δ γ₀ × TestedWienerPath Noise

end YangMillsGlobal.Modified

end
