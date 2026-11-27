module

-- Frozen definition anchor `modWindowNoise_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Noise.NoiseSpace

/-! # modWindowNoise -/

public section

namespace YangMillsGlobal

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Internal (#98; TeX L14169–14258). The noise restarted at time `h`. -/
@[expose] noncomputable def modWindowNoise (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (h : ℝ) :
    ℝ → TestDual (NoiseSpace 𝔤 V) :=
  fun s => w (h + s) - w h

end YangMillsGlobal

end
