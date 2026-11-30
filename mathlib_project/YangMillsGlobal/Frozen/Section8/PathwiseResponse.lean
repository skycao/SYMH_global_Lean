/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `pathwiseResponse_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral

/-! # Pathwise response of a source kernel -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The response to the time derivative of `w` on `(0,t]`, using the right limit at zero
of the positive lower-cutoff integrals as in `IsNoiseApprox`. At `t ≤ 0` the response is
zero. At positive times where the limit fails, `limUnder` returns a default value. -/
@[expose] noncomputable def pathwiseResponse (w : ℝ → TestDual E)
    (K : ℝ → Torus2 → E →L[ℝ] E) (t : ℝ) : E :=
  if 0 < t then limUnder (𝓝[>] (0 : ℝ)) (fun r => noisePathIntegral w K r t) else 0

end YangMillsGlobal

end
