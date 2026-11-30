/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `pairKernel_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# Pairing a distribution with an operator-valued kernel (frozen)

Source: `Yang-Mills_Global.tex` L1696–1697 (the y-integrals of
`main:def-gauge covariant-approximation-space-time-white-noise`); R-028 (2).
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

open Classical in
/-- The pairing "∫_{𝕋²} K(y) u(y) dy" of an E-valued distribution u with an End(E)-valued
kernel K (R-028 (2)): Σ_{a,b} ⟨u(k_{ba}), e_a⟩ e_b, where k_{ba}(y) = ⟨e_b, K(y) e_a⟩ and (e_a)
is the standard orthonormal basis of E. A matrix entry that is not a smooth test function
contributes 0; the kernels this is used with are smooth on the relevant domain. -/
noncomputable def pairKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : TestDual E) (K : Torus2 → E →L[ℝ] E) : E :=
  ∑ a, ∑ b,
    (if h : (fun y => inner ℝ (stdOrthonormalBasis ℝ E b) (K y (stdOrthonormalBasis ℝ E a)))
        ∈ testFunctions
      then inner ℝ (u ⟨_, h⟩) (stdOrthonormalBasis ℝ E a) else 0) •
      stdOrthonormalBasis ℝ E b

end YangMillsGlobal

end
