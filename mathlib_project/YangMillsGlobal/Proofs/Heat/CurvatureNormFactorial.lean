/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-!
# Provider for the frozen anchor `curvature_norm_factorial_v1`

Registered provider of the SEALED anchor `YangMillsGlobal.curvature_norm_factorial`
(`YangMillsGlobal/Frozen/Heat/CurvatureNormFactorial.lean`; A-031, R-045). The proof applies
landed internal
lemmas, as checked in the final #101 packet. As for every provider, no module other than the
frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.Heat

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem curvature_norm_factorial (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → IsYMFlowOn S (Ioc 0 T) B →
      let F := fun r => curvature S (B r)
      let F₀ := curvNorm S B F 0 T 0
      curvNorm S B F 0 T k ≤ ENNReal.ofReal C * (F₀ + F₀ ^ (k + 1).factorial) := by
  exact exists_curvNorm_curvature_le_factorial S k

end YangMillsGlobal.Proofs.Heat

end
