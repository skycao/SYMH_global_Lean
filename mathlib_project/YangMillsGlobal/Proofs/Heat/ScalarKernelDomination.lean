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
# Provider for the frozen anchor `scalar_kernel_domination_posSource_v1`

Registered provider of the SEALED anchor `YangMillsGlobal.scalar_kernel_domination_posSource`
(`YangMillsGlobal/Frozen/Heat/ScalarKernelDomination.lean`; A-031, R-045). The proof applies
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

theorem scalar_kernel_domination_posSource
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y x : Torus2) :
    ‖p s y t x‖ ≤ torusHeatKernel (t - s) (x - y) := by
  exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hs hst ht
    (fun r hr => (contDiff_torusLift_slice hB.1
      ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le (by simp)) y x

end YangMillsGlobal.Proofs.Heat

end
