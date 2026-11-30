/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsDeterministicSystemSol_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HasUniformZeroInitialTrace
public import YangMillsGlobal.Frozen.Section5.HasWeakInitialTrace
public import YangMillsGlobal.Frozen.Section5.HiggsCube

/-! # Classical solutions of the shifted deterministic system -/

@[expose] public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The §5 system in the printed shifted-connection form (L6706–6711): `C` solves the
background DeTurck equation with zero initial trace, and `H` solves the shifted Higgs
equation with initial datum `H₀`, both classically on (0, T]. -/
def IsDeterministicSystemSol (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (H₀ : TestDual V) : Prop :=
  0 < T ∧
    IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C ∧
    IsClassicalSolOn (fun t φ x => deterministicHiggsOperator S (B t) (C t) φ x - higgsCube (φ x))
      (Ioc 0 T) H ∧
    HasUniformZeroInitialTrace T C ∧ HasWeakInitialTrace T H H₀

end YangMillsGlobal

end
