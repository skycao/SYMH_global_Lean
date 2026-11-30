/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsLinearLimit_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum

/-! # IsLinearLimit -/

public section

open Filter Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Represented cutoff sums converge on the closed slab. -/
@[expose] def IsLinearLimit (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel Conn) (p : Kernel V)
    (w : ℝ → TestDual Noise) (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) : Prop :=
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) U ∧ U 0 = 0 ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Z ∧ Z 0 = 0 ∧
  ∃ (A : ℕ → ℝ → TestDual Conn) (H : ℕ → ℝ → TestDual V),
    (∀ m, A m 0 = 0 ∧ H m 0 = 0 ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) (A m) ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) (H m) ∧
      ∀ t ∈ Ioc 0 T,
        IsRepresentedBy (A m t) (fun x => (cutoffLinearSum T χ ρ q p w m t x).fst) ∧
        IsRepresentedBy (H m t) (fun x => (cutoffLinearSum T χ ρ q p w m t x).snd)) ∧
    TendstoNegHolderUniformlyOn (-kappaOf ϰ) (Icc 0 T) A U atTop ∧
    TendstoNegHolderUniformlyOn (-kappaOf ϰ) (Icc 0 T) H Z atTop

end YangMillsGlobal

end
