/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import YangMillsGlobal.LocalTheory.LocalAssemblyProviderTwo

/-!
# Provider for the frozen anchor `covariant_local_wellposedness_v1`

This module proves `YangMillsGlobal.Proofs.covariant_local_wellposedness`, the exact
statement of the frozen anchor `YangMillsGlobal.covariant_local_wellposedness`
(`YangMillsGlobal/Frozen/Main/CovariantLocalWellposedness.lean`; A-029, R-043). It applies the
internal `Proofs.covariant_local_wellposedness_internal` (#105), which assembles the sealed
`localPropMain` with the #106 enhancement event `exists_cutoffEnhancedData_event`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Covariant local well-posedness (`main:thm-covariant-local`, L1795–1814). -/
theorem covariant_local_wellposedness (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∃ c₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c : ℝ, 0 < c ∧
        ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
          IsCylindricalWiener 𝓕 P W →
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
            {B : ℝ → Torus2 → OneFormVal 𝔤} {ρ : ℝ → ℝ},
            0 < T → T ≤ c₀ → ρ ∈ mollifierClass →
            InitialClass S (kappaOf ϰ) T A₀ H₀ →
            IsInitialClassFlow S (kappaOf ϰ) T A₀ B →
            let κ := kappaOf ϰ
            ENNReal.ofReal (T ^ (deltaLossOf ϰ)) * lossFactor S C₀ ϰ T B ≤ 1 →
            ENNReal.ofReal T * (covHolderNorm (higgsAct S) κ (-κ) T B H₀) ^ γ₀ ≤ 1 →
            ∃ E : Set Ω, MeasurableSet E ∧
              ENNReal.ofReal (1 - c⁻¹ * Real.exp (-c * T ^ (-c))) ≤ P E ∧
              ∀ ω ∈ E, ∃ (A : ℝ → TestDual (OneFormVal 𝔤)) (H : ℝ → TestDual V),
                IsContNegHolderOn (-κ) (Icc 0 T) A ∧ A 0 = A₀ ∧
                IsContNegHolderOn (-κ) (Icc 0 T) H ∧ H 0 = H₀ ∧
                IsSYMHLimitOn S κ ρ T A₀ H₀ (W ω) A H :=
  covariant_local_wellposedness_internal S

end YangMillsGlobal.Proofs

end
