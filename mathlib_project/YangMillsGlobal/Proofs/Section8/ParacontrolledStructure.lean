/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedData

import YangMillsGlobal.LocalTheory.ParacontrolledStructure

/-!
# Provider for the frozen anchor `paracontrolled_structure_v1`

This module provides
`YangMillsGlobal.Proofs.Section8.paracontrolled_structure`,
the exact statement of the frozen anchor
`YangMillsGlobal.paracontrolled_structure`
(`YangMillsGlobal/Frozen/Section8/ParacontrolledStructure.lean`; A-028, R-042).
The proof is delegated to the internal theorem in `LocalTheory/ParacontrolledStructure.lean` (#105).

Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for
every provider, no module other than the frozen anchor imports this module; consumers use the
sealed export `YangMillsGlobal.paracontrolled_structure` or the internal
`YangMillsGlobal.Proofs.paracontrolled_structure_internal`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal.Proofs.Section8

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)


theorem paracontrolled_structure (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j : ℕ}
            {W g : ℕ → ℝ → Torus2 → Y} (J : ℕ),
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ d j →
            (∀ l, lowDyadicScale T ≤ d l →
              ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d l) ^ 2 → W l t = 0) →
            ∀ i : Fin 2,
              let A := yAct S
              let θ := thetaOf ϰ
              let cap := (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ d k
              let G := fun t x => ∑ k ∈ cap, g k t x
              let Wsum := fun t x => ∑' l : {l : ℕ // lowDyadicScale T ≤ d l}, W l t x
              let F := fun t x => ∑ k ∈ cap,
                ∑ l ∈ (Finset.range (k + 1)).filter (fun l =>
                    lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ)),
                  Q (W l t x) (covD A (B t) i (g k t) x)
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) *
                  ‖dyadicDuhamel (yKernel q p) χ (d j) F t x -
                    Q (Wsum t x) (covD A (B t) i (dyadicDuhamel (yKernel p' p) χ (d j) G t) x)‖ₑ) ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) *
                  solNorm A B T (1 - reg1Of ϰ) η W *
                  modSolNorm A B ϰ T (-kappaOf ϰ) (fun k => if k ≤ J then g k else 0) :=
  by exact YangMillsGlobal.Proofs.paracontrolled_structure_internal S

end YangMillsGlobal.Proofs.Section8

end
