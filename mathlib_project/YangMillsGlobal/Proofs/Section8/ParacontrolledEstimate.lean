/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.TensorNlSeminorm

import YangMillsGlobal.LocalTheory.ParacontrolledEstimate

/-!
# Provider for the frozen anchor `paracontrolled_estimate_v1`

Re-exports the internal proof of `local:prop-paracontrolled` at
`YangMillsGlobal.Proofs.Section8.paracontrolled_estimate` with the frozen statement
(`YangMillsGlobal/Frozen/Section8/ParacontrolledEstimate.lean`, A-028, R-042).

Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for
every provider, no module other than the frozen anchor imports this module; consumers use the
sealed export `YangMillsGlobal.paracontrolled_estimate` or the internal
`YangMillsGlobal.Proofs.paracontrolled_estimate_internal`.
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

theorem paracontrolled_estimate (S : YMHSetting n 𝔤 V)
    {ι : Type*} (b : Module.Basis ι ℝ (equivariantTensorProjections S)) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
            {ρ : ℝ → ℝ} (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {W : ℕ → ℝ → Torus2 → Y},
            ρ ∈ mollifierClass →
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            (∀ j, lowDyadicScale T ≤ d j →
              ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d j) ^ 2 → W j t = 0) →
            ∀ i l : Fin 2,
              let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
              let KF := yKernel q p
              let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
              let θ := thetaOf ϰ
              let g := D.ansatz.linear
              let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ d k
              let F := fun t x => ∑ k ∈ cap,
                ∑ l' ∈ (Finset.range (k + 1)).filter (fun l' =>
                    lowDyadicScale T ≤ d l' ∧ d l' ≤ (d k) ^ (1 - θ)),
                  Q (W l' t x) (covD (yAct S) (B t) i (g k t) x)
              let Wsum := fun t x => ∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, W j t x
              let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
                ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}
              let e := stdOrthonormalBasis ℝ Y
              let f := fun t x => (∑' v : Res,
                  dyadicDuhamel KF χ (d v.1.1) F t x ⊗ₜ[ℝ]
                    covD (yAct S) (B t) l (g v.1.2 t) x) -
                (if i = l then (sigmaSq ρ ε + cRho ρ ε) / 4 else 0) •
                  ∑ a, Q (Wsum t x) (e a) ⊗ₜ[ℝ] e a
              tensorNlSeminorm S B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) b f ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
                  (enhancedDataSize S B ϰ T D) ^ 2 :=
  by exact YangMillsGlobal.Proofs.paracontrolled_estimate_internal S b

end YangMillsGlobal.Proofs.Section8

end
