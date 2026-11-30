/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `paracontrolled_estimate_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.IsAdRelated
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.TensorNlSeminorm
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
import YangMillsGlobal.Proofs.Section8.ParacontrolledEstimate

/-!
# ParacontrolledEstimate

Statement of `local:prop-paracontrolled` in `Yang-Mills_Global.tex` L10078–10092 at
`ε = 2^{-m}`, for an explicit basis of equivariant tensor projections (R-035) and generic
ansatz blocks.
Approved in `formalization/RULINGS.md#A-028`; interpretation `#R-042`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal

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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section8.paracontrolled_estimate S b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
