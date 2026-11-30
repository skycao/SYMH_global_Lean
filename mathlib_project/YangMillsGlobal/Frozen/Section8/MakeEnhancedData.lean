/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `makeEnhancedData_v1` (see frozen-anchors.json). Do not edit.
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
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.Frozen.Section8.NoiseCovarianceTensor

/-!
# MakeEnhancedData

The enhanced data set of `local:def-enhanced-data-set` (L9263–9322) at `ε = 2^{-m}`.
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

/-- Candidate for `local:def-enhanced-data-set` (L9263–9322) at `ε = 2^{-m} ∈ 2^{-ℕ₀}`.
The two cutoff-linear families are used up to the index `m + 1`: by L7861 the actual blocks
vanish for `N ≥ 4/ε = 2^{m+2}` (`rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq`), so for them the
cap is the identity (a proof obligation). Each resonant sum `Σ_{M ∼_θ N}` runs over the
admissible resonant pairs; once one index is capped and `θ ∈ (0, 1)` only finitely many terms
are nonzero. `K0` is the curvature-free kernel `p_{Y,B}` of `Duh_{Y,B,K}`. -/
@[expose] noncomputable def makeEnhancedData (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K0 : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) : EnhancedData 𝔤 V :=
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let J : ℕ := m + 1
  let A : EnhancedAnsatz 𝔤 V := { input with
    linearConn := fun k => if k ≤ J then input.linearConn k else 0
    linearHiggs := fun k => if k ≤ J then input.linearHiggs k else 0 }
  let θ := thetaOf ϰ
  let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
      ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}
  let σ := sigmaSq ρ ε
  let b := σ + cRho ρ ε
  let I := (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ d k
  let g := fun t x => ∑ k ∈ I, A.linear k t x
  let dc := fun i k t => covD (oneFormAct S.bracket) (B t) i (A.linearConn k t)
  let dh := fun i k t =>
    covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) i (A.linearHiggs k t)
  let lb := fun (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤) t x =>
    WithLp.toLp 2 fun i : Fin 2 => (2 : ℝ) • ∑ j : Fin 2, ∑' v : Res,
      (S.bracket (q v.1.1 t x j) (dc j v.1.2 t x i - dc i v.1.2 t x j) +
        S.bracket (q v.1.1 t x i) (dc j v.1.2 t x j))
  let da := fun (U : ℕ → ℝ → Torus2 → OneFormVal 𝔤) t x =>
    ∑ i : Fin 2, ∑' v : Res, S.ρStar (U v.1.1 t x i) (dh i v.1.2 t x)
  let cov := noiseCovarianceTensor 𝔤 V
  let e := stdOrthonormalBasis ℝ Y
  { ansatz := A
    derivative :=
      { connBracket := fun t x => lb A.quadraticConn t x + b •
          WithLp.toLp 2 (fun i : Fin 2 =>
            casimirGG S (stdOrthonormalBasis ℝ 𝔤) (∑ k ∈ I, A.linearConn k t x i))
        higgsCurrentBracket := lb A.quadraticHiggsCurrent
        mixedCurrent := fun t x => WithLp.toLp 2 fun i : Fin 2 =>
          (∑' v : Res, bil S (A.quadraticMixed v.1.1 t x ⊗ₜ[ℝ] dh i v.1.2 t x)) +
          (b / 2) • casimirGV S (stdOrthonormalBasis ℝ V) (∑ k ∈ I, A.linearConn k t x i)
        connHiggs := da A.quadraticConn
        higgsCurrentHiggs := fun t x => da A.quadraticHiggsCurrent t x +
          (b / 2) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (∑ k ∈ I, A.linearHiggs k t x)
        divConnMixed := fun t x => ∑ i : Fin 2,
          ∑' v : Res, S.ρStar (dc i v.1.1 t x i) (A.quadraticMixed v.1.2 t x) }
    paracontrolled := fun i l t x =>
      (∑' v : Res,
        covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d v.1.1) g t) x ⊗ₜ[ℝ]
          covD (yAct S) (B t) l (A.linear v.1.2 t) x) -
      (if i = l then b / 4 else 0) • cov
    powerTwo := fun t x => g t x ⊗ₜ[ℝ] g t x - σ • cov
    powerThree := fun t x =>
      let u := g t x
      (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u -
        σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
          (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a) }

end YangMillsGlobal

end
