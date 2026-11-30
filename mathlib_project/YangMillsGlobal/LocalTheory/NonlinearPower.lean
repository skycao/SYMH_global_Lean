/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Section8.NoiseCovarianceTensor

import YangMillsGlobal.LocalTheory.NonlinearPowerAlgebra
import YangMillsGlobal.LocalTheory.NonlinearPowerRemainder
import YangMillsGlobal.LocalTheory.NonlinearPowerStochastic
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Nonlinear power estimate

The cubic self-map bound in `Yang-Mills_Global.tex` §8.5 (L9904–9929, L9968–10024).
The Wick expansion combines the stochastic terms with the mixed and cubic remainder
terms after subtracting the deterministic cube.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (job P7c assembly; `local:lem-nl-power` L9903–9920 and `local:rem-nl-power`
L9922–9929 for one linear `T3`). With `g, w, s, Ξ, Wn` as in P7b/P7c, the power forcing
`T3(wick3(g + w)) − T3(s⊗s⊗s)` satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} (Ξ + T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}}) (Ξ + Wn)²`,
the shape of L9917–9919 with `Ξ` in place of `|||Ξ|||`, `‖Wd‖` in place of the initial-data
term and the stronger `T^{(1−λ₁)/2}`. Route: `wickCubic_expand` (as functions), `nlNorm_add_le`
twice, P7b (b1, b2) and P7c, then
`Ξ³ + Ξ² Wn + (‖U‖ + T^{1/2}‖Wr‖) Wn² ≤ 3 (Ξ + T^{1/2}‖Wr‖)(Ξ + Wn)²`
(`‖U‖ ≤ Ξ`). The consumer identifies each printed summand of `local:eq-nl-power` with
`T3_i(wick3(Ψ + W)) − T3_i(S⊗S⊗S)` for an explicit `T3_i` (renormalisation algebra; landed
pieces: `bracket_cubic_counterterm_decomp`, `sum_bracket_wick_contractions_eq_casimirGG`,
`sum_inner_wick_contractions_eq_finrank_add_two_smul`). -/
theorem nlPower_trilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → Y} (σ : ℝ) (J : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
          let κ := kappaOf ϰ
          let r := ENNReal.ofReal (rOf ϰ)
          let e := stdOrthonormalBasis ℝ Y
          let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let wick3 : Y → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun u =>
            (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u -
              σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
                (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
          let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
          let w : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let s : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Wd j t x
          let Ξ := modSolNorm (yAct S) B ϰ T (-κ) U +
            timeRegLrENorm T (-κ) r
                (fun t x => g t x ⊗ₜ[ℝ] g t x - σ • noiseCovarianceTensor 𝔤 V) ^ (1 / 2 : ℝ) +
            timeRegLrENorm T (-3 * κ / 2) r (fun t x => wick3 (g t x)) ^ (1 / 3 : ℝ)
          let Wrn := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          let Wn := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Wrn
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 (wick3 (g t x + w t x)) -
                T3 ((s t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (Ξ + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Wrn) * (Ξ + Wn) ^ 2 := by
  filter_upwards [nlPowerStochastic_le S, nlPowerRemainder_le S] with C₀ hStoch hRem
  filter_upwards [hStoch, hRem] with ϰ hStoch hRem
  intro T3 χ hχ c hc
  obtain ⟨Cb, hCb, boundStoch⟩ := hStoch T3 χ hχ c hc
  obtain ⟨Cr, hCr, boundRem⟩ := hRem T3 χ hχ c hc
  refine ⟨Cb + Cb + Cr, add_pos (add_pos hCb hCb) hCr, ?_⟩
  intro T A₀ B p k U Wd Wr σ J hT hTmax hFlow hLoss hp hk hWd hWr
    κ r e cap wick3 g w s Ξ Wrn Wn
  let K := yKernel k p
  let α := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let N := nlNorm (yAct S) B K χ T α ν
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let D := ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Wrn
  let Un := modSolNorm (yAct S) B ϰ T (-κ) U
  let X := Ξ + D
  let Z := Ξ + Wn
  let P₂ : ℝ → Torus2 → Y ⊗[ℝ] Y := fun t x =>
    g t x ⊗ₜ[ℝ] g t x - σ • noiseCovarianceTensor 𝔤 V
  let sym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y → Y := fun z =>
    T3 z + T3 (TensorProduct.rightComm ℝ Y Y Y z) +
      T3 ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
  let f (a b c : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :=
    T3 ((a t x ⊗ₜ[ℝ] b t x) ⊗ₜ[ℝ] c t x)
  let F₁ : ℝ → Torus2 → Y := fun t x => T3 (wick3 (g t x))
  let F₂ : ℝ → Torus2 → Y := fun t x => sym (P₂ t x ⊗ₜ[ℝ] w t x)
  let F₃ := f g w w + f w g w + f w w g + (f w w w - f s s s)
  have hDecomp :
      (fun t x => T3 (wick3 (g t x + w t x)) - T3 ((s t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x)) =
        F₁ + F₂ + F₃ := by
    funext t x
    exact (wickCubic_expand σ T3 (g t x) (w t x) (s t x)).trans (add_assoc _ _ _)
  have hStoch :
      N F₁ ≤ ENNReal.ofReal Cb * Q * Ξ ^ 3 ∧ N F₂ ≤ ENNReal.ofReal Cb * Q * Ξ ^ 2 * Wn :=
    boundStoch σ J hT hTmax hFlow hLoss hp hk hWd hWr
  have hRem : N F₃ ≤ ENNReal.ofReal Cr * Q * (Un + D) * Wn ^ 2 :=
    boundRem J hT hTmax hFlow hLoss hp hk hWd hWr
  have hUn : Un ≤ Ξ :=
    (self_le_add_right _ _).trans (self_le_add_right _ _)
  have hΞX : Ξ ≤ X := self_le_add_right _ _
  have hΞZ : Ξ ≤ Z := self_le_add_right _ _
  have hWZ : Wn ≤ Z := self_le_add_left _ _
  have hCube : Ξ ^ 3 ≤ X * Z ^ 2 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
    exact mul_le_mul' hΞX (pow_le_pow_left' hΞZ 2)
  have hMixed : Ξ ^ 2 * Wn ≤ X * Z ^ 2 := by
    rw [pow_two Ξ, pow_two Z, mul_assoc]
    exact mul_le_mul' hΞX (mul_le_mul' hΞZ hWZ)
  have hRemainder : (Un + D) * Wn ^ 2 ≤ X * Z ^ 2 :=
    mul_le_mul' (add_le_add hUn le_rfl) (pow_le_pow_left' hWZ 2)
  change N (fun t x => _) ≤ ENNReal.ofReal (Cb + Cb + Cr) * Q * X * Z ^ 2
  rw [hDecomp]
  calc
    N (F₁ + F₂ + F₃) ≤ (N F₁ + N F₂) + N F₃ :=
      (nlNorm_add_le K χ α ν _ _).trans
        (add_le_add (nlNorm_add_le K χ α ν F₁ F₂) le_rfl)
    _ ≤ (ENNReal.ofReal Cb * Q * Ξ ^ 3 + ENNReal.ofReal Cb * Q * Ξ ^ 2 * Wn) +
        ENNReal.ofReal Cr * Q * (Un + D) * Wn ^ 2 :=
      add_le_add (add_le_add hStoch.1 hStoch.2) hRem
    _ ≤ (ENNReal.ofReal Cb * Q * (X * Z ^ 2) + ENNReal.ofReal Cb * Q * (X * Z ^ 2)) +
        ENNReal.ofReal Cr * Q * (X * Z ^ 2) := by
      rw [mul_assoc (ENNReal.ofReal Cb * Q) (Ξ ^ 2) Wn,
        mul_assoc (ENNReal.ofReal Cr * Q) (Un + D) (Wn ^ 2)]
      exact add_le_add (add_le_add (mul_le_mul' le_rfl hCube) (mul_le_mul' le_rfl hMixed))
        (mul_le_mul' le_rfl hRemainder)
    _ = _ := by
      simp only [ENNReal.ofReal_add (add_nonneg hCb.le hCb.le) hCr.le,
        ENNReal.ofReal_add hCb.le hCb.le, add_mul, mul_assoc]

end YangMillsGlobal.Proofs

end
