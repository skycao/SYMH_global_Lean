/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.SolNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.LowHighEstimateOne
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Nonlinear estimate with a low stochastic factor

The bilinear low–high estimate and its finiteness and summability guard for
`local:lem-nl-stochastic-low` in `Yang-Mills_Global.tex` L9737–9752.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_nlStochasticLow_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let α := -kappaOf ϰ
      let β := 1 - reg1Of ϰ
      let γ := -1 + reg2Of ϰ
      let η := -1 + reg1Of ϰ - kappaOf ϰ
      let ν := -lambdaOf ϰ
      let θ := thetaOf ϰ
      ν ≤ 0 ∧
        deltaLossOf ϰ ≤ ((1 - θ) * α + β - γ - ν + η + θ - 1) / 2 ∧
        (1 - lambda1Of ϰ) / 2 ≤ (ν - η) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₀ : 0 ≤ ϰ := hϰ.1.le
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hsmall {m n : ℕ} (hmn : m + 4 ≤ n) : ϰ ^ n ≤ ϰ ^ m / 16 :=
    calc
      ϰ ^ n ≤ ϰ ^ (m + 4) := pow_le_pow_of_le_one hϰ₀ hϰ₁ hmn
      _ = ϰ ^ m * ϰ ^ 4 := pow_add _ _ _
      _ ≤ ϰ ^ m * (1 / 2 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ₀ hϰ.2.le _) (pow_nonneg hϰ₀ _)
      _ = ϰ ^ m / 16 := by ring
  have hκ : ϰ ^ 64 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hreg : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hδ : ϰ ^ 256 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hθ : 0 ≤ ϰ ^ 16 := pow_nonneg hϰ₀ _
  have hθκ : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := mul_nonneg hθ (pow_nonneg hϰ₀ _)
  have hLam : 0 ≤ ϰ ^ 4 := pow_nonneg hϰ₀ _
  have hLam₁ : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    calc
      ϰ ^ 4 = ϰ ^ 2 * ϰ ^ 2 := pow_add ϰ 2 2
      _ ≤ ϰ ^ 2 * (1 / 2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ₀ hϰ.2.le _) (pow_nonneg hϰ₀ _)
      _ = ϰ ^ 2 / 4 := by ring
  simp only [kappaOf, reg1Of, reg2Of, thetaOf, lambdaOf, lambda1Of, deltaLossOf]
  exact ⟨neg_nonpos.mpr hLam, by linarith only [hκ, hreg, hδ, hθ, hθκ, hLam],
    by linarith only [hreg, hLam, hLam₁, pow_nonneg hϰ₀ 64]⟩

/-- Internal (job P4; `local:lem-nl-stochastic-low` L9737–9752 for one bilinear map; proof
L9755–9773). On the pairs `M ≪_θ N` with the stochastic factor `U` low and `W = Wd + Wr` high,
`Q(∇_i U_M, W_N)` (low–high e1, R-039 carrier) satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C ‖U‖_{S^{−κ}} (‖Wd‖_{S^{1−ϱ₁,−1+ϱ₁−κ}} + T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with the A-024 guard. Route: one A-024 low–high e1 instance at `(−κ, 1−ϱ₁, −1+ϱ₂, −λ, −1+ϱ₁−κ)`
(L9756) on `W`; `Wr` by the weight shift `solNorm_le_rpow_mul_of_eta_le` (L9768). The consumer
takes `Q(u, w) = 𝐁(w_V ⊗ u_V)`-type maps (L8148, L8183, flipped) and `Wd = S + h`,
`Wr = R + φ_R`. -/
theorem nlStochasticLow_bilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
        ∀ i : Fin 2,
          let θ := thetaOf ϰ
          let K := yKernel q p
          let W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V := fun j t x => Wd j t x + Wr j t x
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
            (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)}
          let F := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (covD (yAct S) (B t) i (U v.1.1 t) x) (W v.1.2 t x)
          let Rhs := ENNReal.ofReal C * solNorm (yAct S) B T (-kappaOf ϰ) 0 U *
            (solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd +
              ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x) ≤ Rhs ∧
          (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)) := by
  filter_upwards [Section7Draft.low_high_estimate_one S] with C₀ hLowHigh
  filter_upwards [hLowHigh, eventually_nlLowHigh_nonres, eventually_nlStochasticLow_exponents]
    with ϰ hLowHigh hParam hExponents
  intro Q hQ χ hχ c hc
  obtain ⟨⟨hα, hβ, hβ', hγ, hη, hην, hSep⟩, _⟩ := hParam
  obtain ⟨hν, he, hShift⟩ := hExponents
  let α := -kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let γ := -1 + reg2Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let ν := -lambdaOf ϰ
  let e := ((1 - thetaOf ϰ) * α + β - γ - ν + η + thetaOf ϰ - 1) / 2
  obtain ⟨C, hC, hEstimate⟩ :=
    hLowHigh α β γ η ν c hα hβ hβ' hγ hη hην hν hSep hc Q hQ χ hχ
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p q U Wd Wr hT hT' hFlow hLoss hp hq hU hWd hWr i θ K W Pairs F Rhs
  have hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht htc
    change Wd j t + Wr j t = 0
    rw [hWd j hj t ht htc, hWr j hj t ht htc, add_zero]
  obtain ⟨hBound, hGuard⟩ := hEstimate (U := U) (W := W) hT hT' hFlow hp hq hU hW i
  have hOutputReg : γ + 2 = 1 + reg2Of ϰ := by dsimp [γ]; ring
  rw [hOutputReg] at hBound
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  have hTime : lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ e) ≤ 1 := calc
    _ ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ e) :=
      mul_le_mul_left hLoss _
    _ = ENNReal.ofReal (T ^ (-deltaLossOf ϰ + e)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    _ ≤ 1 := by
      have hNonneg : 0 ≤ -deltaLossOf ϰ + e := by linarith only [show deltaLossOf ϰ ≤ e from he]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hT hT₁ hNonneg)
  let X := solNorm (yAct S) B T α 0 U
  let Z (ζ : ℝ) (v : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V) := solNorm (yAct S) B T β ζ v
  let w := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  have hWrShift : Z η Wr ≤ w * Z ν Wr :=
    (solNorm_le_rpow_mul_of_eta_le hT hην β Wr).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hShift)) _)
  have hZ : Z η W ≤ Z η Wd + w * Z ν Wr :=
    (solNorm_add_le β η Wd Wr).trans (add_le_add_right hWrShift _)
  have hR : ENNReal.ofReal C * lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ e) * X * Z η W ≤
      Rhs := calc
    _ = ENNReal.ofReal C * (lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ e)) * X * Z η W := by
      rw [mul_assoc (ENNReal.ofReal C)]
    _ ≤ ENNReal.ofReal C * 1 * X * (Z η Wd + w * Z ν Wr) :=
      mul_le_mul' (mul_le_mul_left (mul_le_mul_right hTime _) _) hZ
    _ = Rhs := by rw [mul_one]
  exact ⟨hBound.trans hR, fun hFinite => hGuard (ne_top_of_le_ne_top hFinite hR)⟩

end YangMillsGlobal.Proofs

end
