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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.HighHighEstimateTwo
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Nonlinear total-derivative estimate

The resonant total derivative for one equivariant bilinear map in
`Yang-Mills_Global.tex` L9697–9711. The high–high estimate acts on the sum of the
deterministic and remainder blocks. Lowering the remainder regularity supplies its time gain.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_nlTotalDerivative_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      -lambdaOf ϰ ≤ 0 ∧ lambda1Of ϰ ≤ 1 ∧
      (1 - lambda1Of ϰ) / 2 ≤ (1 - reg1Of ϰ - lambdaOf ϰ + kappaOf ϰ) / 2 ∧
      deltaLossOf ϰ ≤
        (-kappaOf ϰ + (1 - thetaOf ϰ) * (lambdaOf ϰ - kappaOf ϰ) - reg2Of ϰ) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall (m n : ℕ) (hmn : m + 4 ≤ n) : ϰ ^ n ≤ ϰ ^ m / 16 := by
    calc
      ϰ ^ n ≤ ϰ ^ (m + 4) :=
        pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) hmn
      _ = ϰ ^ m * ϰ ^ 4 := pow_add _ _ _
      _ ≤ ϰ ^ m * (1 / 2 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (pow_nonneg hϰ.1.le _)
      _ = ϰ ^ m / 16 := by ring
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hlam1 : 0 < ϰ ^ 2 := pow_pos hϰ.1 _
  have hκ : 0 ≤ ϰ ^ 64 := pow_nonneg hϰ.1.le _
  have hkappaLam := hsmall 4 64 (by decide)
  have hregLam := hsmall 4 32 (by decide)
  have hdeltaLam := hsmall 4 256 (by decide)
  have hθ : ϰ ^ 16 ≤ 1 / 16 := by simpa only [pow_zero] using hsmall 0 16 (by decide)
  have hthetaLam : ϰ ^ 16 * ϰ ^ 4 ≤ ϰ ^ 4 / 16 := by
    linarith only [mul_le_mul_of_nonneg_right hθ hlam.le]
  have hθκ : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := by positivity
  have hquarter : ϰ ^ 2 ≤ 1 / 4 := by
    calc
      ϰ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
      _ = 1 / 4 := by norm_num
  have hlamQuarter : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    linarith only [mul_le_mul_of_nonneg_left hquarter hlam1.le]
  simp only [lambdaOf, lambda1Of, reg1Of, reg2Of, kappaOf, deltaLossOf, thetaOf]
  exact ⟨neg_nonpos.mpr hlam.le, hquarter.trans (by norm_num),
    by linarith only [hregLam, hlamQuarter, hκ, hlam1],
    by linarith only [hkappaLam, hregLam, hdeltaLam, hthetaLam, hθκ, hlam]⟩

/-- Internal (job P3; `local:lem-nl-total-derivative` L9697–9711 for one bilinear map; proof
L9714–9732). On the resonant pairs with `W = Wd + Wr`, the total derivative
`∇_i Q(U_M, W_N)` (high–high e2, R-039 carrier) satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C ‖U‖_{S^{−κ}} (‖Wd‖_{S^{λ−κ,−λ}} + T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with the A-024 guard. Route: one A-024 high–high e2 instance at `(−κ, λ−κ, −1+ϱ₂, −λ, −λ)`
(L9716) on `W`; `Wr` by A-019 `sol_different_regularities_weights_v1` (L9726–9729). The
consumer instantiates the four maps of L8145/L8180 with `Wd = S + h`, `Wr = R + φ_R`. -/
theorem nlTotalDerivative_bilinear_le (S : YMHSetting n 𝔤 V) :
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
            ¬ ((2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)) ∧
            ¬ ((2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ))}
          let F := fun (v : Pairs) (t : ℝ) =>
            covD (yAct S) (B t) i (fun x => Q (U v.1.1 t x) (W v.1.2 t x))
          let Rhs := ENNReal.ofReal C * solNorm (yAct S) B T (-kappaOf ϰ) 0 U *
            (solNorm (yAct S) B T (lambdaOf ϰ - kappaOf ϰ) (-lambdaOf ϰ) Wd +
              ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x) ≤ Rhs ∧
          (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)) := by
  filter_upwards [Section7Draft.high_high_estimate_two S] with C₀ hHH
  filter_upwards [hHH, eventually_nlTotalDerivative, eventually_nlTotalDerivative_exponents]
    with ϰ hHH hparams hexponents
  rcases hparams with ⟨hα, ⟨hβpos, hβone⟩, hη, hgap⟩
  rcases hexponents with ⟨hηzero, hlam1, hremainder, hlossExp⟩
  let β := lambdaOf ϰ - kappaOf ϰ
  let η := -lambdaOf ϰ
  let γ := -1 + reg2Of ϰ
  let e := (-kappaOf ϰ + (1 - thetaOf ϰ) * β - γ - η + η - 1) / 2
  have hαη : β + η ≤ (1 - reg1Of ϰ) + η := by
    dsimp only [β, η]
    linarith only [hremainder, hlam1]
  have he : deltaLossOf ϰ ≤ e := by
    dsimp only [e, γ, η, β]
    linarith only [hlossExp]
  intro Q hQ χ hχ c hc
  obtain ⟨C, hCpos, hC⟩ :=
    hHH (-kappaOf ϰ) β γ η η c hηzero hηzero hα hβpos hβone hη le_rfl hgap hc Q hQ χ hχ
  obtain ⟨D, hD⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := NoiseSpace 𝔤 V) hηzero hηzero hαη le_rfl hc
  let M : ℝ := max 1 D
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * M, mul_pos hCpos hM, ?_⟩
  intro T A₀ B p q U Wd Wr hT hTsmall hflow hloss hp hq hU hWd hWr i
  have hTone : T ≤ 1 := hTsmall.trans (by norm_num)
  let W := Wd + Wr
  have hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht htc
    change Wd j t + Wr j t = 0
    rw [hWd j hj t ht htc, hWr j hj t ht htc, add_zero]
  have h := hC (W := W) hT hTsmall hflow hp hq hU hW i
  let X := solNorm (yAct S) B T (-kappaOf ϰ) 0 U
  let Zd := solNorm (yAct S) B T β η Wd
  let Zr := solNorm (yAct S) B T (1 - reg1Of ϰ) η Wr
  let P := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  have hshift : (1 - reg1Of ϰ) + η - (β + η) = 1 - reg1Of ϰ - lambdaOf ϰ + kappaOf ϰ := by
    dsimp only [β, η]
    ring
  have hpShift : ENNReal.ofReal (T ^ (((1 - reg1Of ϰ) + η - (β + η)) / 2)) ≤ P := by
    rw [hshift]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hTone hremainder)
  have hWrBound : solNorm (yAct S) B T β η Wr ≤ ENNReal.ofReal D * P * Zr := by
    refine (solNorm_le_iff β η Wr).2 fun j hj => ?_
    have hblock := hD (yAct S) B T j (Wr j) hT hTsmall hj
      (fun t ht htc => hWr j hj t (Ioc_subset_Icc_self ht) htc)
    refine hblock.trans (mul_le_mul' (mul_le_mul_right hpShift _) ?_)
    exact (solNorm_le_iff (1 - reg1Of ϰ) η Wr).1 le_rfl j hj
  have hMone : 1 ≤ ENNReal.ofReal M := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) D)
  have hMD : ENNReal.ofReal D ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_right 1 D)
  have hWBound : solNorm (yAct S) B T β η W ≤ ENNReal.ofReal M * (Zd + P * Zr) := by
    calc
      _ ≤ Zd + ENNReal.ofReal D * P * Zr :=
        (solNorm_add_le (act := yAct S) (B := B) (T := T) β η Wd Wr).trans
          (add_le_add_right hWrBound Zd)
      _ ≤ ENNReal.ofReal M * Zd + ENNReal.ofReal M * (P * Zr) := by
        refine add_le_add ((one_mul Zd).symm.le.trans (mul_le_mul_left hMone Zd)) ?_
        rw [mul_assoc]
        exact mul_le_mul_left hMD (P * Zr)
      _ = _ := (mul_add _ _ _).symm
  have hLossPower : lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ e) ≤ 1 := by
    calc
      _ ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ e) :=
        mul_le_mul_left hloss _
      _ = ENNReal.ofReal (T ^ (-deltaLossOf ϰ + e)) := by
        rw [Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      _ ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hT hTone
          (show 0 ≤ -deltaLossOf ϰ + e by linarith only [he])
  have hR :
      ENNReal.ofReal C * lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ e) * X *
        solNorm (yAct S) B T β η W ≤ ENNReal.ofReal (C * M) * X * (Zd + P * Zr) := by
    rw [mul_assoc (ENNReal.ofReal C), ENNReal.ofReal_mul hCpos.le]
    calc
      _ ≤ ENNReal.ofReal C * 1 * X * (ENNReal.ofReal M * (Zd + P * Zr)) :=
        mul_le_mul' (mul_le_mul_left (mul_le_mul_right hLossPower _) _) hWBound
      _ = _ := by
        rw [mul_one]
        ac_rfl
  have hγ : γ + 2 = 1 + reg2Of ϰ := by
    dsimp only [γ]
    ring
  refine ⟨?_, fun hfin => h.2 (ne_top_of_le_ne_top hfin hR)⟩
  simpa only [hγ] using! h.1.trans hR

end YangMillsGlobal.Proofs

end
