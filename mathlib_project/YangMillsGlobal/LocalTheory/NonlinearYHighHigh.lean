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
import YangMillsGlobal.Frozen.Section7.HighHighEstimateOne
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# High–high nonlinear estimate for the Y terms

The bilinear estimate of `local:lem-nl-Y-high-high` in `Yang-Mills_Global.tex`
L9640–9655, using the post-Duhamel resonant sum and a time-weight shift for the remainder.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_nlYHighHigh_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      0 ≤ lambdaOf ϰ ∧
      2 * kappaOf ϰ ≤ reg2Of ϰ ∧
      0 ≤ (lambdaOf ϰ - 2 * kappaOf ϰ - reg2Of ϰ - thetaOf ϰ * (1 + 2 * kappaOf ϰ)) / 2
        - deltaLossOf ϰ ∧
      (1 - lambda1Of ϰ) / 2 ≤ (-lambdaOf ϰ - (-1 - 3 * kappaOf ϰ)) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (hmn : m + 4 ≤ n) : ϰ ^ n ≤ ϰ ^ m / 16 := by
    calc
      ϰ ^ n ≤ ϰ ^ (m + 4) :=
        pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) hmn
      _ = ϰ ^ m * ϰ ^ 4 := pow_add _ _ _
      _ ≤ ϰ ^ m * (1 / 2 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (pow_nonneg hϰ.1.le _)
      _ = ϰ ^ m / 16 := by ring
  have hκ : 0 ≤ ϰ ^ 64 := pow_nonneg hϰ.1.le _
  have hlam : 0 ≤ ϰ ^ 4 := pow_nonneg hϰ.1.le _
  have hθ : 0 ≤ ϰ ^ 16 := pow_nonneg hϰ.1.le _
  have hκhalf : ϰ ^ 64 ≤ 1 / 2 := by
    calc
      ϰ ^ 64 ≤ ϰ ^ (1 : ℕ) :=
        pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
      _ ≤ 1 / 2 := by simpa only [pow_one] using hϰ.2.le
  have hprod : ϰ ^ 16 * (1 + 2 * ϰ ^ 64) ≤ 2 * ϰ ^ 16 := by
    rw [mul_comm (2 : ℝ) (ϰ ^ 16)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hκhalf]) hθ
  have hκreg : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
  have hκlam : ϰ ^ 64 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hreglam : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hθlam : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hδlam : ϰ ^ 256 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hlam1 : ϰ ^ 4 ≤ ϰ ^ 2 :=
    pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
  simp only [kappaOf, reg2Of, thetaOf, lambdaOf, lambda1Of, deltaLossOf]
  exact ⟨hlam, by linarith only [hκ, hκreg],
    by linarith only [hlam, hκlam, hreglam, hθlam, hδlam, hprod],
    by linarith only [hκ, hlam1]⟩

/-- Internal (job P2; `local:lem-nl-Y-high-high` L9640–9655 for one bilinear map; proof
L9658–9686). On the resonant pairs `M ∼_θ N` (R-039 carrier: the sum of the Duhamel blocks of
the pair forcings) with `W = Wd + Wr`, both forms of high–high e1,
`Q(∇_i U_M, W_N)` and `Q(U_M, ∇_i W_N)`, satisfy
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C ‖U‖_{S^{−κ}} (‖Wd‖_{S^{1+2κ,−1−3κ}} + T^{(1−λ₁)/2} ‖Wr‖_{S^{1+ϱ₂,−λ}})`,
with the A-024 guard under a finite right-hand side. Route: one A-024 high–high e1 instance at
`(−κ, 1+2κ, −1+ϱ₂, −λ, −1−3κ)` (L9662) on `W`; `Wr` by the weight shift
`solNorm_le_rpow_mul_of_eta_le` and `solBlockNorm_mono_alpha`. The consumer instantiates the four
output maps of L8072–8080/L8142/L8179 (those of B1–B4) and `Wd = S + h`, `Wr = Y + φ_Y`. -/
theorem nlYHighHigh_bilinear_le (S : YMHSetting n 𝔤 V) :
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
          let Fleft := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (covD (yAct S) (B t) i (U v.1.1 t) x) (W v.1.2 t x)
          let Fright := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let Rhs := ENNReal.ofReal C * solNorm (yAct S) B T (-kappaOf ϰ) 0 U *
            (solNorm (yAct S) B T (1 + 2 * kappaOf ϰ) (-1 - 3 * kappaOf ϰ) Wd +
              ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) Wr)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (Fleft v) t x) +
            solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (Fright v) t x) ≤
            Rhs ∧
          (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (Fleft v) ≠ ⊤) ∧
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (Fright v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (Fleft v) t x‖) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (Fright v) t x‖)) := by
  filter_upwards [Section7Draft.high_high_estimate_one S] with C₀ hC₀
  filter_upwards [hC₀, eventually_nlYHighHigh, eventually_nlYHighHigh_exponents] with
    ϰ hhigh hparams hexponents
  rcases hexponents with ⟨hlam, hreg, hexponent, hshift⟩
  let α := -kappaOf ϰ
  let β := 1 + 2 * kappaOf ϰ
  let γ := -1 + reg2Of ϰ
  let η := -1 - 3 * kappaOf ϰ
  let ν := -lambdaOf ϰ
  let a := (α + (1 - thetaOf ϰ) * β - γ - ν + η - 1) / 2
  have ha : 0 ≤ a - deltaLossOf ϰ := by
    dsimp only [a, α, β, γ, ν, η]
    linarith only [hexponent]
  have hν : ν ≤ 0 := neg_nonpos.mpr hlam
  obtain ⟨hα, hβ, hgap, hηmin, hνmin, hην, hsum, hdiff⟩ :=
    hparams β η (Or.inl ⟨rfl, rfl⟩)
  have hγ : γ + 2 = 1 + reg2Of ϰ := by dsimp only [γ]; ring
  intro Q hQ χ hχ c hc
  obtain ⟨C, hC, hEstimate⟩ :=
    hhigh α β γ η ν c (hην.trans hν) hν hα hβ hgap hηmin hνmin hην hsum hdiff hc Q hQ χ hχ
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p q U Wd Wr hT hTmax hFlow hLoss hp hq hU hWd hWr i θ K W Pairs Fleft Fright Rhs
  have hT1 : T ≤ 1 := hTmax.trans (by norm_num)
  have hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht htj
    change Wd j t + Wr j t = 0
    rw [hWd j hj t ht htj, hWr j hj t ht htj, add_zero]
  have hWrReg : solNorm (yAct S) B T β ν Wr ≤ solNorm (yAct S) B T (1 + reg2Of ϰ) ν Wr := by
    refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
    have hβreg : β ≤ 1 + reg2Of ϰ := add_le_add le_rfl hreg
    exact (solBlockNorm_mono_alpha ν _ (Wr j) hβreg (one_le_pow₀ (by norm_num))).trans
      ((solNorm_le_iff _ _ _).1 le_rfl j hj)
  have hWrShift : solNorm (yAct S) B T β η Wr ≤
      ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
        solNorm (yAct S) B T (1 + reg2Of ϰ) ν Wr :=
    (solNorm_le_rpow_mul_of_eta_le hT hην β Wr).trans
      (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT1 hshift)) hWrReg)
  have hZ : solNorm (yAct S) B T β η W ≤
      solNorm (yAct S) B T β η Wd + ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
        solNorm (yAct S) B T (1 + reg2Of ϰ) ν Wr :=
    (solNorm_add_le β η Wd Wr).trans (add_le_add le_rfl hWrShift)
  have htime : ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ a) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT1 (by linarith only [ha]))
  have hcoeff : ENNReal.ofReal C * lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ a) ≤
      ENNReal.ofReal C := by
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ a) :=
        mul_le_mul' (mul_le_mul' le_rfl hLoss) le_rfl
      _ = ENNReal.ofReal C * (ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ a)) :=
        mul_assoc _ _ _
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal C)) htime
  have hR : ENNReal.ofReal C * lossFactor S C₀ ϰ T B * ENNReal.ofReal (T ^ a) *
        solNorm (yAct S) B T α 0 U * solNorm (yAct S) B T β η W ≤ Rhs :=
    mul_le_mul' (mul_le_mul' hcoeff le_rfl) hZ
  have hh := hEstimate (A₀ := A₀) hT hTmax hFlow hp hq hU hW i
  refine ⟨?_, fun hfinite => hh.2 (ne_top_of_le_ne_top hfinite hR)⟩
  have hbound := hh.1.trans hR
  rw [hγ] at hbound
  rw [add_comm]
  exact hbound

end YangMillsGlobal.Proofs
