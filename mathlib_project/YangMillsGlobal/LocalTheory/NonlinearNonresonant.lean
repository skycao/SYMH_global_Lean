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
public import YangMillsGlobal.Frozen.Local.ModSolNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Params.ROf
import YangMillsGlobal.Frozen.Section7.LowHighEstimateTwo
import YangMillsGlobal.Frozen.Section7.HighLowEstimate
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Nonresonant nonlinear estimate

The bilinear estimate for the union of the low–high and high–low sectors, with its per-pair
finiteness and absolute summability guard, for `local:lem-nl-nonres` in
`Yang-Mills_Global.tex` L9781–9825.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_nlNonres_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let α := -kappaOf ϰ
      let β := 1 - reg1Of ϰ
      let γ := -1 + reg2Of ϰ
      let η := -1 + reg1Of ϰ - kappaOf ϰ
      let ν := -lambdaOf ϰ
      let θ := thetaOf ϰ
      ν ≤ 0 ∧
        deltaLossOf ϰ ≤ ((1 - θ) * α + β - γ - ν + η - 1) / 2 ∧
        deltaLossOf ϰ + 1 / rOf ϰ + kappaOf ϰ ≤
          (-γ - ν + η + α) / 2 - (1 - θ) / (2 * θ) * (1 - α - β) ∧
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
  have hr : ϰ ^ 128 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hθ : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have hθκ : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := mul_nonneg hθ.le (pow_nonneg hϰ₀ _)
  have hLam : 0 ≤ ϰ ^ 4 := pow_nonneg hϰ₀ _
  have hLam₁ : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    calc
      ϰ ^ 4 = ϰ ^ 2 * ϰ ^ 2 := pow_add ϰ 2 2
      _ ≤ ϰ ^ 2 * (1 / 2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ₀ hϰ.2.le _) (pow_nonneg hϰ₀ _)
      _ = ϰ ^ 2 / 4 := by ring
  simp only [kappaOf, reg1Of, reg2Of, thetaOf, lambdaOf, lambda1Of, deltaLossOf, rOf, zpow_neg,
    zpow_ofNat, div_inv_eq_mul, one_mul]
  refine ⟨neg_nonpos.mpr hLam, by linarith only [hκ, hreg, hδ, hθκ, hLam], ?_,
    by linarith only [hreg, hLam, hLam₁, pow_nonneg hϰ₀ 64]⟩
  have hratioReg : ϰ ^ 32 / ϰ ^ 16 = ϰ ^ 16 :=
    (div_eq_iff hθ.ne').2 (pow_add ϰ 16 16)
  have hratioκ : ϰ ^ 64 / ϰ ^ 16 = ϰ ^ 48 :=
    (div_eq_iff hθ.ne').2 (by rw [← pow_add])
  have hratio : (ϰ ^ 64 + ϰ ^ 32) / ϰ ^ 16 = ϰ ^ 48 + ϰ ^ 16 := by
    rw [add_div, hratioκ, hratioReg]
  rw [show 1 - -ϰ ^ 64 - (1 - ϰ ^ 32) = ϰ ^ 64 + ϰ ^ 32 by ring,
    ← div_div, div_mul_eq_mul_div, mul_div_assoc, hratio]
  have hcross : (1 - ϰ ^ 16) / 2 * (ϰ ^ 48 + ϰ ^ 16) ≤ (ϰ ^ 48 + ϰ ^ 16) / 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) * (ϰ ^ 48 + ϰ ^ 16) :=
        mul_le_mul_of_nonneg_right (by linarith only [hθ]) (by positivity)
      _ = _ := by ring
  have hratioκ' : ϰ ^ 48 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hθ' : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  linarith only [hcross, hratioκ', hθ', hκ, hδ, hr, hLam]

private theorem nlNonres_loss_mul_rpow_le_one {T δ e : ℝ} {L : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hLoss : L ≤ ENNReal.ofReal (T ^ (-δ))) (he : δ ≤ e) :
    L * ENNReal.ofReal (T ^ e) ≤ 1 := calc
  _ ≤ ENNReal.ofReal (T ^ (-δ)) * ENNReal.ofReal (T ^ e) := mul_le_mul_left hLoss _
  _ = ENNReal.ofReal (T ^ (-δ + e)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
  _ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith only [he] : 0 ≤ -δ + e))

private theorem nlNonres_sum_disjoint {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {p : ι → Prop} {s₁ s₂ : Set ι} (hd : Disjoint s₁ s₂) (hp : ∀ v, p v ↔ v ∈ s₁ ∪ s₂)
    (f : ι → E) (h₁ : Summable fun v : s₁ => ‖f v‖) (h₂ : Summable fun v : s₂ => ‖f v‖) :
    (Summable fun v : {v // p v} => ‖f v‖) ∧
      (∑' v : {v // p v}, f v) = (∑' v : s₁, f v) + (∑' v : s₂, f v) := by
  let e : {v // p v} ≃ ↥(s₁ ∪ s₂) := Equiv.subtypeEquivRight hp
  constructor
  · apply (e.summable_iff (f := fun v : (s₁ ∪ s₂ : Set ι) => ‖f v‖)).2
    exact (HasSum.add_disjoint (f := fun v => ‖f v‖) hd h₁.hasSum h₂.hasSum).summable
  · exact (e.tsum_eq (fun v => f v)).trans
      (Summable.tsum_union_of_disjoint (f := f) hd h₁.of_norm h₂.of_norm)

/-- Internal (job P5; `local:lem-nl-nonres` L9781–9796 for one bilinear map; proof
L9798–9825). On the nonresonant pairs `M ≁_θ N` (`M ≪_θ N` or `M ≫_θ N`, L7938–7950) with
`W = Wd + Wr`, the forcing `Q(U_M, ∇_i W_N)` (R-039 carrier) satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C ‖U‖_{S̃^{−κ}} (‖Wd‖_{S^{1−ϱ₁,−1+ϱ₁−κ}} + T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with the A-024 guard under a finite right-hand side. Route: the split `≁ = ≪ + ≫` of L9800–9804
(the two sectors are disjoint on admissible scales because they meet only at `M = N = 1` and
`N_lo ≥ 2`), A-024 low–high e2 on `≪` and A-024 high–low on `≫`, both at
`(−κ, 1−ϱ₁, −1+ϱ₂, −λ, −1+ϱ₁−κ)` (L9805–9814, `ε = κ` for high–low); `Wr` by the weight shift
`solNorm_le_rpow_mul_of_eta_le` (L9816–9822). The consumer instantiates the three printed
summands (L8149–8150, L8182, `U = Ψ, φ_lin`) and `Wd = S + h`, `Wr = R + φ_R`. -/
theorem nlNonres_bilinear_le (S : YMHSetting n 𝔤 V) :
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
            ((2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∨
              (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ))}
          let F := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let Rhs := ENNReal.ofReal C * modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) U *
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
  filter_upwards [Section7Draft.low_high_estimate_two S, Section7Draft.high_low_estimate S]
    with C₀ hLowHigh hHighLow
  filter_upwards [hLowHigh, hHighLow, eventually_nlLowHigh_nonres, eventually_nlNonres_exponents,
    self_mem_nhdsWithin] with ϰ hLowHigh hHighLow hParam hExponents hϰ
  obtain ⟨⟨hα, hβ, hβ', hγ, hη, hην, hSep⟩, ⟨hη', hSep'⟩, ⟨hα', _, hSep'', hSep'''⟩⟩ := hParam
  obtain ⟨hν, heLow, heHigh, hShift⟩ := hExponents
  let α := -kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let γ := -1 + reg2Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let ν := -lambdaOf ϰ
  intro Q hQ χ hχ c hc
  obtain ⟨CL, hCL, hEstimateLow⟩ :=
    hLowHigh α β γ η ν c hα hβ hβ' hγ hη hην hν hSep hη' hSep' hc Q hQ χ hχ
  obtain ⟨CH, hCH, hEstimateHigh⟩ :=
    hHighLow α β γ η ν c (kappaOf ϰ) hα' hα hβ hβ' hη' hην hν hSep'' hSep''' hc
      (neg_lt_zero.mp hα) Q hQ χ hχ
  refine ⟨CL + CH, add_pos hCL hCH, ?_⟩
  intro T A₀ B p q U Wd Wr hT hT' hFlow hLoss hp hq hU hWd hWr i θ K W Pairs F Rhs
  have hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
      t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0 := by
    intro j hj t ht htc
    change Wd j t + Wr j t = 0
    rw [hWd j hj t ht htc, hWr j hj t ht htc, add_zero]
  obtain ⟨hBoundLow, hGuardLow⟩ :=
    hEstimateLow (U := U) (W := W) hT hT' hFlow hp hq hU hW i
  obtain ⟨hBoundHigh, hGuardHigh⟩ :=
    hEstimateHigh (U := U) (W := W) hT hT' hFlow hp hq hU hW i
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  let eLow := ((1 - θ) * α + β - γ - ν + η - 1) / 2
  let eHigh := (-γ - ν + η + α) / 2 - (1 - θ) / (2 * θ) * (1 - α - β)
  let eLoss := -(1 / rOf ϰ) - kappaOf ϰ
  let L := lossFactor S C₀ ϰ T B
  have hTimeLow : L * ENNReal.ofReal (T ^ eLow) ≤ 1 :=
    nlNonres_loss_mul_rpow_le_one hT hT₁ hLoss heLow
  have hTimeHigh : L * (ENNReal.ofReal (T ^ eHigh) * ENNReal.ofReal (T ^ eLoss)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    apply nlNonres_loss_mul_rpow_le_one hT hT₁ hLoss
    linarith only [show deltaLossOf ϰ + 1 / rOf ϰ + kappaOf ϰ ≤ eHigh from heHigh,
      show eLoss = -(1 / rOf ϰ) - kappaOf ϰ from rfl]
  let X := solNorm (yAct S) B T α 0 U
  let Xmod := modSolNorm (yAct S) B ϰ T α U
  have hX : X ≤ Xmod :=
    (solNorm_le_iff α 0 U).2 fun j hj =>
      le_self_add.trans ((modSolNorm_le_iff ϰ α U).1 le_rfl j hj)
  let Z (ζ : ℝ) (v : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V) := solNorm (yAct S) B T β ζ v
  let w := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let Zsum := Z η Wd + w * Z ν Wr
  have hWrShift : Z η Wr ≤ w * Z ν Wr :=
    (solNorm_le_rpow_mul_of_eta_le hT hην β Wr).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hShift)) _)
  have hZ : Z η W ≤ Zsum :=
    (solNorm_add_le β η Wd Wr).trans (add_le_add_right hWrShift _)
  have hRLow : ENNReal.ofReal CL * L * ENNReal.ofReal (T ^ eLow) * X * Z η W ≤
      ENNReal.ofReal CL * Xmod * Zsum := calc
    _ = ENNReal.ofReal CL * (L * ENNReal.ofReal (T ^ eLow)) * X * Z η W := by ac_rfl
    _ ≤ ENNReal.ofReal CL * 1 * Xmod * Zsum :=
      mul_le_mul' (mul_le_mul' (mul_le_mul_right hTimeLow _) hX) hZ
    _ = _ := by rw [mul_one]
  have hRHigh : ENNReal.ofReal CH * L * ENNReal.ofReal (T ^ eHigh) *
        ENNReal.ofReal (T ^ eLoss) * Xmod * Z η W ≤ ENNReal.ofReal CH * Xmod * Zsum := calc
    _ = ENNReal.ofReal CH * (L * (ENNReal.ofReal (T ^ eHigh) *
          ENNReal.ofReal (T ^ eLoss))) * Xmod * Z η W := by ac_rfl
    _ ≤ ENNReal.ofReal CH * 1 * Xmod * Zsum :=
      mul_le_mul' (mul_le_mul_left (mul_le_mul_right hTimeHigh _) _) hZ
    _ = _ := by rw [mul_one]
  have hRhs : ENNReal.ofReal CL * Xmod * Zsum + ENNReal.ofReal CH * Xmod * Zsum = Rhs := by
    change _ = ENNReal.ofReal (CL + CH) * Xmod * Zsum
    rw [ENNReal.ofReal_add hCL.le hCH.le, add_mul, add_mul]
  by_cases hFinite : Rhs = ⊤
  · exact ⟨hFinite ▸ le_top, fun h => (h hFinite).elim⟩
  have hRhsLow : ENNReal.ofReal CL * Xmod * Zsum ≤ Rhs := hRhs ▸ le_self_add
  have hRhsHigh : ENNReal.ofReal CH * Xmod * Zsum ≤ Rhs := hRhs ▸ le_add_self
  have hLow := hGuardLow (ne_top_of_le_ne_top hFinite (hRLow.trans hRhsLow))
  have hHigh := hGuardHigh (ne_top_of_le_ne_top hFinite (hRHigh.trans hRhsHigh))
  -- Admissible dyadic scales exclude the common point of the two sector relations.
  let sLow : Set (ℕ × ℕ) := {v |
    lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
      (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)}
  let sHigh : Set (ℕ × ℕ) := {v |
    lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
      (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
  have hDisjoint : Disjoint sLow sHigh := by
    apply Set.disjoint_left.2
    intro v hvLow hvHigh
    have hθ : 0 < θ := pow_pos (show 0 < ϰ from hϰ) _
    have hM : (1 : ℝ) ≤ 2 ^ v.1 := one_le_pow₀ (by norm_num)
    have hN : (1 : ℝ) ≤ 2 ^ v.2 := one_le_pow₀ (by norm_num)
    change _ ∧ _ ∧ _ at hvLow hvHigh
    have hOne := ((le_rpow_and_le_rpow_iff_eq_one hθ hM hN).1 ⟨hvLow.2.2, hvHigh.2.2⟩).1
    have hMin := (isGreatest_dyadic_lowScale_bounds hT hT' (isGreatest_lowDyadicScale hT hT')).1
    have hTwo := hMin.trans hvLow.1
    rw [hOne] at hTwo
    norm_num at hTwo
  let D (k : ℕ) (t : ℝ) (x : Torus2) (v : ℕ × ℕ) :=
    dyadicDuhamel K χ ((2 : ℝ) ^ k)
      (fun s y => Q (U v.1 s y) (covD (yAct S) (B s) i (W v.2 s) y)) t x
  let outLow (k : ℕ) (t : ℝ) (x : Torus2) := ∑' v : sLow, D k t x v
  let outHigh (k : ℕ) (t : ℝ) (x : Torus2) := ∑' v : sHigh, D k t x v
  have hSum (k : ℕ) (hk : lowDyadicScale T ≤ (2 : ℝ) ^ k) (t : ℝ) (ht : t ∈ Ioc 0 T)
      (x : Torus2) :
      (Summable fun v : Pairs => ‖D k t x v‖) ∧
        (∑' v : Pairs, D k t x v) = outLow k t x + outHigh k t x := by
    refine nlNonres_sum_disjoint hDisjoint (fun _ => ?_) (D k t x)
      ((hLow k hk).2 t ht x) ((hHigh k hk).2 t ht x)
    change (_ ∧ _ ∧ (_ ∨ _)) ↔ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)
    simp only [and_or_left]
  have hOutputReg : γ + 2 = 1 + reg2Of ϰ := by dsimp [γ]; ring
  rw [hOutputReg] at hBoundLow hBoundHigh
  have hl : solNorm (yAct S) B T (1 + reg2Of ϰ) ν outLow ≤ ENNReal.ofReal CL * Xmod * Zsum :=
    hBoundLow.trans hRLow
  have hh : solNorm (yAct S) B T (1 + reg2Of ϰ) ν outHigh ≤ ENNReal.ofReal CH * Xmod * Zsum :=
    hBoundHigh.trans hRHigh
  refine ⟨(solNorm_le_iff _ _ _).2 (fun k hk => ?_), fun _ k hk => ⟨?_, ?_⟩⟩
  · have hCongr : ∀ t ∈ Ioc 0 T,
        (fun x => ∑' v : Pairs, D k t x v) = (outLow k + outHigh k) t := by
      intro t ht
      funext x
      exact (hSum k hk t ht x).2
    refine (solBlockNorm_congr_Ioc _ _ _ hCongr).trans_le
      ((solBlockNorm_add_le _ _ _ _ _).trans ?_)
    rw [← hRhs]
    exact add_le_add ((solNorm_le_iff _ _ _).1 hl k hk) ((solNorm_le_iff _ _ _).1 hh k hk)
  · rintro ⟨v, hM, hN, hv⟩
    rcases hv with hvLow | hvHigh
    · exact (hLow k hk).1 ⟨v, hM, hN, hvLow⟩
    · exact (hHigh k hk).1 ⟨v, hM, hN, hvHigh⟩
  · exact fun t ht x => (hSum k hk t ht x).1

end YangMillsGlobal.Proofs

end
