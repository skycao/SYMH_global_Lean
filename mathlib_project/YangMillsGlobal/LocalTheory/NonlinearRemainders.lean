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

import Mathlib.Tactic.Abel
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearRemainderTerms
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Nonlinear remainder differences

The bilinear remainder-difference estimate and its finiteness and summability guard for
`local:lem-nl-remainders` and `local:rem-nl-remainders` in `Yang-Mills_Global.tex` L9830–9846.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem remainderBlocks_congr_Ioc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T : ℝ} (α ν M : ℝ) {f g : ℝ → Torus2 → E}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, f t = g t) :
    nlBlockNorm act B K χ T α ν M f = nlBlockNorm act B K χ T α ν M g ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        dyadicDuhamel K χ M f t x = dyadicDuhamel K χ M g t x) := by
  refine ⟨nlBlockNorm_congr_Ioc K χ α ν M h, fun t ht x => ?_⟩
  exact dyadicDuhamel_congr_Ioo K χ M (fun s hs => h s ⟨hs.1, hs.2.le.trans ht.2⟩) x

omit [FiniteDimensional ℝ 𝔤] in
private theorem remainderSeries_add_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Pairs : Type*}
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T : ℝ} (α γ ν : ℝ) {F F₁ F₂ F₃ : Pairs → ℝ → Torus2 → E}
    (hForce : ∀ (v : Pairs) (t : ℝ), t ∈ Ioc (0 : ℝ) T → F v t = (F₁ v + F₂ v + F₃ v) t) :
    let D (k : ℕ) := dyadicDuhamel K χ ((2 : ℝ) ^ k)
    let block (k : ℕ) := nlBlockNorm act B K χ T γ ν ((2 : ℝ) ^ k)
    let output (G : Pairs → ℝ → Torus2 → E) := fun k t x => ∑' v : Pairs, D k (G v) t x
    let outputNorm := solNorm act B T α ν
    (∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
      (∀ v : Pairs, block k (F₁ v) ≠ ⊤) ∧ (∀ v : Pairs, block k (F₂ v) ≠ ⊤) ∧
      (∀ v : Pairs, block k (F₃ v) ≠ ⊤) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Summable fun v : Pairs => ‖D k (F₁ v) t x‖) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Summable fun v : Pairs => ‖D k (F₂ v) t x‖) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Summable fun v : Pairs => ‖D k (F₃ v) t x‖)) →
    outputNorm (output F) ≤
        outputNorm (output F₁) + outputNorm (output F₂) + outputNorm (output F₃) ∧
      (∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
        (∀ v : Pairs, block k (F v) ≠ ⊤) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Summable fun v : Pairs => ‖D k (F v) t x‖)) := by
  intro D block output outputNorm hGuard
  have hCongr (k : ℕ) (v : Pairs) :=
    remainderBlocks_congr_Ioc (act := act) (B := B) K χ γ ν ((2 : ℝ) ^ k) (hForce v)
  have hDSplit (k : ℕ) (hk : lowDyadicScale T ≤ (2 : ℝ) ^ k) (t : ℝ)
      (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) (v : Pairs) :
      D k (F v) t x = D k (F₁ v) t x + D k (F₂ v) t x + D k (F₃ v) t x := by
    obtain ⟨h₁, h₂, h₃, _⟩ := hGuard k hk
    have hInt₁ := integrableOn_of_nlBlockNorm_ne_top (h₁ v) t ht x
    have hInt₂ := integrableOn_of_nlBlockNorm_ne_top (h₂ v) t ht x
    have hInt₃ := integrableOn_of_nlBlockNorm_ne_top (h₃ v) t ht x
    have hInt₁₂ : IntegrableOn (fun z : ℝ × Torus2 =>
        dyadicKernel K χ ((2 : ℝ) ^ k) t x z.1 z.2 ((F₁ v + F₂ v) z.1 z.2))
        (Ioo 0 t ×ˢ univ) := by
      simpa only [Pi.add_def, map_add] using hInt₁.add hInt₂
    calc
      _ = D k (F₁ v + F₂ v + F₃ v) t x := (hCongr k v).2 t ht x
      _ = D k (F₁ v + F₂ v) t x + D k (F₃ v) t x :=
        dyadicDuhamel_add K χ ((2 : ℝ) ^ k) hInt₁₂ hInt₃
      _ = _ := congrArg (fun u => u + D k (F₃ v) t x)
        (dyadicDuhamel_add K χ ((2 : ℝ) ^ k) hInt₁ hInt₂)
  refine ⟨(solNorm_le_iff α ν (output F)).2 fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨_, _, _, h₁, h₂, h₃⟩ := hGuard k hk
    have hOutput (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
        output F k t = (output F₁ + output F₂ + output F₃) k t := by
      funext x
      have hs₁ := (h₁ t ht x).of_norm
      have hs₂ := (h₂ t ht x).of_norm
      have hs₃ := (h₃ t ht x).of_norm
      change (∑' v : Pairs, D k (F v) t x) =
        (∑' v : Pairs, D k (F₁ v) t x) + (∑' v : Pairs, D k (F₂ v) t x) +
          (∑' v : Pairs, D k (F₃ v) t x)
      calc
        _ = ∑' v : Pairs, (D k (F₁ v) t x + D k (F₂ v) t x + D k (F₃ v) t x) :=
          tsum_congr (hDSplit k hk t ht x)
        _ = _ := by rw [(hs₁.add hs₂).tsum_add hs₃, hs₁.tsum_add hs₂]
    rw [solBlockNorm_congr_Ioc α ν ((2 : ℝ) ^ k) hOutput]
    let M := (2 : ℝ) ^ k
    let normBlock := solBlockNorm act B T α ν M
    let u₁ := output F₁ k
    let u₂ := output F₂ k
    let u₃ := output F₃ k
    calc
      _ = normBlock (u₁ + u₂ + u₃) := rfl
      _ ≤ normBlock (u₁ + u₂) + normBlock u₃ := solBlockNorm_add_le α ν M (u₁ + u₂) u₃
      _ ≤ normBlock u₁ + normBlock u₂ + normBlock u₃ :=
        add_le_add (solBlockNorm_add_le α ν M u₁ u₂) le_rfl
      _ ≤ _ := add_le_add
        (add_le_add ((solNorm_le_iff α ν (output F₁)).mp le_rfl k hk)
          ((solNorm_le_iff α ν (output F₂)).mp le_rfl k hk))
        ((solNorm_le_iff α ν (output F₃)).mp le_rfl k hk)
  · obtain ⟨h₁, h₂, h₃, hs₁, hs₂, hs₃⟩ := hGuard k hk
    refine ⟨fun v => ?_, fun t ht x => ?_⟩
    · have hBlock : block k (F v) = block k (F₁ v + F₂ v + F₃ v) := (hCongr k v).1
      rw [hBlock]
      refine ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h₁ v, h₂ v⟩, h₃ v⟩) ?_
      calc
        _ ≤ block k (F₁ v + F₂ v) + block k (F₃ v) :=
          nlBlockNorm_add_le K χ γ ν ((2 : ℝ) ^ k) (F₁ v + F₂ v) (F₃ v)
        _ ≤ _ := add_le_add (nlBlockNorm_add_le K χ γ ν ((2 : ℝ) ^ k) (F₁ v) (F₂ v)) le_rfl
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
        (((hs₁ t ht x).add (hs₂ t ht x)).add (hs₃ t ht x))
      rw [hDSplit k hk t ht x v]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- Internal (job P6b; `local:lem-nl-remainders` L9830–9842 and `local:rem-nl-remainders`
L9844–9846 for one bilinear map; proof L9849–9895). On all admissible pairs (R-039 carrier) with
`W = Wd + Wr`, the difference forcing `Q(W_M, ∇_i W_N) − Q(Wd_M, ∇_i Wd_N)` satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}}
  (‖Wd‖_{S^{1−ϱ₁,−1+ϱ₁−κ}} + ‖Wd‖_{S^{ϱ₁+κ,−ϱ₁−2κ}} + T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with the guard under a finite right-hand side; the right-hand side has no `‖Wd‖²` term
(`local:rem-nl-remainders`). Route: the decomposition `local:eq-nl-remainders-p1`
(L9851–9858) pointwise on `(0, T]` where every slice is `C¹` (`covD_add_of_differentiable`,
finite norms by cases), the per-pair Duhamel split and the tsum split under the P6a guards,
then P6a (`nlRemainderTerms_bilinear_le`). The consumer instantiates the three printed summands
(L9834–9835: `[·,·]`, `𝐁(·⊗·)`, `W^j ∇_j φ`) with `Wd = S + h`, `Wr = R + φ_R`. -/
theorem nlRemainders_bilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {Wd Wr : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V := fun j t x => Wd j t x + Wr j t x
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2}
          let F := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (W v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x) -
              Q (Wd v.1.1 t x) (covD (yAct S) (B t) i (Wd v.1.2 t) x)
          let Rhs := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
            solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr *
            (solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd +
              solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd +
              ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x) ≤ Rhs ∧
          (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)) := by
  filter_upwards [nlRemainderTerms_bilinear_le S] with C₀ hTermsC₀
  filter_upwards [hTermsC₀] with ϰ hTerms
  clear hTermsC₀
  intro Q hQ χ hχ c hc
  obtain ⟨C, hC, hAtHorizon⟩ := hTerms Q hQ χ hχ c hc
  clear hTerms
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p q Wd Wr hT hT' hFlow hLoss hp hq hWd hWr i K W Pairs F Rhs
  let β := 1 - reg1Of ϰ
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let α := 1 + reg2Of ϰ
  let Zr := solNorm (yAct S) B T β ν Wr
  let D (k : ℕ) := dyadicDuhamel K χ ((2 : ℝ) ^ k)
  let block (k : ℕ) := nlBlockNorm (yAct S) B K χ T γ ν ((2 : ℝ) ^ k)
  let output (G : Pairs → ℝ → Torus2 → NoiseSpace 𝔤 V) :=
    fun k t x => ∑' v : Pairs, D k (G v) t x
  let outputNorm := solNorm (yAct S) B T α ν
  change outputNorm (output F) ≤ Rhs ∧
    (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
      (∀ v : Pairs, block k (F v) ≠ ⊤) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Summable fun v : Pairs => ‖D k (F v) t x‖))
  by_cases hTop : Rhs = ⊤
  · exact ⟨hTop ▸ le_top, fun h => (h hTop).elim⟩
  -- A zero remainder makes the difference vanish without any regularity of the data slices.
  by_cases hZr : Zr = 0
  · have hWSlice (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (t : ℝ)
        (ht : t ∈ Ioc (0 : ℝ) T) : W j t = Wd j t := by
      have hBlock := (solNorm_le_iff β ν Wr).mp (le_of_eq hZr) j hj
      have hSlice := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B
        (pow_pos (zero_lt_two : (0 : ℝ) < 2) j) (Wr j) (le_antisymm hBlock bot_le) t ht).1
      change Wd j t + Wr j t = Wd j t
      rw [hSlice, add_zero]
    have hForceZero (v : Pairs) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : F v t = 0 := by
      funext x
      change Q (W v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x) -
        Q (Wd v.1.1 t x) (covD (yAct S) (B t) i (Wd v.1.2 t) x) = 0
      rw [hWSlice _ v.2.1 t ht, hWSlice _ v.2.2 t ht, sub_self]
    have hCongr (k : ℕ) (v : Pairs) :=
      remainderBlocks_congr_Ioc (act := yAct S) (B := B) K χ γ ν ((2 : ℝ) ^ k) (hForceZero v)
    have hDZero (k : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) (v : Pairs) :
        D k (F v) t x = 0 := by
      exact (hCongr k v).2 t ht x |>.trans (by simp [dyadicDuhamel])
    refine ⟨(solNorm_le_iff α ν (output F)).2 fun k _ => ?_, ?_⟩
    · have hOutput (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
          output F k t = (0 : ℝ → Torus2 → NoiseSpace 𝔤 V) t := by
        funext x
        change (∑' v : Pairs, D k (F v) t x) = 0
        simp only [hDZero k t ht x, tsum_zero]
      rw [solBlockNorm_congr_Ioc α ν ((2 : ℝ) ^ k) hOutput, solBlockNorm_zero]
      exact bot_le
    · refine fun _ k _ => ⟨fun v => ?_, fun t ht x => ?_⟩
      · rw [show block k (F v) = block k 0 from (hCongr k v).1]
        exact (nlBlockNorm_zero K χ γ ν ((2 : ℝ) ^ k)).trans_ne ENNReal.zero_ne_top
      · simp only [hDZero k t ht x, norm_zero, summable_zero]
  -- With a nonzero remainder, the finite right-hand side controls the slice norms.
  let a := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let b := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let ηd := -1 + reg1Of ϰ - kappaOf ϰ
  let Zd₁ := solNorm (yAct S) B T β ηd Wd
  let Zd₂ := solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd
  have ha : a ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hC)
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))
  have hb : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  have hData : Zd₁ + Zd₂ + b * Zr ≠ ⊤ := by
    intro h
    exact hTop (ENNReal.mul_eq_top.mpr (Or.inl ⟨mul_ne_zero ha hZr, h⟩))
  have hZd₁ : Zd₁ < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hData).1).1
  have hZrFinite : Zr < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => (ENNReal.add_ne_top.mp hData).2 ?_
    exact ENNReal.mul_eq_top.mpr (Or.inl ⟨hb, h⟩)
  let F₁ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
    Q (Wr v.1.1 t x) (covD (yAct S) (B t) i (Wd v.1.2 t) x)
  let F₂ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
    Q (Wd v.1.1 t x) (covD (yAct S) (B t) i (Wr v.1.2 t) x)
  let F₃ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
    Q (Wr v.1.1 t x) (covD (yAct S) (B t) i (Wr v.1.2 t) x)
  have hForce (v : Pairs) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      F v t = (F₁ v + F₂ v + F₃ v) t := by
    have hd := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
      (((solNorm_le_iff β ηd Wd).mp le_rfl v.1.2 v.2.2).trans_lt hZd₁) t ht
    have hr := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
      (((solNorm_le_iff β ν Wr).mp le_rfl v.1.2 v.2.2).trans_lt hZrFinite) t ht
    funext x
    dsimp only [F, W, F₁, F₂, F₃, Pi.add_apply]
    rw [covD_add_of_differentiable (yAct S) (B t)
      (hd.differentiable one_ne_zero) (hr.differentiable one_ne_zero) i x]
    simp only [map_add, LinearMap.add_apply]
    abel
  obtain ⟨hBound, hGuard⟩ :=
    hAtHorizon (Wd := Wd) (Wr := Wr) hT hT' hFlow hLoss hp hq hWd hWr i
  obtain ⟨hSum, hSumGuard⟩ := remainderSeries_add_three (act := yAct S) (B := B)
    K χ α γ ν hForce (hGuard hTop)
  exact ⟨hSum.trans hBound, fun _ => hSumGuard⟩

end YangMillsGlobal.Proofs

end
