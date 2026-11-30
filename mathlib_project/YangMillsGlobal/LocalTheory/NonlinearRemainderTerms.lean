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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.ProductEstimate
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Bilinear remainder terms

Bounds for the three terms in `local:eq-nl-remainders-p1`
(`Yang-Mills_Global.tex` L9851–9858, L9862–9890). Each term contains a remainder factor,
as required by `local:rem-nl-remainders` (L9844–9846). The bounds include the per-pair
finiteness and absolute summability guards.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_nlRemainderTerms_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      -lambdaOf ϰ ≤ 0 ∧
      reg1Of ϰ + reg2Of ϰ + kappaOf ϰ + 2 * deltaLossOf ϰ ≤ lambda1Of ϰ ∧
      2 * reg1Of ϰ + reg2Of ϰ + lambdaOf ϰ + 2 * deltaLossOf ϰ ≤ lambda1Of ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hsquare : ϰ ^ 2 ≤ 1 / 16 := by
    calc
      ϰ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
      _ = 1 / 16 := by norm_num
  have hsmall {m : ℕ} (hm : 4 ≤ m) : ϰ ^ m ≤ ϰ ^ 2 / 16 := calc
    _ ≤ ϰ ^ (2 + 2 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ hm
    _ = ϰ ^ 2 * ϰ ^ 2 := pow_add _ _ _
    _ ≤ ϰ ^ 2 * (1 / 16) := mul_le_mul_of_nonneg_left hsquare (pow_nonneg hϰ.1.le _)
    _ = _ := by ring
  have hlam : ϰ ^ 4 ≤ ϰ ^ 2 / 16 := hsmall (by decide)
  have hreg : ϰ ^ 32 ≤ ϰ ^ 2 / 16 := hsmall (by decide)
  have hκ : ϰ ^ 64 ≤ ϰ ^ 2 / 16 := hsmall (by decide)
  have hδ : ϰ ^ 256 ≤ ϰ ^ 2 / 16 := hsmall (by decide)
  have hnonneg : 0 ≤ ϰ ^ 2 := pow_nonneg hϰ.1.le _
  simp only [lambdaOf, lambda1Of, reg1Of, reg2Of, kappaOf, deltaLossOf]
  exact ⟨neg_nonpos.mpr (pow_nonneg hϰ.1.le _),
    by linarith only [hreg, hκ, hδ, hnonneg],
    by linarith only [hlam, hreg, hδ, hnonneg]⟩

/-- Internal (job P6a; the three terms of `local:eq-nl-remainders-p1` L9851–9858 for one
bilinear map; proof L9849–9895). On all admissible pairs `(M, N)` (the product `Q(U_⋆, V_⋆)` of
L7952–7955, R-039 carrier), the three cross terms of `Q(W, ∇_i W) − Q(Wd, ∇_i Wd)` with
`W = Wd + Wr`, namely `Q(Wr_M, ∇_i Wd_N)`, `Q(Wd_M, ∇_i Wr_N)` and `Q(Wr_M, ∇_i Wr_N)`, satisfy
`Σ ‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}}
  (‖Wd‖_{S^{1−ϱ₁,−1+ϱ₁−κ}} + ‖Wd‖_{S^{ϱ₁+κ,−ϱ₁−2κ}} + T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with the A-024 guards. Route: three A-024 product-estimate instances with `(γ,ν) = (−1+ϱ₂,−λ)`
and `(α,β,η₁,η₂) = (1−ϱ₁−λ, 1−ϱ₁, 0, −1+ϱ₁−κ)` (L9862), `(ϱ₁+κ, 1−ϱ₁, −ϱ₁−2κ, −λ)` (L9874),
`(1−ϱ₁, 1−ϱ₁, −λ, −λ)` (L9886) (`eventually_nlRemainders`); A-019 for `Wr` at `(1−ϱ₁−λ, 0)`.
No term carries `‖Wd‖²` (`local:rem-nl-remainders` L9844–9846). -/
theorem nlRemainderTerms_bilinear_le (S : YMHSetting n 𝔤 V) :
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
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2}
          let F₁ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (Wr v.1.1 t x) (covD (yAct S) (B t) i (Wd v.1.2 t) x)
          let F₂ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (Wd v.1.1 t x) (covD (yAct S) (B t) i (Wr v.1.2 t) x)
          let F₃ := fun (v : Pairs) (t : ℝ) (x : Torus2) =>
            Q (Wr v.1.1 t x) (covD (yAct S) (B t) i (Wr v.1.2 t) x)
          let Rhs := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
            solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr *
            (solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd +
              solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd +
              ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₁ v) t x) +
            solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₂ v) t x) +
            solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₃ v) t x) ≤
            Rhs ∧
          (Rhs ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F₁ v) ≠ ⊤) ∧
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F₂ v) ≠ ⊤) ∧
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              ((2 : ℝ) ^ k) (F₃ v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₁ v) t x‖) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₂ v) t x‖) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F₃ v) t x‖)) := by
  filter_upwards [Section7Draft.product_estimate S] with C₀ hProduct
  filter_upwards [hProduct, eventually_nlRemainders, eventually_nlRemainderTerms_exponents]
    with ϰ hProduct hParams hExponents
  obtain ⟨hν, hBudget₁₂, hBudget₃⟩ := hExponents
  let α₁ := 1 - reg1Of ϰ - lambdaOf ϰ
  let α₂ := reg1Of ϰ + kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let ηd₁ := -1 + reg1Of ϰ - kappaOf ϰ
  let ηd₂ := -reg1Of ϰ - 2 * kappaOf ϰ
  intro Q hQ χ hχ c hc
  obtain ⟨⟨hα₁, hα₁'⟩, ⟨hβ, hβ'⟩, hsum₁, hη₁, _, hη₁', hηd₁, hηd₁ν, hgap₁⟩ :=
    hParams α₁ β 0 ηd₁ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨⟨hα₂, hα₂'⟩, _, hsum₂, hηd₂, _, hηd₂', hν', hνν, hgap₂⟩ :=
    hParams α₂ β ηd₂ ν (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  obtain ⟨_, _, hsum₃, _, _, _, _, _, hgap₃⟩ :=
    hParams β β ν ν (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  obtain ⟨C₁, hC₁, hEstimate₁⟩ :=
    hProduct α₁ β γ 0 ηd₁ ν c hα₁ hα₁' hβ hβ' hsum₁ hη₁' hη₁ hηd₁ hηd₁ν hν hgap₁
      hc Q hQ χ hχ
  obtain ⟨C₂, hC₂, hEstimate₂⟩ :=
    hProduct α₂ β γ ηd₂ ν ν c hα₂ hα₂' hβ hβ' hsum₂ hηd₂' hηd₂ hν' hνν hν hgap₂
      hc Q hQ χ hχ
  obtain ⟨C₃, hC₃, hEstimate₃⟩ :=
    hProduct β β γ ν ν ν c hβ hβ' hβ hβ' hsum₃ hν' hν hν' hνν hν hgap₃ hc Q hQ χ hχ
  have hshift : α₁ + 0 = β + ν := by dsimp only [α₁, β, ν]; ring
  obtain ⟨D, hD⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := NoiseSpace 𝔤 V) le_rfl hν hshift.le hν hc
  let M := max 1 D
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C := C₁ * M + C₂ + C₃
  refine ⟨C, add_pos (add_pos (mul_pos hC₁ hM) hC₂) hC₃, ?_⟩
  intro T A₀ B p q Wd Wr hT hT' hFlow hLoss hp hq hWd hWr i K Pairs F₁ F₂ F₃ Rhs
  obtain ⟨hBound₁, hGuard₁⟩ := hEstimate₁ hT hT' hFlow hp hq hWr hWd i
  obtain ⟨hBound₂, hGuard₂⟩ := hEstimate₂ hT hT' hFlow hp hq hWd hWr i
  obtain ⟨hBound₃, hGuard₃⟩ := hEstimate₃ hT hT' hFlow hp hq hWr hWr i
  have hOutputReg : γ + 2 = 1 + reg2Of ϰ := by dsimp only [γ]; ring
  rw [hOutputReg] at hBound₁ hBound₂ hBound₃
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  let e₁ := (α₁ + β - γ - ν + 0 + ηd₁ - 1) / 2
  let e₂ := (α₂ + β - γ - ν + ηd₂ + ν - 1) / 2
  let e₃ := (β + β - γ - ν + ν + ν - 1) / 2
  let a := (1 - lambda1Of ϰ) / 2
  let P := ENNReal.ofReal (T ^ a)
  let H := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let L := lossFactor S C₀ ϰ T B
  let r := solNorm (yAct S) B T β ν Wr
  let d₁ := solNorm (yAct S) B T β ηd₁ Wd
  let d₂ := solNorm (yAct S) B T α₂ ηd₂ Wd
  let rShift := solNorm (yAct S) B T α₁ 0 Wr
  have hWrShift : rShift ≤ ENNReal.ofReal M * r := by
    refine (solNorm_le_iff α₁ 0 Wr).2 fun j hj => ?_
    have hBlock := hD (yAct S) B T j (Wr j) hT hT' hj
      (fun t ht htc => hWr j hj t (Ioc_subset_Icc_self ht) htc)
    have hZero : (β + ν - (α₁ + 0)) / 2 = 0 := by rw [hshift, sub_self, zero_div]
    rw [hZero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hBlock
    exact hBlock.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 D))
      ((solNorm_le_iff β ν Wr).1 le_rfl j hj))
  have hLossPower {e s : ℝ} (hs : s ≤ -deltaLossOf ϰ + e) :
      L * ENNReal.ofReal (T ^ e) ≤ ENNReal.ofReal (T ^ s) := calc
    _ ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * ENNReal.ofReal (T ^ e) :=
      mul_le_mul_left hLoss _
    _ = ENNReal.ofReal (T ^ (-deltaLossOf ϰ + e)) := by
      rw [Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hs)
  have hTime₁ : L * ENNReal.ofReal (T ^ e₁) ≤ P :=
    hLossPower (by dsimp only [a, e₁, α₁, β, γ, ν, ηd₁]; linarith only [hBudget₁₂])
  have hTime₂ : L * ENNReal.ofReal (T ^ e₂) ≤ P :=
    hLossPower (by dsimp only [a, e₂, α₂, β, γ, ν, ηd₂]; linarith only [hBudget₁₂])
  have hTime₃ : L * ENNReal.ofReal (T ^ e₃) ≤ P * H := by
    dsimp only [P, H]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact hLossPower (by dsimp only [a, e₃, β, γ, ν]; linarith only [hBudget₃])
  let R₁ := ENNReal.ofReal C₁ * L * ENNReal.ofReal (T ^ e₁) * rShift * d₁
  let R₂ := ENNReal.ofReal C₂ * L * ENNReal.ofReal (T ^ e₂) * d₂ * r
  let R₃ := ENNReal.ofReal C₃ * L * ENNReal.ofReal (T ^ e₃) * r * r
  have hR₁ : R₁ ≤ ENNReal.ofReal C * P * r * d₁ := calc
    _ = ENNReal.ofReal C₁ * (L * ENNReal.ofReal (T ^ e₁)) * rShift * d₁ := by
      dsimp only [R₁]
      rw [mul_assoc (ENNReal.ofReal C₁) L]
    _ ≤ ENNReal.ofReal C₁ * P * (ENNReal.ofReal M * r) * d₁ :=
      mul_le_mul_left (mul_le_mul' (mul_le_mul_right hTime₁ _) hWrShift) _
    _ = ENNReal.ofReal (C₁ * M) * P * r * d₁ := by rw [ENNReal.ofReal_mul hC₁.le]; ac_rfl
    _ ≤ _ := by
      gcongr
      linarith only [hC₂, hC₃, show C = C₁ * M + C₂ + C₃ from rfl]
  have hR₂ : R₂ ≤ ENNReal.ofReal C * P * r * d₂ := calc
    _ = ENNReal.ofReal C₂ * (L * ENNReal.ofReal (T ^ e₂)) * r * d₂ := by
      dsimp only [R₂]
      ac_rfl
    _ ≤ _ := by
      have hC₂' : ENNReal.ofReal C₂ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by
        dsimp only [C]
        linarith only [mul_pos hC₁ hM, hC₃])
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' hC₂' hTime₂) _) _
  have hR₃ : R₃ ≤ ENNReal.ofReal C * P * r * (H * r) := calc
    _ = ENNReal.ofReal C₃ * (L * ENNReal.ofReal (T ^ e₃)) * r * r := by
      dsimp only [R₃]
      rw [mul_assoc (ENNReal.ofReal C₃) L]
    _ ≤ ENNReal.ofReal C * (P * H) * r * r := by
      have hC₃' : ENNReal.ofReal C₃ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by
        dsimp only [C]
        linarith only [mul_pos hC₁ hM, hC₂])
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' hC₃' hTime₃) _) _
    _ = _ := by ac_rfl
  have hSum : R₁ + R₂ + R₃ ≤ Rhs := by
    change R₁ + R₂ + R₃ ≤ ENNReal.ofReal C * P * r * (d₁ + d₂ + H * r)
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add hR₁ hR₂) hR₃
  refine ⟨(add_le_add (add_le_add hBound₁ hBound₂) hBound₃).trans hSum, ?_⟩
  intro hFinite k hk
  obtain ⟨hFin₁₂, hFin₃⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hFinite hSum)
  obtain ⟨hFin₁, hFin₂⟩ := ENNReal.add_ne_top.mp hFin₁₂
  obtain ⟨hBlock₁, hSummable₁⟩ := hGuard₁ hFin₁ k hk
  obtain ⟨hBlock₂, hSummable₂⟩ := hGuard₂ hFin₂ k hk
  obtain ⟨hBlock₃, hSummable₃⟩ := hGuard₃ hFin₃ k hk
  exact ⟨hBlock₁, hBlock₂, hBlock₃, hSummable₁, hSummable₂, hSummable₃⟩

end YangMillsGlobal.Proofs

end
