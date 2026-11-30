/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SolutionNorms

/-! # Nonlinear estimate for the enhanced data rows

The derivative entries in the paracontrolled system of `Yang-Mills_Global.tex` (L8131–8139)
are estimated in the local well-posedness argument (L9218–9235). The temporal norm of the
forcing controls both Duhamel forms, with the time gain obtained from the lowest dyadic scale.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem dataRow_eventually_exponent_le :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      (1 - lambda1Of ϰ) / 2 ≤
        (1 - reg2Of ϰ - 2 * thetaOf ϰ - 2 / rOf ϰ) / 2 - deltaLossOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hpow {m : ℕ} (hm : 6 ≤ m) : ϰ ^ m ≤ ϰ ^ (2 : ℕ) / 16 := calc
    ϰ ^ m ≤ ϰ ^ (6 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ hm
    _ = ϰ ^ 2 * ϰ ^ 4 := by ring
    _ ≤ ϰ ^ 2 * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (by positivity)
    _ = _ := by ring
  have h₁₆ := hpow (show 6 ≤ 16 by decide)
  have h₃₂ := hpow (show 6 ≤ 32 by decide)
  have h₁₂₈ := hpow (show 6 ≤ 128 by decide)
  have h₂₅₆ := hpow (show 6 ≤ 256 by decide)
  have hrecip : 2 / rOf ϰ = 2 * ϰ ^ (128 : ℕ) := by
    rw [rOf, zpow_neg, div_inv_eq_mul]
    rfl
  rw [hrecip]
  dsimp [lambda1Of, reg2Of, thetaOf, deltaLossOf]
  linarith only [h₁₆, h₃₂, h₁₂₈, h₂₅₆, sq_nonneg ϰ]

private theorem dataRow_scale_le {T b δ : ℝ} (hT : 0 < T) (hTmax : T ≤ 1 / 128)
    (hb : 0 ≤ b) {j : ℕ} (hj : lowDyadicScale T ≤ d j) :
    ENNReal.ofReal (d j ^ (-b)) * ENNReal.ofReal (T ^ (-δ)) ≤
      ENNReal.ofReal ((128 : ℝ) ^ (b / 2)) * ENNReal.ofReal (T ^ (b / 2 - δ)) := by
  have hd := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hTmax) hb hj
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hT, sub_eq_add_neg]

private theorem dataRow_rescale {T α s δ C : ℝ} {j : ℕ} {X Λ R : ℝ≥0∞}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hj : lowDyadicScale T ≤ d j)
    (hb : 0 ≤ -(α + s)) (hΛ : Λ ≤ ENNReal.ofReal (T ^ (-δ)))
    (h : ENNReal.ofReal (d j ^ (-α)) * X ≤
      ENNReal.ofReal C * Λ * ENNReal.ofReal (d j ^ s) * R) :
    X ≤ ENNReal.ofReal C * ENNReal.ofReal ((128 : ℝ) ^ (-(α + s) / 2)) *
      ENNReal.ofReal (T ^ (-(α + s) / 2 - δ)) * R := by
  have hd : 0 < d j := by positivity
  have hcancel : ENNReal.ofReal (d j ^ α) * ENNReal.ofReal (d j ^ (-α)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hs : ENNReal.ofReal (d j ^ α) * ENNReal.ofReal (d j ^ s) =
      ENNReal.ofReal (d j ^ (α + s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd]
  calc
    X = ENNReal.ofReal (d j ^ α) * (ENNReal.ofReal (d j ^ (-α)) * X) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (d j ^ α) * (ENNReal.ofReal C * Λ * ENNReal.ofReal (d j ^ s) * R) :=
      mul_le_mul_right h _
    _ = ENNReal.ofReal C * (ENNReal.ofReal (d j ^ (α + s)) * Λ) * R := by
      rw [← hs]
      ac_rfl
    _ ≤ _ := by
      have hscale := dataRow_scale_le (δ := δ) hT hTmax hb hj
      rw [neg_neg] at hscale
      have hbound := (mul_le_mul_right hΛ _).trans hscale
      simpa only [mul_assoc] using mul_le_mul_left (mul_le_mul_right hbound (ENNReal.ofReal C)) R

/-- Internal (job P9; item (ii) of the proof list, L10637: the data rows L8132–8137 and L8173
"estimated using our weighted Schauder estimate `local:eq-weighted-covariant-Schauder-2` and
`|||Ξ|||`"). For a function-level forcing `f` that is jointly integrable on `(0, T] × 𝕋²`
(the A-021 premise), `‖f‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} ‖f‖_{C_t^{−θ} L^r}`, the norm of the
derivative entries in `enhancedDataSize`. Route: A-021 (2) at `(α, β, η, ν, r) =
(−1+ϱ₂, −2θ, 0, −λ, r)` blockwise, then `rpow_neg_le_of_isGreatest_lowScale_le` for
`N^{−(1−ϱ₂−2θ−2/r)}` and the loss `T^{−δ}`. Either kernel, as P8. -/
theorem nlDataRow_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
        {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        (f : ℝ → Torus2 → Y),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) →
        nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) f ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
            timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) f := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_two S] with C₀ hTwo
  filter_upwards [hTwo, dataRow_eventually_exponent_le,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hTwo hgain hϰ
  let α := -1 + reg2Of ϰ
  let θ := thetaOf ϰ
  let lam := lambdaOf ϰ
  let δ := deltaLossOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let s := 2 * θ + 2 / rOf ϰ
  let q := (1 - lambda1Of ϰ) / 2
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hθ : 0 ≤ θ := pow_nonneg hϰ.1.le _
  have hθ₁ : θ < 1 := pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide)
  have hLam : 0 ≤ lam := pow_nonneg hϰ.1.le _
  have hLam₁ : lam ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have hδ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (pow_le_one₀ hϰ.1.le hϰ₁)) (by norm_num)
  have hr := one_le_rOf hϰ.1 hϰ₁
  have hExp : q ≤ -(α + s) / 2 - δ := by
    dsimp only [q, α, s, θ, δ]
    linarith only [hgain]
  have hb : 0 ≤ -(α + s) := by linarith only [hq, hExp, hδ]
  intro χ hχ
  obtain ⟨C₂, hAnchor⟩ := hTwo α (-2 * θ) 0 (-lam) (by linarith) (by linarith)
    (by norm_num) le_rfl (by linarith) (by linarith) r (ENNReal.one_le_ofReal.mpr hr) χ hχ
  have hC₂ : 0 < max C₂ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max C₂ 1 * (128 : ℝ) ^ (-(α + s) / 2), mul_pos hC₂ (by positivity), ?_⟩
  intro T A₀ B p k f hT hTmax hB hLoss hp hk hf
  apply (nlNorm_le_iff (act := yAct S) (B := B) (yKernel k p) χ α (-lam) f).2
  intro j hj
  obtain ⟨hcurv, hflat⟩ := hAnchor (φ := f) hT hTmax hB hp hj
  have horder : 0 < 2 + -2 * θ + 0 := by linarith
  have hraw := hk.elim (fun h => (hcurv k h).1 horder hf)
    (fun h => (hflat k h).1 horder hf)
  have hfloor : 1 ≤ lowDyadicScale T :=
    (by norm_num : (1 : ℝ) ≤ 2).trans
      (isGreatest_dyadic_lowScale_bounds hT hTmax (isGreatest_lowDyadicScale hT hTmax)).1
  have hweight : ENNReal.ofReal (max (d j ^ (-lam)) (lowDyadicScale T ^ (-lam))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (max_le
      (Real.rpow_le_one_of_one_le_of_nonpos (hfloor.trans hj) (neg_nonpos.mpr hLam))
      (Real.rpow_le_one_of_one_le_of_nonpos hfloor (neg_nonpos.mpr hLam)))
  have hrReal : r.toReal = rOf ϰ := ENNReal.toReal_ofReal (zero_le_one.trans hr)
  rw [show -2 * θ / 2 = -θ by ring, show -(-2 * θ) + 2 / r.toReal = s by
    rw [hrReal]
    dsimp only [s]
    ring] at hraw
  simp only [sub_zero, neg_zero, zero_div, Real.rpow_zero, one_smul] at hraw
  have hblock : ENNReal.ofReal (d j ^ (-α)) *
      nlBlockNorm (yAct S) B (yKernel k p) χ T α (-lam) (d j) f ≤
        ENNReal.ofReal (max C₂ 1) * lossFactor S C₀ ϰ T B * ENNReal.ofReal (d j ^ s) *
          timeRegLrENorm T (-θ) r f := by
    refine hraw.trans ?_
    have hconst := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C₂ 1))
      (lossFactor S C₀ ϰ T B)
    have h := mul_le_mul' hconst hweight
    rw [mul_one] at h
    exact mul_le_mul_left (mul_le_mul_left h _) _
  have htime : ENNReal.ofReal (T ^ (-(α + s) / 2 - δ)) ≤ ENNReal.ofReal (T ^ q) :=
    ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hT (hTmax.trans (by norm_num)) hExp)
  rw [ENNReal.ofReal_mul hC₂.le]
  exact (dataRow_rescale hT hTmax hj hb hLoss hblock).trans
    (mul_le_mul_left (mul_le_mul_right htime _) _)

end YangMillsGlobal.Proofs

end
