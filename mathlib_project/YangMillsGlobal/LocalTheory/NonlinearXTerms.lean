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
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
import YangMillsGlobal.Frozen.Section7.HighLowEstimate
import YangMillsGlobal.Frozen.Section7.ProductEstimateNegativeRegularity
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.ParacontrolledStructure
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Capped bilinear X-forcing estimate

The covariant Leibniz rule reduces the X-forcing to a differentiated product and
two high–low terms. The estimate is for one equivariant bilinear map and one
derivative direction in Yang-Mills_Global.tex L9536–9547, with proof at L9564–9618.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem nlXterms_pow_small {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2)
    {m n : ℕ} (hmn : m + 4 ≤ n) : x ^ n ≤ x ^ m / 16 := by
  calc
    x ^ n ≤ x ^ (m + 4) := pow_le_pow_of_le_one hx (hhalf.trans (by norm_num)) hmn
    _ = x ^ m * x ^ 4 := pow_add _ _ _
    _ ≤ x ^ m * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hhalf _) (pow_nonneg hx _)
    _ = x ^ m / 16 := by ring

private theorem nlXterms_eventually_product_exponent :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      0 ≤ (2 * -kappaOf ϰ + 2 * kappaOf ϰ - (-1 - reg1Of ϰ) - 0 + -3 * kappaOf ϰ - 1) / 2
        - 1 / rOf ϰ - kappaOf ϰ - deltaLossOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hs {m n : ℕ} (h : m + 4 ≤ n) := nlXterms_pow_small hϰ.1.le hϰ.2.le h
  have hκ : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have hr : ϰ ^ 128 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have hδ : ϰ ^ 256 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have hreg : 0 ≤ ϰ ^ 32 := pow_nonneg hϰ.1.le _
  simp only [kappaOf, reg1Of, rOf, deltaLossOf, zpow_neg, zpow_ofNat, div_inv_eq_mul, one_mul]
  linarith only [hκ, hr, hδ, hreg]

private theorem nlXterms_eventually_highLow_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let a := -kappaOf ϰ
      let g := -1 - reg1Of ϰ
      let θ := thetaOf ϰ
      let exponent := fun β η : ℝ =>
        (-g - 0 + η + a) / 2 - (1 - θ) / (2 * θ) * (1 - a - β)
          - 1 / rOf ϰ - kappaOf ϰ - deltaLossOf ϰ
      0 ≤ exponent (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) ∧
        (1 - lambda1Of ϰ) / 2 ≤ exponent (1 - reg1Of ϰ) (-lambdaOf ϰ) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hs {m n : ℕ} (h : m + 4 ≤ n) := nlXterms_pow_small hϰ.1.le hϰ.2.le h
  have hθ : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have hθ₂ : ϰ ^ 32 / ϰ ^ 16 = ϰ ^ 16 :=
    (div_eq_iff hθ.ne').2 (by rw [← pow_add])
  have hθ₄ : ϰ ^ 64 / ϰ ^ 16 = ϰ ^ 48 :=
    (div_eq_iff hθ.ne').2 (by rw [← pow_add])
  have h₁ : ϰ ^ 48 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have h₂ : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have h₃ : ϰ ^ 128 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have h₄ : ϰ ^ 256 ≤ ϰ ^ 32 / 16 := hs (by decide)
  have h₅ : ϰ ^ 16 ≤ ϰ ^ 2 / 16 := hs (by decide)
  have h₆ : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2) (sq_nonneg ϰ)]
  have hreg : 0 ≤ ϰ ^ 32 := pow_nonneg hϰ.1.le _
  have hregsmall : ϰ ^ 32 ≤ ϰ ^ 2 / 16 := hs (by decide)
  have hsq := sq_nonneg ϰ
  simp only [kappaOf, reg1Of, thetaOf, lambdaOf, lambda1Of, deltaLossOf, rOf,
    zpow_neg, zpow_ofNat, div_inv_eq_mul, one_mul]
  constructor
  · rw [show 1 - -ϰ ^ 64 - (1 - 3 * ϰ ^ 64) = 4 * ϰ ^ 64 by ring,
      show (1 - ϰ ^ 16) / (2 * ϰ ^ 16) * (4 * ϰ ^ 64) =
        (1 - ϰ ^ 16) * (2 * (ϰ ^ 64 / ϰ ^ 16)) by ring, hθ₄]
    have hcross : (1 - ϰ ^ 16) * (2 * ϰ ^ 48) ≤ 2 * ϰ ^ 48 :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hθ])
    linarith only [h₁, h₂, h₃, h₄, hreg, hcross]
  · rw [show 1 - -ϰ ^ 64 - (1 - ϰ ^ 32) = ϰ ^ 64 + ϰ ^ 32 by ring,
      show (1 - ϰ ^ 16) / (2 * ϰ ^ 16) * (ϰ ^ 64 + ϰ ^ 32) =
        (1 - ϰ ^ 16) * ((ϰ ^ 64 / ϰ ^ 16 + ϰ ^ 32 / ϰ ^ 16) / 2) by ring,
      hθ₄, hθ₂]
    have hcross : (1 - ϰ ^ 16) * ((ϰ ^ 48 + ϰ ^ 16) / 2) ≤ (ϰ ^ 48 + ϰ ^ 16) / 2 :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hθ])
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hreg, hregsmall, hsq, hcross]

private theorem nlXterms_eventually_embedding_exponent :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      -lambdaOf ϰ ≤ -3 * kappaOf ϰ ∧
        -lambdaOf ϰ ≤ 0 ∧
        2 * kappaOf ϰ + -3 * kappaOf ϰ ≤ 1 - reg1Of ϰ + -lambdaOf ϰ ∧
        (1 - lambda1Of ϰ) / 2 ≤
          (1 - reg1Of ϰ + -lambdaOf ϰ - (2 * kappaOf ϰ + -3 * kappaOf ϰ)) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hs {m n : ℕ} (h : m + 4 ≤ n) := nlXterms_pow_small hϰ.1.le hϰ.2.le h
  have hκlam : ϰ ^ 64 ≤ ϰ ^ 4 / 16 := hs (by decide)
  have hreglam : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hs (by decide)
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by simpa using hs (m := 0) (n := 4) (by decide)
  have hlam : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2) (sq_nonneg ϰ)]
  have hκ₀ : 0 ≤ ϰ ^ 64 := pow_nonneg hϰ.1.le _
  have hlam₀ : 0 ≤ ϰ ^ 4 := pow_nonneg hϰ.1.le _
  simp only [kappaOf, lambdaOf, lambda1Of, reg1Of]
  exact ⟨by linarith only [hκlam, hlam₀], by linarith only [hlam₀],
    by linarith only [hκ₀, hreglam, hlamsmall], by linarith only [hκ₀, hreglam, hlam, hlam₀]⟩

private theorem nlXterms_timeFactor_le {T a e δ b : ℝ} {L : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hL : L ≤ ENNReal.ofReal (T ^ (-δ)))
    (hb : b ≤ a + e - δ) :
    L * ENNReal.ofReal (T ^ a) * ENNReal.ofReal (T ^ e) ≤ ENNReal.ofReal (T ^ b) := by
  refine (mul_le_mul' (mul_le_mul' hL le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith only [hb]))

private abbrev XTermsPairs (T θ : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
    d v.2 ≤ (d v.1) ^ (1 - θ)}

private theorem nlXterms_tsum_capped_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {T θ : ℝ} (hθ : 0 ≤ θ) (J : ℕ) (G : ℕ → ℕ → E)
    (hG : ∀ k l, J < k → G k l = 0) :
    (∑' v : XTermsPairs T θ, G v.1.1 v.1.2) =
      ∑ k ∈ (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k),
        ∑ l ∈ (Finset.range (k + 1)).filter (fun l =>
          lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ)), G k l := by
  classical
  let cap := (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k)
  let low := fun k => (Finset.range (k + 1)).filter (fun l =>
    lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ))
  let e : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ :=
    ⟨fun v => (v.1, v.2), by
      rintro ⟨k, l⟩ ⟨k', l'⟩ h
      simpa only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] using h⟩
  let s := (cap.sigma low).map e
  have hs (v : ℕ × ℕ) (hv : v ∈ s) :
      lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
        d v.2 ≤ (d v.1) ^ (1 - θ) := by
    obtain ⟨⟨k, l⟩, hl, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hk, hl⟩ := Finset.mem_sigma.mp hl
    exact ⟨(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2⟩
  have hvanish (v : XTermsPairs T θ) (hv : v ∉ s.subtype _) : G v.1.1 v.1.2 = 0 := by
    apply hG
    by_contra! hk
    have hd : 1 ≤ d v.1.1 := one_le_pow₀ (by norm_num) (n := v.1.1)
    have hl : v.1.2 ≤ v.1.1 := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (v.2.2.2.trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hd (show 1 - θ ≤ 1 by linarith)))
    apply hv
    exact Finset.mem_subtype.mpr (Finset.mem_map.mpr
      ⟨⟨v.1.1, v.1.2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), v.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), v.2.2⟩⟩,
        by cases v.1; rfl⟩)
  rw [tsum_eq_sum hvanish, Finset.sum_subtype_of_mem (fun v => G v.1 v.2) hs]
  rw [Finset.sum_sigma']
  exact Finset.sum_map _ _ _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem nlXterms_cap_norm_le
    {T θ γ : ℝ} (hθ : 0 ≤ θ) (J : ℕ)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (G : ℕ → ℕ → ℝ → Torus2 → Y) (hG : ∀ k l, J < k → G k l = 0) {R : ℝ≥0∞}
    (hR : solNorm act B T (γ + 2) 0 (fun j t x =>
      ∑' v : XTermsPairs T θ, dyadicDuhamel K χ (d j) (G v.1.1 v.1.2) t x) ≤ R)
    (hguard : ∀ j, lowDyadicScale T ≤ d j → ∀ v : XTermsPairs T θ,
      nlBlockNorm act B K χ T γ 0 (d j) (G v.1.1 v.1.2) ≠ ⊤) :
    nlNorm act B K χ T γ 0 (fun t x =>
      ∑ k ∈ (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k),
        ∑ l ∈ (Finset.range (k + 1)).filter (fun l =>
          lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ)), G k l t x) ≤ R := by
  classical
  let cap := (Finset.range (J + 1)).filter (fun k => lowDyadicScale T ≤ d k)
  let low := fun k => (Finset.range (k + 1)).filter (fun l =>
    lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ))
  let F := fun t x => ∑ k ∈ cap, ∑ l ∈ low k, G k l t x
  refine (nlNorm_le_iff K χ γ 0 F).2 fun j hj => ?_
  have hrows (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2)
      (k : ℕ) (hk : k ∈ cap) (l : ℕ) (hl : l ∈ low k) :
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ (d j) t x z.1 z.2 (G k l z.1 z.2))
        (Ioo 0 t ×ˢ univ) :=
    integrableOn_of_nlBlockNorm_ne_top
      (hguard j hj ⟨(k, l), (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2⟩) t ht x
  have hsum (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ (d j) t x z.1 z.2 (F z.1 z.2))
        (Ioo 0 t ×ˢ univ) := by
    simp only [F, map_sum]
    exact integrable_finsetSum cap fun k hk => integrable_finsetSum (low k) (hrows t ht x k hk)
  have hEq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      dyadicDuhamel K χ (d j) F t = fun x =>
        ∑' v : XTermsPairs T θ, dyadicDuhamel K χ (d j) (G v.1.1 v.1.2) t x := by
    funext x
    rw [nlXterms_tsum_capped_eq_sum (T := T) hθ J
      (fun k l => dyadicDuhamel K χ (d j) (G k l) t x)
      (fun k l hk => by simp [hG k l hk, dyadicDuhamel])]
    simp only [dyadicDuhamel, F, map_sum]
    rw [integral_finsetSum cap
      (fun k hk => integrable_finsetSum (low k) (hrows t ht x k hk))]
    exact Finset.sum_congr rfl fun k hk => integral_finsetSum (low k) (hrows t ht x k hk)
  rw [nlBlockNorm_eq_of_integrableOn K χ γ 0 (d j) hsum,
    solBlockNorm_congr_Ioc (γ + 2) 0 (d j) hEq]
  exact (solNorm_le_iff _ _ _).1 hR j hj

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem nlXterms_sub_add_le {T γ : ℝ}
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    {F P D R : ℝ → Torus2 → Y} (hF : ∀ t ∈ Ioc (0 : ℝ) T, F t = (P - (D + R)) t) :
    nlNorm act B K χ T γ 0 F ≤
      nlNorm act B K χ T γ 0 P + (nlNorm act B K χ T γ 0 D + nlNorm act B K χ T γ 0 R) := by
  refine (nlNorm_le_iff K χ γ 0 F).2 fun j hj => ?_
  rw [nlBlockNorm_congr_Ioc K χ γ 0 (d j) hF, sub_eq_add_neg]
  refine (nlBlockNorm_add_le K χ γ 0 (d j) P (-(D + R))).trans (add_le_add ?_ ?_)
  · exact (nlNorm_le_iff K χ γ 0 P).1 le_rfl j hj
  · rw [← neg_one_smul ℝ (D + R), nlBlockNorm_smul]
    simp only [enorm_neg, enorm_one, one_mul]
    exact (nlBlockNorm_add_le K χ γ 0 (d j) D R).trans
      (add_le_add ((nlNorm_le_iff K χ γ 0 D).1 le_rfl j hj)
        ((nlNorm_le_iff K χ γ 0 R).1 le_rfl j hj))

/-- Internal (job P1; `local:lem-nl-Xterms` L9536–9547 for one bilinear map; proof L9564–9618).
For an equivariant `Q`, a direction `i`, the capped high sequence `U` (indices `k ≤ J`, as the
A-028 X-forcing at `J = m + 1`) and the low input `W = Wd + Wr`, the X-forcing
`F = Σ_{k ∈ cap} Σ_{l ≪_θ k} Q(W_l, ∇_i U_k)` (the `F` of the sealed `paracontrolled_estimate_v1`)
satisfies
`‖F‖_{𝒩^{−1−ϱ₁,0}} ≤ C ‖U‖_{S̃^{−κ}} (‖Wd‖_{S^{2κ,−3κ}} + ‖Wd‖_{S^{1−3κ,−1+2κ}}
  + T^{(1−λ₁)/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with `C` uniform in `J`. Route: product rule L9568 (`Q(W,∇U) = ∇Q(W,U) − Q(∇W,U)`), A-024
negative product at `local:eq-nl-Xterms-pc1` on `W`, A-019 for `Wr`, A-024 high–low at
`local:eq-nl-Xterms-pc2` on `Wd` and at `(−κ, 1−ϱ₁, −1−ϱ₁, 0, −λ)` on `Wr`. Never the source
lemma: the specific maps of L8109–8113 and the §8.2 bounds are applied by the consumer. -/
theorem nlXterms_bilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V} (J : ℕ),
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
          let cap := (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
          let low := fun k : ℕ => (Finset.range (k + 1)).filter (fun l =>
            lowDyadicScale T ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - θ))
          let F : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l ∈ low k,
            Q (Wd l t x + Wr l t x) (covD (yAct S) (B t) i (U k t) x)
          nlNorm (yAct S) B (yKernel q p) χ T (-1 - reg1Of ϰ) 0 F ≤
            ENNReal.ofReal C * modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) U *
              (solNorm (yAct S) B T (2 * kappaOf ϰ) (-3 * kappaOf ϰ) Wd +
                solNorm (yAct S) B T (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) Wd +
                ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr) := by
  classical
  filter_upwards [Section7Draft.product_estimate_negative_regularity S,
    Section7Draft.high_low_estimate S] with C₀ hProd hHighLow
  filter_upwards [hProd, hHighLow, eventually_nlXterms_pc1, eventually_nlXterms_highLow,
    nlXterms_eventually_product_exponent, nlXterms_eventually_highLow_exponents,
    nlXterms_eventually_embedding_exponent, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hProd hHighLow hPc hHl hpExp hhlExp hEmb hϰ
  let κ := kappaOf ϰ
  let γ := -1 - reg1Of ϰ
  let θ := thetaOf ϰ
  let βd := 1 - 3 * κ
  let ηd := -1 + 2 * κ
  let βr := 1 - reg1Of ϰ
  let ηr := -lambdaOf ϰ
  let b := (1 - lambda1Of ϰ) / 2
  obtain ⟨ha, haη, hβ, haβ, hη, hgap, _⟩ := hPc
  obtain ⟨hda, hdβ, hdη, hdgap₁, hdgap₂⟩ := hHl βd ηd (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hra, hrβ, hrη, hrgap₁, hrgap₂⟩ := hHl βr ηr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hηrd, hηr, hEmbOrder, hEmbExp⟩ := hEmb
  have hκ : 0 < κ := by linarith only [ha.2]
  have hθ : 0 ≤ θ := pow_nonneg hϰ.1.le _
  intro Q hQ χ hχ c hc
  have hQflip := isYEquivariant_flip hQ
  obtain ⟨Cp, hCp, hp⟩ := hProd (-κ) (2 * κ) γ (-3 * κ) 0 c κ ha.1 ha.2 haη.1 haη.2
    hβ haβ hη.1 hη.2 le_rfl hgap hc hκ Q.flip hQflip χ hχ
  obtain ⟨Cd, hCd, hd⟩ := hHighLow (-κ) βd γ ηd 0 c κ hda.1 hda.2 hdβ.1 hdβ.2
    hdη.1 hdη.2 le_rfl hdgap₁ hdgap₂ hc hκ Q.flip hQflip χ hχ
  obtain ⟨Cr, hCr, hr⟩ := hHighLow (-κ) βr γ ηr 0 c κ hra.1 hra.2 hrβ.1 hrβ.2
    hrη.1 hrη.2 le_rfl hrgap₁ hrgap₂ hc hκ Q.flip hQflip χ hχ
  obtain ⟨Ce, he⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := Y) hη.2 hηr hEmbOrder hηrd hc
  let C := Cp + Cd + Cp * max Ce 0 + Cr
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p q U Wd Wr J hT hTmax hB hL hpK hqK hUs hWds hWrs i
  let K := yKernel q p
  let cap := (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ d k
  let low := fun k => (Finset.range (k + 1)).filter (fun l =>
    lowDyadicScale T ≤ d l ∧ d l ≤ (d k) ^ (1 - θ))
  let W := Wd + Wr
  let F := fun t x => ∑ k ∈ cap, ∑ l ∈ low k,
    Q (W l t x) (covD (yAct S) (B t) i (U k t) x)
  let X := modSolNorm (yAct S) B ϰ T (-κ) U
  let Zp := solNorm (yAct S) B T (2 * κ) (-3 * κ) Wd
  let Zd := solNorm (yAct S) B T βd ηd Wd
  let Zr := solNorm (yAct S) B T βr ηr Wr
  let τ := ENNReal.ofReal (T ^ b)
  let Z := Zp + Zd + τ * Zr
  change nlNorm (yAct S) B K χ T γ 0 F ≤ ENNReal.ofReal C * X * Z
  have hτ : τ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  have hUblock (k : ℕ) (hk : lowDyadicScale T ≤ d k) :
      solBlockNorm (yAct S) B T (-κ) 0 (d k) (U k) ≤ X :=
    le_self_add.trans ((modSolNorm_le_iff ϰ (-κ) U).1 le_rfl k hk)
  have hWdblock (l : ℕ) (hl : lowDyadicScale T ≤ d l) :
      solBlockNorm (yAct S) B T (2 * κ) (-3 * κ) (d l) (Wd l) ≤ Zp :=
    (solNorm_le_iff (2 * κ) (-3 * κ) Wd).1 le_rfl l hl
  have hWrblock (l : ℕ) (hl : lowDyadicScale T ≤ d l) :
      solBlockNorm (yAct S) B T βr ηr (d l) (Wr l) ≤ Zr :=
    (solNorm_le_iff βr ηr Wr).1 le_rfl l hl
  have hzero (hz : X = 0 ∨ Z = 0) : nlNorm (yAct S) B K χ T γ 0 F ≤ 0 := by
    refine (nlNorm_le_iff K χ γ 0 F).2 fun j _ => ?_
    have hFzero (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : F t = 0 := by
      funext x
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
      rcases hz with hX | hZ
      · have h := hUblock k (Finset.mem_filter.mp hk).2
        rw [hX] at h
        have hu := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (U k)
          (le_antisymm h zero_le) t ht).2 i
        simp [hu]
      · have hZp : Zp ≤ Z := le_self_add.trans le_self_add
        have hZr : τ * Zr ≤ Z := le_add_self
        rw [hZ] at hZp hZr
        have hzR : Zr = 0 := (mul_eq_zero.mp (le_antisymm hZr zero_le)).resolve_left hτ
        have hD := (hWdblock l (Finset.mem_filter.mp hl).2.1).trans hZp
        have hR := (hWrblock l (Finset.mem_filter.mp hl).2.1).trans_eq hzR
        have hWd := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (Wd l)
          (le_antisymm hD zero_le) t ht).1
        have hWr := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (Wr l)
          (le_antisymm hR zero_le) t ht).1
        simp [W, hWd, hWr]
    rw [nlBlockNorm_congr_Ioc K χ γ 0 (d j) hFzero]
    change nlBlockNorm (yAct S) B K χ T γ 0 (d j) (0 : ℝ → Torus2 → Y) ≤ 0
    rw [nlBlockNorm_zero]
  by_cases hX : X = 0
  · exact (hzero (Or.inl hX)).trans zero_le
  by_cases hZ : Z = 0
  · exact (hzero (Or.inr hZ)).trans zero_le
  by_cases hFin : ENNReal.ofReal C * X * Z = ⊤
  · rw [hFin]
    exact le_top
  -- On this branch all input slices are regular, so the Leibniz rule is valid.
  have hCne := ENNReal.ofReal_ne_zero_iff.mpr hC
  have hXfin : X ≠ ⊤ := fun h => hFin
    (ENNReal.mul_eq_top.2 (Or.inr ⟨ENNReal.mul_eq_top.2 (Or.inl ⟨hCne, h⟩), hZ⟩))
  have hZfin : Z ≠ ⊤ := fun h => hFin
    (ENNReal.mul_eq_top.2 (Or.inl ⟨mul_ne_zero hCne hX, h⟩))
  have ⟨hZpd, hτZr⟩ := ENNReal.add_ne_top.mp hZfin
  have ⟨hZpfin, hZdfin⟩ := ENNReal.add_ne_top.mp hZpd
  have hZrfin : Zr ≠ ⊤ := fun h => hτZr (ENNReal.mul_eq_top.2 (Or.inl ⟨hτ, h⟩))
  let Ucap := xStructureCappedBlocks U J
  have hUcap : modSolNorm (yAct S) B ϰ T (-κ) Ucap ≤ X := by
    refine (modSolNorm_le_iff ϰ (-κ) Ucap).2 fun k hk => ?_
    by_cases h : k ≤ J
    · simpa only [Ucap, xStructureCappedBlocks, ite_eq_left h] using
        (modSolNorm_le_iff (C := X) ϰ (-κ) U).1 le_rfl k hk
    · simp only [Ucap, xStructureCappedBlocks, ite_eq_right h, modSolBlockNorm_zero]
      exact zero_le
  have hUcaps (j : ℕ) (hj : lowDyadicScale T ≤ d j) (t : ℝ) (ht : t ∈ Icc 0 T)
      (h : t < c / (d j) ^ 2) : Ucap j t = 0 := by
    by_cases hjJ : j ≤ J
    · simpa only [Ucap, xStructureCappedBlocks, ite_eq_left hjJ] using hUs j hj t ht h
    · simp [Ucap, xStructureCappedBlocks, hjJ]
  have hWs (j : ℕ) (hj : lowDyadicScale T ≤ d j) (t : ℝ) (ht : t ∈ Icc 0 T)
      (h : t < c / (d j) ^ 2) : W j t = 0 := by
    simp [W, hWds j hj t ht h, hWrs j hj t ht h]
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hEmbed : solNorm (yAct S) B T (2 * κ) (-3 * κ) Wr ≤ ENNReal.ofReal Ce * τ * Zr := by
    refine (solNorm_le_iff (2 * κ) (-3 * κ) Wr).2 fun l hl => ?_
    refine (he (yAct S) B T l (Wr l) hT hTmax hl
      (fun t ht => hWrs l hl t ⟨ht.1.le, ht.2⟩)).trans ?_
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hEmbExp))) (hWrblock l hl)
  have hWnorm := (solNorm_add_le (2 * κ) (-3 * κ) Wd Wr).trans (add_le_add le_rfl hEmbed)
  let L := lossFactor S C₀ ϰ T B
  let e := -(1 / rOf ϰ) - κ
  have hcoef (C₁ a b₁ : ℝ) {z z' : ℝ≥0∞} (hb : b₁ ≤ a - 1 / rOf ϰ - κ - deltaLossOf ϰ)
      (hz : z ≤ z') :
      ENNReal.ofReal C₁ * L * ENNReal.ofReal (T ^ a) * ENNReal.ofReal (T ^ e) *
          modSolNorm (yAct S) B ϰ T (-κ) Ucap * z ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal (T ^ b₁) * X * z' := by
    have htime := nlXterms_timeFactor_le hT hT₁ hL (e := e) (a := a) (b := b₁)
      (by dsimp [e]; linarith only [hb])
    rw [show ENNReal.ofReal C₁ * L * ENNReal.ofReal (T ^ a) * ENNReal.ofReal (T ^ e) =
      ENNReal.ofReal C₁ * (L * ENNReal.ofReal (T ^ a) * ENNReal.ofReal (T ^ e)) by ac_rfl]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl htime) hUcap) hz
  let ap := (2 * -κ + 2 * κ - γ - 0 + -3 * κ - 1) / 2
  let ah := fun β η : ℝ =>
    (-γ - 0 + η + -κ) / 2 - (1 - θ) / (2 * θ) * (1 - -κ - β)
  have hpCoef := hcoef Cp ap 0 hpExp hWnorm
  have hdCoef := hcoef Cd (ah βd ηd) 0 hhlExp.1 (z := Zd) le_rfl
  have hrCoef := hcoef Cr (ah βr ηr) b hhlExp.2 (z := Zr) le_rfl
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hpCoef hdCoef
  have hpEst := hp hT hTmax hB hpK hqK hUcaps hWs i
    {v : ℕ × ℕ | d v.2 ≤ (d v.1) ^ (1 - θ)} (Or.inr (Or.inr (Or.inr rfl)))
  have hdEst := hd hT hTmax hB hpK hqK hUcaps hWds i
  have hrEst := hr hT hTmax hB hpK hqK hUcaps hWrs i
  have hpGuard := hpEst.2 (ne_top_of_le_ne_top (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin)
      (ENNReal.add_ne_top.mpr ⟨hZpfin,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          hZrfin⟩)) hpCoef)
  have hdGuard := hdEst.2 (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin) hZdfin) hdCoef)
  have hrGuard := hrEst.2 (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hXfin)
    hZrfin) hrCoef)
  let Gp := fun k l t =>
    covD (yAct S) (B t) i (fun x => Q.flip (Ucap k t x) (W l t x))
  let Gh := fun (V₀ : ℕ → ℝ → Torus2 → Y) k l t x =>
    Q.flip (Ucap k t x) (covD (yAct S) (B t) i (V₀ l t) x)
  have hGp k l (hk : J < k) : Gp k l = 0 := by
    funext t x
    simp [Gp, Ucap, xStructureCappedBlocks, hk.not_ge, covD, torusPartial]
  have hGh V₀ k l (hk : J < k) : Gh V₀ k l = 0 := by
    funext t x
    simp [Gh, Ucap, xStructureCappedBlocks, hk.not_ge]
  have hpNorm := nlXterms_cap_norm_le hθ J (yAct S) B K χ Gp hGp
    (hpEst.1.trans hpCoef) (fun j hj => (hpGuard j hj).1)
  have hdNorm := nlXterms_cap_norm_le hθ J (yAct S) B K χ (Gh Wd) (hGh Wd)
    (hdEst.1.trans hdCoef) (fun j hj => (hdGuard j hj).1)
  have hrNorm := nlXterms_cap_norm_le hθ J (yAct S) B K χ (Gh Wr) (hGh Wr)
    (hrEst.1.trans hrCoef) (fun j hj => (hrGuard j hj).1)
  let P := fun t x => ∑ k ∈ cap, ∑ l ∈ low k, Gp k l t x
  let D := fun t x => ∑ k ∈ cap, ∑ l ∈ low k, Gh Wd k l t x
  let R := fun t x => ∑ k ∈ cap, ∑ l ∈ low k, Gh Wr k l t x
  have hF (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : F t = (P - (D + R)) t := by
    funext x
    simp only [F, P, D, R, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    have hkJ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hku := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1
      ((hUblock k (Finset.mem_filter.mp hk).2).trans_lt hXfin.lt_top)
    have hld := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1
      ((hWdblock l (Finset.mem_filter.mp hl).2.1).trans_lt hZpfin.lt_top)
    have hlr := schauderSliceC1_of_solBlockNorm_lt_top S hB.2.1
      ((hWrblock l (Finset.mem_filter.mp hl).2.1).trans_lt hZrfin.lt_top)
    have hlw : schauderSliceC1 T (W l) := fun u hu => (hld u hu).add (hlr u hu)
    have hder := covD_add_of_differentiable (yAct S) (B t)
      ((hld t ht).differentiable (by simp)) ((hlr t ht).differentiable (by simp)) i x
    have hprod := covD_bilinear_eq_add_of_sliceC1 S Q.flip hQflip B
      (U k) (W l) hku hlw i t ht x
    simp only [Gp, Gh, Ucap, xStructureCappedBlocks, ite_eq_left hkJ, hprod]
    change _ = _ + _ - _
    rw [show covD (yAct S) (B t) i (W l t) x = _ by exact hder, map_add]
    simp only [LinearMap.flip_apply]
    abel
  have hBounds :
      nlNorm (yAct S) B K χ T γ 0 P + (nlNorm (yAct S) B K χ T γ 0 D +
        nlNorm (yAct S) B K χ T γ 0 R) ≤
      ENNReal.ofReal Cp * X * (Zp + ENNReal.ofReal Ce * τ * Zr) +
        (ENNReal.ofReal Cd * X * Zd + ENNReal.ofReal Cr * τ * X * Zr) :=
    add_le_add hpNorm (add_le_add hdNorm hrNorm)
  have hDetC : ENNReal.ofReal Cp + ENNReal.ofReal Cd ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_add hCp.le hCd.le]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp [C]
      linarith only [mul_nonneg hCp.le (le_max_right Ce 0), hCr])
  have hRemC : ENNReal.ofReal Cp * ENNReal.ofReal Ce + ENNReal.ofReal Cr ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ENNReal.ofReal Cp * ENNReal.ofReal (max Ce 0) + ENNReal.ofReal Cr :=
        add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _))) le_rfl
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hCp.le, ← ENNReal.ofReal_add
          (mul_nonneg hCp.le (le_max_right Ce 0)) hCr.le]
        exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith only [hCp, hCd])
  refine (nlXterms_sub_add_le (yAct S) B K χ hF).trans (hBounds.trans ?_)
  calc
    _ ≤ (ENNReal.ofReal Cp + ENNReal.ofReal Cd) * X * (Zp + Zd) +
          (ENNReal.ofReal Cp * ENNReal.ofReal Ce + ENNReal.ofReal Cr) * X * (τ * Zr) := by
      calc
        _ = ENNReal.ofReal Cp * X * Zp + ENNReal.ofReal Cd * X * Zd +
              (ENNReal.ofReal Cp * ENNReal.ofReal Ce + ENNReal.ofReal Cr) * X * (τ * Zr) := by
          ring
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (add_le_add
            (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
            (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)) le_rfl
    _ ≤ _ := by
      dsimp [Z]
      rw [mul_add (ENNReal.ofReal C * X) (Zp + Zd) (τ * Zr)]
      exact add_le_add (mul_le_mul' (mul_le_mul' hDetC le_rfl) le_rfl)
        (mul_le_mul' (mul_le_mul' hRemC le_rfl) le_rfl)

end YangMillsGlobal.Proofs

end
