/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.CovDOneForm
public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.TimeHolderLrENorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.MixedFirstKernelGradients
public import YangMillsGlobal.Stochastic.DerivativeDuhamelBandMoments

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import YangMillsGlobal.Frozen.Local.YKernel
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Pointwise estimates for weighted solution spaces

Internal helpers for issue #105, from `Yang-Mills_Global.tex` §7.1 (L8298–8337)
and §7.2 (L8834–8836).
The companion lemmas cover the shared cutoffs, dyadic kernels, derivative words, and actions.
-/

public section

namespace YangMillsGlobal

/-- Internal (L8306 "by interpolation", L8834–8836): for `a, b ≥ 0` and `0 ≤ w ≤ 1`,
`min(a, b) ≤ a^w b^{1-w}`, since `min(a,b) = min(a,b)^w min(a,b)^{1-w}` and `rpow` is monotone
in the base for nonnegative exponents. -/
theorem min_le_rpow_mul_rpow_one_sub {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hw' : w ≤ 1) :
    min a b ≤ a ^ w * b ^ (1 - w) := by
  have hmin : 0 ≤ min a b := le_min ha hb
  calc
    min a b = (min a b) ^ (w + (1 - w)) := by
      rw [show w + (1 - w) = 1 by ring, Real.rpow_one]
    _ = (min a b) ^ w * (min a b) ^ (1 - w) :=
      Real.rpow_add_of_nonneg hmin hw (sub_nonneg.mpr hw')
    _ ≤ a ^ w * b ^ (1 - w) :=
      mul_le_mul (Real.rpow_le_rpow hmin (min_le_left _ _) hw)
        (Real.rpow_le_rpow hmin (min_le_right _ _) (sub_nonneg.mpr hw'))
        (Real.rpow_nonneg hmin _) (Real.rpow_nonneg ha _)

/-- Internal (L8305–8306, `local:lem-solution-spaces-hoelder`, interpolation between `β = 0` and
`β = 2`): a Banach-valued `f` bounded by `A` and `L`-Lipschitz on `S` is `θ`-Hölder there with
constant `2^{1-θ} A^{1-θ} L^θ`, by `min_le_rpow_mul_rpow_one_sub` applied to
`‖f t - f s‖ ≤ min(2A, L|t - s|)`. -/
theorem norm_sub_le_of_norm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {S : Set ℝ} {A L θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hA : ∀ t ∈ S, ‖f t‖ ≤ A)
    (hL : ∀ t ∈ S, ∀ s ∈ S, ‖f t - f s‖ ≤ L * |t - s|) :
    ∀ t ∈ S, ∀ s ∈ S,
      ‖f t - f s‖ ≤ 2 ^ (1 - θ) * A ^ (1 - θ) * L ^ θ * |t - s| ^ θ := by
  intro t ht s hs
  have hA0 := (norm_nonneg (f t)).trans (hA t ht)
  by_cases hts : t = s
  · subst s
    rcases hθ.eq_or_lt with rfl | hθpos
    · simp only [sub_self, norm_zero, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
      positivity
    · simp [Real.zero_rpow hθpos.ne']
  have hlag := (norm_nonneg (f t - f s)).trans (hL t ht s hs)
  have hL0 := nonneg_of_mul_nonneg_left hlag (abs_pos.mpr (sub_ne_zero.mpr hts))
  have hbound : ‖f t - f s‖ ≤ 2 * A := by
    calc
      ‖f t - f s‖ ≤ ‖f t‖ + ‖f s‖ := norm_sub_le _ _
      _ ≤ 2 * A := by linarith only [hA t ht, hA s hs]
  calc
    ‖f t - f s‖ ≤ min (L * |t - s|) (2 * A) := le_min (hL t ht s hs) hbound
    _ ≤ (L * |t - s|) ^ θ * (2 * A) ^ (1 - θ) :=
      min_le_rpow_mul_rpow_one_sub hlag (by positivity) hθ hθ'
    _ = _ := by
      rw [Real.mul_rpow hL0 (abs_nonneg _), Real.mul_rpow (by norm_num) hA0]
      ring

/-- Internal (L8308–8313, proof of `local:lem-solution-spaces-hoelder`, "`t^{-1} ≲ M²` on the
support of `φ_M`", where `φ_M(t) = 0` for `t ≪ M⁻²` is read as `t < c M⁻²` for some `c > 0`):
for `t ≥ c M⁻²`, `t^{-η/2-1} = t^{-η/2} t^{-1} ≤ c⁻¹ M² t^{-η/2}` (`c = 1/16` for the
`χ_M`-support convention gives `16 M²`). -/
theorem rpow_neg_half_sub_one_le_of_le {M t c η : ℝ} (hc : 0 < c) (hM : 0 < M)
    (ht : c / M ^ 2 ≤ t) :
    t ^ (-η / 2 - 1) ≤ M ^ 2 / c * t ^ (-η / 2) := by
  have ht0 := (div_pos hc (sq_pos_of_pos hM)).trans_le ht
  have hinv : t⁻¹ ≤ M ^ 2 / c := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) ht
  rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

/-- Internal (L8329–8337, proof of `local:lem-sol-different-regularities-weights`): if
`α₁ + η₁ ≤ α₂ + η₂` and `η₂ ≤ η₁`, then on times `t ≥ c N⁻²` and for `N ≥ N_lo`,
`N^{α₁} t^{-η₁/2} ≤ C T^{(α₂+η₂-(α₁+η₁))/2} N^{α₂} t^{-η₂/2}` with `C` independent of `T, N, t`:
`t^{(η₂-η₁)/2} ≤ c^{(η₂-η₁)/2} N^{η₁-η₂}` (nonpositive exponent), then
`N^{α₁+η₁-α₂-η₂} ≤ (128T)^{(α₂+η₂-α₁-η₁)/2}` by `rpow_neg_le_of_isGreatest_lowScale_le`. -/
theorem exists_rpow_mul_rpow_neg_le_of_isGreatest_lowScale {α₁ α₂ η₁ η₂ c : ℝ}
    (hαη : α₁ + η₁ ≤ α₂ + η₂) (hη : η₂ ≤ η₁) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ T Nlo N t : ℝ, 0 < T →
      IsGreatest
        {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))} Nlo →
      Nlo ≤ N → c / N ^ 2 ≤ t →
      N ^ α₁ * t ^ (-η₁ / 2) ≤
        C * T ^ ((α₂ + η₂ - (α₁ + η₁)) / 2) * N ^ α₂ * t ^ (-η₂ / 2) := by
  let a := α₂ + η₂ - (α₁ + η₁)
  let b := (η₂ - η₁) / 2
  have ha : 0 ≤ a := sub_nonneg.mpr hαη
  have hb : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) (by norm_num)
  refine ⟨c ^ b * (128 : ℝ) ^ (a / 2), by positivity, ?_⟩
  intro T Nlo N t hT hNlo hN ht
  have hNlo0 : 0 < Nlo := by
    obtain ⟨j, rfl⟩ := hNlo.1.1
    positivity
  have hN0 := hNlo0.trans_le hN
  have htbase : 0 < c / N ^ 2 := by positivity
  have ht0 := htbase.trans_le ht
  have htime : t ^ b ≤ c ^ b * N ^ (η₁ - η₂) := by
    refine (Real.rpow_le_rpow_of_nonpos htbase ht hb).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hc.le (by positivity), ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_natCast_mul hN0.le]
    congr 2
    dsimp [b]
    ring
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT hNlo ha hN
  rw [Real.mul_rpow (by norm_num) hT.le] at hscale
  calc
    N ^ α₁ * t ^ (-η₁ / 2) = N ^ α₁ * t ^ b * t ^ (-η₂ / 2) := by
      rw [mul_assoc, ← Real.rpow_add ht0]
      congr 2
      dsimp [b]
      ring
    _ ≤ N ^ α₁ * (c ^ b * N ^ (η₁ - η₂)) * t ^ (-η₂ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime (by positivity)) (by positivity)
    _ = c ^ b * N ^ (-a) * N ^ α₂ * t ^ (-η₂ / 2) := by
      congr 1
      calc
        _ = c ^ b * (N ^ α₁ * N ^ (η₁ - η₂)) := by ring
        _ = c ^ b * (N ^ (-a) * N ^ α₂) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          congr 2
          dsimp [a]
          ring
        _ = _ := by ring
    _ ≤ _ := by
      simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hscale
          (show 0 ≤ N ^ α₂ * t ^ (-η₂ / 2) by positivity))
        (Real.rpow_nonneg hc.le b)

/-! ## Companion lemmas for the shared definitions -/

section CompanionLemmas

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Cutoff class: nonemptiness -/

/-- The profile ψ(u) := 1 − smoothTransition((u − 1)/3): smooth, antitone, 1 on (−∞, 1], 0 on
[4, ∞) (witness for `dyadicCutoffClass_nonempty`). -/
private noncomputable def cutoffProfile (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - 1) / 3)

private theorem cutoffProfile_eq_one {u : ℝ} (h : u ≤ 1) : cutoffProfile u = 1 := by
  rw [cutoffProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem cutoffProfile_eq_zero {u : ℝ} (h : 4 ≤ u) : cutoffProfile u = 0 := by
  rw [cutoffProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem cutoffProfile_antitone : Antitone cutoffProfile := fun a b hab => by
  have := Real.smoothTransition.monotone (show (a - 1) / 3 ≤ (b - 1) / 3 by linarith)
  simp only [cutoffProfile]
  linarith

/-- Internal (L2485–2487, R-032 (1)). The witness χ(u) = ψ(u) − ψ(4u) has dyadic sum
ψ(u) − ψ(4^J u) = 1 − 0 for u ∈ (0, 1] by telescoping. -/
theorem dyadicCutoffClass_nonempty : dyadicCutoffClass.Nonempty := by
  refine ⟨fun u => cutoffProfile u - cutoffProfile (4 * u), ?_, ?_, ?_, ?_⟩
  · have hψ : ContDiff ℝ (⊤ : ℕ∞) cutoffProfile :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const 3))
    exact hψ.sub (hψ.comp (contDiff_const.mul contDiff_id))
  · intro u hu
    have h1 := cutoffProfile_antitone (show u ≤ 4 * u by linarith)
    have h2 := Real.smoothTransition.nonneg ((u - 1) / 3)
    have h3 := Real.smoothTransition.le_one ((4 * u - 1) / 3)
    simp only [cutoffProfile] at h1 ⊢
    constructor <;> linarith
  · intro u hu
    by_contra hmem
    apply hu
    rcases not_and_or.mp hmem with h | h
    · simp only
      rw [cutoffProfile_eq_one (by linarith), cutoffProfile_eq_one (by linarith), sub_self]
    · simp only
      rw [cutoffProfile_eq_zero (by linarith), cutoffProfile_eq_zero (by linarith), sub_self]
  · intro u hu
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (4 / u) (by norm_num : (1 : ℝ) < 4)
    have hpow (j : ℕ) : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hbig {j : ℕ} (hj : J ≤ j) : 4 ≤ ((2 : ℝ) ^ j) ^ 2 * u := by
      rw [hpow]
      have h4 : (4 : ℝ) ^ J ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
      have := (div_lt_iff₀ hu.1).mp hJ
      have := mul_le_mul_of_nonneg_right h4 hu.1.le
      linarith
    let f : ℕ → ℝ := fun j => cutoffProfile (((2 : ℝ) ^ j) ^ 2 * u)
    have hterm (j : ℕ) : cutoffProfile (((2 : ℝ) ^ j) ^ 2 * u) -
        cutoffProfile (4 * (((2 : ℝ) ^ j) ^ 2 * u)) = f j - f (j + 1) := by
      simp only [f, hpow, pow_succ]
      ring_nf
    rw [tsum_eq_sum (s := Finset.range J) (fun j hj => by
      have hj' : J ≤ j := le_of_not_gt fun h => hj (Finset.mem_range.mpr h)
      dsimp only
      rw [cutoffProfile_eq_zero (hbig hj'), cutoffProfile_eq_zero (by linarith [hbig hj']),
        sub_self])]
    simp only [hterm]
    rw [Finset.sum_range_sub', show f 0 = 1 by simp [f, cutoffProfile_eq_one hu.2]]
    by_cases hJ0 : J = 0
    · subst hJ0
      simp only [pow_zero] at hJ
      have := (div_lt_iff₀ hu.1).mp hJ
      linarith [hu.2]
    · simp [f, cutoffProfile_eq_zero (hbig (le_refl J))]

/-- Membership gives #106's hypotheses literally (Q1). -/
example {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) ∧
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1 :=
  hχ

/-! ## N_lo: the maximum exists on the source range -/

/-- Internal (R-032 (4)). For 0 < T ≤ 1/128, `lowDyadicScale T` is the greatest
element of the set, so every Wave 1 lemma taking `hNlo : IsGreatest … Nlo` applies with
`Nlo := lowDyadicScale T`. -/
theorem isGreatest_lowDyadicScale {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    IsGreatest
      {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))}
      (lowDyadicScale T) := by
  obtain ⟨N, hN⟩ := exists_isGreatest_dyadic_le_lowScale hT hT'
  rw [lowDyadicScale, hN.csSup_eq]
  exact hN

/-- Internal (R-032 (4)). The lowest scale `N_lo` is itself dyadic. -/
theorem exists_lowDyadicScale_eq_two_pow {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    ∃ k : ℕ, lowDyadicScale T = (2 : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := (isGreatest_lowDyadicScale hT hT').1.1
  exact ⟨k, hk.symm⟩

/-! ## Dyadic kernels: compatibility with #106 -/

/-- Internal (L2485–2487, R-032 (1)). The mollified dyadic kernel is `ρ_ε(t − s) K_N`. -/
theorem lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ χ : ℝ → ℝ) (ε N t : ℝ) (x : Torus2)
    (s : ℝ) (y : Torus2) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y =
      rhoEps ρ ε (t - s) • dyadicKernel K χ N t x s y := by
  simp only [lagLocalizedCovariantHeatKernel, dyadicKernel, dyadicCutoffN, mul_smul]

/-! ## Space-time words -/

/-- Internal (L2552–2556). A time letter adds two to the parabolic order, a space letter one. -/
theorem parabolicOrder_cons (a : Option (Fin 2)) (w : List (Option (Fin 2))) :
    parabolicOrder (a :: w) = a.elim 2 (fun _ => 1) + parabolicOrder w := by
  simp [parabolicOrder]

/-- Internal (L2552–2556). Only the empty word has parabolic order zero. -/
theorem parabolicOrder_eq_zero_iff (w : List (Option (Fin 2))) :
    parabolicOrder w = 0 ↔ w = [] := by
  rcases w with _ | ⟨a, w⟩
  · simp [parabolicOrder]
  · rcases a with _ | i <;> simp [parabolicOrder_cons]

/-- Internal (L2552–2556). `spaceTimeWords m` contains exactly the words of parabolic order `m`. -/
theorem mem_spaceTimeWords_iff : ∀ (m : ℕ) (w : List (Option (Fin 2))),
    w ∈ spaceTimeWords m ↔ parabolicOrder w = m
  | 0, w => by
      rw [parabolicOrder_eq_zero_iff]
      simp [spaceTimeWords]
  | 1, w => by
      rcases w with _ | ⟨a, w⟩
      · simp [spaceTimeWords, parabolicOrder]
      · rcases a with _ | i
        · simp [spaceTimeWords, parabolicOrder_cons]
          omega
        · have h := parabolicOrder_eq_zero_iff w
          fin_cases i <;> simp [spaceTimeWords, parabolicOrder_cons, h]
  | m + 2, w => by
      rcases w with _ | ⟨a, w⟩
      · simp [spaceTimeWords, parabolicOrder]
      · have h1 := mem_spaceTimeWords_iff (m + 1) w
        have h0 := mem_spaceTimeWords_iff m w
        rcases a with _ | i
        · simp [spaceTimeWords, parabolicOrder_cons, h0]
          omega
        · fin_cases i <;> simp [spaceTimeWords, parabolicOrder_cons, h1] <;> omega

/-- The five words of parabolic order 2: ∇_a∇_b (a, b ∈ {1, 2}) and ∂_t (L2553). -/
example : spaceTimeWords 2 =
    [[some 0, some 0], [some 1, some 0], [some 0, some 1], [some 1, some 1], [none]] := by
  decide

/-- Internal (L2552–2556). Each word of the given parabolic order is listed once. -/
theorem nodup_spaceTimeWords : ∀ m : ℕ, (spaceTimeWords m).Nodup
  | 0 => by simp [spaceTimeWords]
  | 1 => by simp [spaceTimeWords]
  | m + 2 => by
      have h1 := nodup_spaceTimeWords (m + 1)
      have h0 := nodup_spaceTimeWords m
      rw [spaceTimeWords, List.nodup_append]
      refine ⟨?_, h0.map (fun a b h => List.cons_injective h), ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun w _ => by simp, h1.imp ?_⟩
        intro a b hab
        simpa using Ne.symm hab
      · simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
        rintro a ⟨x, -, rfl | rfl⟩ b ⟨y, -, rfl⟩ h <;> simp at h

section Setting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Y: the componentwise derivative and how statements instantiate the kernels -/

/-- Internal (L8213–8216, R-032 (5)). On Y the covariant derivative acts componentwise, ad on
both 𝔤 coordinates and ρ_* on V, wherever φ is differentiable in direction i. -/
theorem covD_yAct_eq (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (i : Fin 2)
    (φ : Torus2 → NoiseSpace 𝔤 V) (x : Torus2)
    (hφ : DifferentiableAt ℝ
      (fun t : ℝ => φ (x + Pi.single i (t : AddCircle (2 * Real.pi)))) 0) :
    covD (yAct S) A i φ x = WithLp.toLp 2
      (covDOneForm S.bracket A i (fun y => (φ y).fst) x,
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A i (fun y => (φ y).snd) x) := by
  have hg := hφ.hasDerivAt
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  have h1 := ((ContinuousLinearMap.fst ℝ _ _).comp
    e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  have h2 := ((ContinuousLinearMap.snd ℝ _ _).comp
    e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  have h1j (j : Fin 2) :=
    (PiLp.proj 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  apply WithLp.ofLp_injective 2
  refine Prod.ext (PiLp.ext fun j => ?_) ?_
  · have := (h1j j).deriv
    simp only [Function.comp_def] at this
    simp only [covD, covDOneForm, torusPartial, yAct, LinearMap.mk₂_apply, WithLp.ofLp_add,
      Prod.fst_add, PiLp.add_apply, add_left_inj]
    exact this.symm
  · have := h2.deriv
    simp only [Function.comp_def] at this
    simp only [covD, torusPartial, yAct, LinearMap.mk₂_apply, WithLp.ofLp_add, Prod.snd_add]
    exact congrArg₂ (· + ·) this.symm rfl

/-- How a §7 statement instantiates 𝒩 on Y (R-028 (4), Q1, Q7): kernels quantified over all
solutions of the frozen kernel predicates, χ over the cutoff class. -/
example (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α ν : ℝ)
    (φ : ℝ → Torus2 → NoiseSpace 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ q p, IsCovHeatKernelCurv S S.bracket T B q →
    IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
    nlNorm (yAct S) B (yKernel q p) χ T α ν φ < ⊤

/-- The curvature-free Y-kernel 𝔭_{Y,B} = 𝔭_B(𝔤²) ⊕ 𝔭_B(V) (L8229) and its Duhamel block
D_{Y,B,N} (L8238), with both kernels quantified (R-028 (4)). -/
example (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T N : ℝ) (χ : ℝ → ℝ)
    (Ψ : ℝ → Torus2 → NoiseSpace 𝔤 V) : Prop :=
  ∀ p₁ p, IsCovHeatKernel (oneFormAct S.bracket) T B p₁ →
    IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖dyadicDuhamel (yKernel p₁ p) χ N Ψ t x‖ ≤ 1

/-! ## 𝓕: one more letter is `covDTwoForm` -/

/-- Internal (L1476–1483). Prepending a spatial letter applies the corresponding `covDTwoForm`. -/
theorem twoFormDerivativeWord_cons (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (i : Fin 2) (w : List (Fin 2)) (t : ℝ) (x : Torus2) :
    twoFormDerivativeWord S B G (i :: w) t x =
      covDTwoForm S.bracket (B t) i (twoFormDerivativeWord S B G w t) x :=
  rfl

/-- `lossFactor` (revision 3) is revision 2's formula, with the exponential written through
`gronwallFactor`. -/
example (S : YMHSetting n 𝔤 V) (C₀ ϰ T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    lossFactor S C₀ ϰ T B =
      ennrealExpMul C₀ (∫⁻ t in Icc (0 : ℝ) T, ⨆ x : Torus2,
          ENNReal.ofReal (twoFormNorm (curvature S (B t) x))) *
        (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 100 +
          ENNReal.ofReal (T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
            curvNorm S B (fun t x i k => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) •
              curvature S (B t) x i k) 0 T 1) ^ (100 : ℕ) :=
  rfl

/-! ### Diagonal lift of the scalar heat kernel -/

private theorem covD_add_const_smul_on_lift {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) {f g : Torus2 → E}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (c : ℝ) (j : Fin 2) :
    covD act A j (fun y => f y + c • g y) = fun y => covD act A j f y + c • covD act A j g y := by
  funext y
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  have hf' := hf.differentiable (by simp) ξ
  have hg' := hg.differentiable (by simp) ξ
  have hfg : DifferentiableAt ℝ ((fun y => f y + c • g y) ∘ torusProj) ξ :=
    hf'.add (hg'.const_smul c)
  simp only [covD, torusPartial_torusProj hfg, torusPartial_torusProj hf',
    torusPartial_torusProj hg', map_add, map_smul]
  change fderiv ℝ ((f ∘ torusProj) + c • (g ∘ torusProj)) ξ _ + _ = _
  rw [fderiv_add hf' (hg'.const_smul c), fderiv_const_smul hg' c]
  simp only [add_apply, smul_apply, smul_add]
  abel

private theorem covD_oneFormAct_component {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    {v : Torus2 → OneFormVal E} (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j i : Fin 2) (y : Torus2) :
    covD (oneFormAct act) A j v y i = covD act A j (fun z => v z i) y := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hv' := hv.differentiable (by simp) ξ
  have h := P.hasFDerivAt.comp ξ hv'.hasFDerivAt
  change HasFDerivAt ((fun z => v z i) ∘ torusProj) _ ξ at h
  change torusPartial j v (torusProj ξ) i + _ =
    torusPartial j (fun z => v z i) (torusProj ξ) + _
  rw [torusPartial_torusProj hv', torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

-- On an affine line of scalar data, each direction whose two germs are not both
-- differentiable contributes zero except at at most one coefficient. If the
-- sum is affine, two generic coefficients determine both of its components.
private theorem deriv_sum_oneForm_component {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → Fin 2 → ℝ → E) (d : Fin 2 → E)
    (h : ∀ c : ℝ, (∑ j, deriv (fun a => f j 0 a + c • f j 1 a) 0) = d 0 + c • d 1)
    (i : Fin 2) :
    (∑ j, deriv (fun a => WithLp.toLp 2 (fun k => f j k a) : ℝ → OneFormVal E) 0) i = d i := by
  let v (j : ι) (a : ℝ) : OneFormVal E := WithLp.toLp 2 (fun k => f j k a)
  let w := ∑ j, deriv (v j) 0
  have hGeneric (j : ι) : ∀ᶠ c : ℝ in Filter.cofinite,
      deriv (fun a => f j 0 a + c • f j 1 a) 0 = deriv (v j) 0 0 + c • deriv (v j) 0 1 := by
    by_cases hv : DifferentiableAt ℝ (v j) 0
    · let P (k : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) k
      have hcoord (k : Fin 2) := (P k).hasFDerivAt.comp_hasDerivAt 0 hv.hasDerivAt
      exact Filter.Eventually.of_forall fun c => ((hcoord 0).add
        ((hcoord 1).const_smul c)).deriv
    · have hBad : {c : ℝ | DifferentiableAt ℝ (fun a => f j 0 a + c • f j 1 a) 0}.Subsingleton := by
        intro c hc b hb
        change DifferentiableAt ℝ (fun a => f j 0 a + c • f j 1 a) 0 at hc
        change DifferentiableAt ℝ (fun a => f j 0 a + b • f j 1 a) 0 at hb
        by_contra hcb
        have h1 := (hc.sub hb).const_smul (c - b)⁻¹
        have heq : (fun a => (c - b)⁻¹ •
            ((f j 0 a + c • f j 1 a) - (f j 0 a + b • f j 1 a))) = f j 1 := by
          funext a
          rw [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hcb)]
        change DifferentiableAt ℝ (fun a => (c - b)⁻¹ •
          ((f j 0 a + c • f j 1 a) - (f j 0 a + b • f j 1 a))) 0 at h1
        rw [heq] at h1
        have h0 := hc.sub (h1.const_smul c)
        have heq' : (fun a => (f j 0 a + c • f j 1 a) - c • f j 1 a) = f j 0 :=
          funext fun _ => add_sub_cancel_right _ _
        change DifferentiableAt ℝ (fun a => (f j 0 a + c • f j 1 a) - c • f j 1 a) 0 at h0
        rw [heq'] at h0
        apply hv
        apply (differentiableAt_piLp 2).2
        rw [Fin.forall_fin_two]
        exact ⟨h0, h1⟩
      filter_upwards [hBad.finite.eventually_cofinite_notMem] with c hc
      have hc' : ¬DifferentiableAt ℝ (fun a => f j 0 a + c • f j 1 a) 0 := hc
      rw [deriv_zero_of_not_differentiableAt hv, deriv_zero_of_not_differentiableAt hc']
      simp
  have hAff : ∀ᶠ c : ℝ in Filter.cofinite, w 0 + c • w 1 = d 0 + c • d 1 := by
    filter_upwards [Filter.eventually_all.2 hGeneric] with c hc
    rw [← h c]
    let P (k : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) k
    change P 0 w + c • P 1 w = _
    simp only [w, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hc j).symm
  obtain ⟨c, hc⟩ := hAff.exists
  obtain ⟨b, hb, hbc⟩ := (hAff.and (Filter.eventually_cofinite_ne c)).exists
  have h1 : w 1 = d 1 := by
    apply smul_right_injective (M := E) (sub_ne_zero.mpr hbc)
    simpa only [sub_smul, add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hb hc
  have h0 : w 0 = d 0 := by
    rw [h1] at hc
    exact add_right_cancel hc
  have hAll : ∀ k : Fin 2, w k = d k := by
    rw [Fin.forall_fin_two]
    exact ⟨h0, h1⟩
  exact hAll i

/-- Internal (L8229–8231, `𝔭_B(𝔤²)`; ruling 16 on #105, non-vacuity). The componentwise
kernel of a bracket heat kernel is a heat kernel for the componentwise action
`oneFormAct S.bracket` on `𝔤`-valued one-forms: if `p` is an `IsCovHeatKernel S.bracket T B`
kernel, then `(s, y, t, x) ↦ oneFormDiagonalKernel (p s y t x)` is an
`IsCovHeatKernel (oneFormAct S.bracket) T B` kernel. So the §7 statements that quantify over
`IsCovHeatKernel (oneFormAct S.bracket) T B` are not vacuous, and #106 can use the diagonal
form. Route: `covLap (oneFormAct act) B u` acts componentwise, so each defining property of
`IsFundamentalSolOn` for the diagonal kernel reduces, coordinate by coordinate, to that of `p`
(`oneFormDiagonalKernel_apply`). -/
theorem isCovHeatKernel_oneFormAct_oneFormDiagonalKernel (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) :
    IsCovHeatKernel (oneFormAct S.bracket) T B
      (fun s y t x => oneFormDiagonalKernel (p s y t x)) := by
  classical
  change IsFundamentalSolOn (fun t => covLap S.bracket (B t)) T p at hp
  change IsFundamentalSolOn (fun t => covLap (oneFormAct S.bracket) (B t)) T
    (fun s y t x => oneFormDiagonalKernel (p s y t x))
  refine ⟨?_, ?_⟩
  · let diag : (𝔤 →L[ℝ] 𝔤) →ₗ[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
      { toFun := oneFormDiagonalKernel
        map_add' := fun A A' => ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
          change oneFormDiagonalKernel (A + A') v i =
            oneFormDiagonalKernel A v i + oneFormDiagonalKernel A' v i
          simp only [oneFormDiagonalKernel_apply, add_apply]
        map_smul' := fun c A => ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
          change oneFormDiagonalKernel (c • A) v i = c • oneFormDiagonalKernel A v i
          simp only [oneFormDiagonalKernel_apply, smul_apply] }
    let diagCLM : (𝔤 →L[ℝ] 𝔤) →L[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
      LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := 𝔤 →L[ℝ] 𝔤)
        (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) diag 1 (fun A => by
        change ‖oneFormDiagonalKernel A‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact norm_oneFormDiagonalKernel_le A)
    have hdiag : ContDiff ℝ (⊤ : ℕ∞) (oneFormDiagonalKernel (E := 𝔤)) := by
      change ContDiff ℝ (⊤ : ℕ∞) (⇑diagCLM)
      exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := 𝔤 →L[ℝ] 𝔤)
        (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (n := (⊤ : ℕ∞)) diagCLM
    exact hdiag.comp_contDiffOn hp.1
  intro s hs φs hφs
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let f (i : Fin 2) (y : Torus2) := φs y i
  have hf (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (f i ∘ torusProj) :=
    (P i).contDiff.comp hφs
  choose u hu hinit hrep using fun i => hp.2 s hs (f i) (hf i)
  let v (r : ℝ) (y : Torus2) : OneFormVal 𝔤 := WithLp.toLp 2 (fun i => u i r y)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2)) (Icc s T ×ˢ univ) :=
    (contDiffOn_piLp 2).2 fun i => (hu i).1
  have hrow {t : ℝ} (ht : t ∈ Ioc s T) (x : Torus2) : Continuous (fun y => p s y t x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuous_of_continuous_comp_torusProj
    exact continuousOn_univ.mp (hp.1.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk
        (continuous_const.prodMk continuous_const))).continuousOn
      (fun _ _ => ⟨hs.1, ht.1, ht.2⟩))
  have hfc (i : Fin 2) : Continuous (f i) :=
    continuous_of_continuous_comp_torusProj (hf i).continuous
  have hInt {t : ℝ} (ht : t ∈ Ioc s T) (x : Torus2) (i : Fin 2) :
      Integrable (fun y => p s y t x (f i y)) volume :=
    ((hrow ht x).clm_apply (hfc i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨v, ⟨hv, ?_⟩, ?_, ?_⟩
  · intro t ht x
    have ht' : t ∈ Icc s T := interior_subset ht
    have hSlice (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (u i t ∘ torusProj) :=
      (hu i).1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht', mem_univ _⟩)
    have hvSlice : ContDiff ℝ 1 (v t ∘ torusProj) :=
      hv.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨ht', mem_univ _⟩) |>.of_le (by simp)
    let cov (j i : Fin 2) := covD S.bracket (B t) j (u i t)
    let lower (i : Fin 2) := ∑ j : Fin 2, S.bracket (B t x j) (cov j i x)
    let d (i : Fin 2) := covLap S.bracket (B t) (u i t) x - lower i
    let line (j : Fin 2) (a : ℝ) := x + Pi.single j (a : AddCircle (2 * Real.pi))
    let F (j i : Fin 2) (a : ℝ) := cov j i (line j a)
    have hAffine (c : ℝ) :
        (∑ j : Fin 2, deriv (fun a => F j 0 a + c • F j 1 a) 0) = d 0 + c • d 1 := by
      let fc (y : Torus2) := f 0 y + c • f 1 y
      have hfc' : ContDiff ℝ (⊤ : ℕ∞) (fc ∘ torusProj) := (hf 0).add ((hf 1).const_smul c)
      obtain ⟨uc, huc, _, hcrep⟩ := hp.2 s hs fc hfc'
      have hc {r : ℝ} (hr : r ∈ Ioc s T) (y : Torus2) :
          uc r y = u 0 r y + c • u 1 r y := by
        rw [hcrep r hr y, hrep 0 r hr y, hrep 1 r hr y]
        simp only [fc, map_add, map_smul]
        exact (integral_add (hInt hr y 0) ((hInt hr y 1).smul c)).trans
          (congrArg (_ + ·) (integral_smul c _))
      have htIoo : t ∈ Ioo s T := by rwa [interior_Icc] at ht
      have hEq : (fun r => uc r x) =ᶠ[𝓝 t] fun r => u 0 r x + c • u 1 r x :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htIoo)
          fun _ hr => hc (Ioo_subset_Ioc_self hr) x
      have hLap : covLap S.bracket (B t) (uc t) x =
          covLap S.bracket (B t) (u 0 t) x + c • covLap S.bracket (B t) (u 1 t) x :=
        (huc.2 t ht x).unique
          (((hu 0).2 t ht x).add (((hu 1).2 t ht x).const_smul c) |>.congr_of_eventuallyEq hEq)
      have hMix (j : Fin 2) : covD S.bracket (B t) j (uc t) =
          fun y => cov j 0 y + c • cov j 1 y := by
        rw [show uc t = _ from funext (hc (Ioo_subset_Ioc_self htIoo))]
        exact covD_add_const_smul_on_lift S.bracket (B t)
          ((hSlice 0).of_le (by simp)) ((hSlice 1).of_le (by simp)) c j
      have hExpand : covLap S.bracket (B t) (uc t) x =
          (∑ j : Fin 2, deriv (fun a => F j 0 a + c • F j 1 a) 0) +
            (lower 0 + c • lower 1) := by
        simp only [covLap, lower, Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change torusPartial j (covD S.bracket (B t) j (uc t)) x +
          S.bracket (B t x j) (covD S.bracket (B t) j (uc t) x) = _
        rw [hMix j]
        simp only [torusPartial, F, line, map_add, map_smul]
      rw [hLap] at hExpand
      dsimp only [d]
      rw [smul_sub, ← add_sub_add_comm, hExpand, add_sub_cancel_right]
    have hD (j : Fin 2) : covD (oneFormAct S.bracket) (B t) j (v t) =
        fun y => WithLp.toLp 2 (fun i => cov j i y) := by
      funext y
      exact PiLp.ext fun i => covD_oneFormAct_component S.bracket (B t) hvSlice j i y
    have hComponents (i : Fin 2) :
        covLap (oneFormAct S.bracket) (B t) (v t) x i =
          covLap S.bracket (B t) (u i t) x := by
      have hd := deriv_sum_oneForm_component F d hAffine i
      change P i (∑ j : Fin 2,
        covD (oneFormAct S.bracket) (B t) j (covD (oneFormAct S.bracket) (B t) j (v t)) x) = _
      rw [map_sum]
      have hTerm (j : Fin 2) :
          P i (covD (oneFormAct S.bracket) (B t) j
            (covD (oneFormAct S.bracket) (B t) j (v t)) x) =
          P i (deriv (fun a => WithLp.toLp 2 (fun k => F j k a)) 0) +
            S.bracket (B t x j) (cov j i x) := by
        let w := covD (oneFormAct S.bracket) (B t) j (v t)
        change P i (torusPartial j w x + oneFormAct S.bracket (B t x j) (w x)) = _
        dsimp only [w]
        rw [hD j, map_add]
        rfl
      simp_rw [hTerm]
      rw [Finset.sum_add_distrib, ← map_sum]
      change (∑ j : Fin 2, deriv (fun a => WithLp.toLp 2 (fun k => F j k a)) 0) i + lower i = _
      rw [hd]
      exact sub_add_cancel _ _
    have hTime : HasDerivAt (fun r => fun i => u i r x)
        (fun i => covLap (oneFormAct S.bracket) (B t) (v t) x i) t :=
      hasDerivAt_pi.mpr fun i => hComponents i ▸ (hu i).2 t ht x
    let toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm
    exact toLp.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hTime
  · funext y
    exact PiLp.ext fun i => congrFun (hinit i) y
  · intro t ht x
    have hInteg : Integrable (fun y => oneFormDiagonalKernel (p s y t x) (φs y)) volume := by
      have hcont : Continuous (fun y => oneFormDiagonalKernel (p s y t x) (φs y)) := by
        apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
        exact continuous_pi fun i => (hrow ht x).clm_apply (hfc i)
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    apply PiLp.ext
    intro i
    change u i t x = P i (∫ y, oneFormDiagonalKernel (p s y t x) (φs y))
    rw [← (P i).integral_comp_comm hInteg, hrep i t ht x]
    rfl

/-- Internal (L1098, the background of §7, L8207): a Yang–Mills flow on `I × 𝕋²` is bounded
in space at every time `t ∈ I`. The first conjunct of `IsYMFlowOn` (smoothness of the lift
on `I ×ˢ univ`) gives continuity of `y' ↦ B t (torusProj y')` on `ℝ²`; it descends to
`𝕋²` (`continuous_of_continuous_comp_torusProj`), and `𝕋²` is compact
(`IsCompact.exists_bound_of_continuousOn`). This is exactly the hypothesis `hB` of the block D
series lemmas (`LocalTheory/SolutionNormSeries.lean`), for `I = Ioc 0 T`. -/
theorem IsYMFlowOn.exists_bound {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B) :
    ∀ t ∈ I, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C := by
  intro t ht
  have hLift : Continuous fun y' : Fin 2 → ℝ => B t (torusProj y') :=
    hB.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y' => ⟨ht, mem_univ y'⟩)
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj hLift
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hBt.continuousOn
  exact ⟨C, fun y => hC y (mem_univ y)⟩

end Setting

end CompanionLemmas

section WeightedNormEstimates

open MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L8301 "φ_M(t) = 0 for all t ≪ M⁻²", L8312 "on the support of φ_M", L8322): a field
vanishing on the times `t ∈ (0, T]` with `t < a` has every space-time word vanishing there.
Induction on the word: a spatial letter is `covD` of the zero function (`torusPartial` of a
constant plus `act _ 0`); the letter `∂_t` is `derivWithin` over `Ioc 0 T` of a function that is
`0` on the relative neighbourhood `Ioc 0 T ∩ Iio a` of `t`
(`Filter.EventuallyEq.derivWithin_eq`, with `derivWithin_const`). -/
theorem spaceTimeDerivativeWord_eq_zero_of_forall_Ioc {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T a : ℝ} {φ : ℝ → Torus2 → E}
    (hφ : ∀ s ∈ Ioc (0 : ℝ) T, s < a → φ s = 0) (w : List (Option (Fin 2))) :
    ∀ t ∈ Ioc (0 : ℝ) T, t < a → spaceTimeDerivativeWord act B T φ w t = 0 := by
  induction w with
  | nil => exact hφ
  | cons letter w ih =>
      intro t ht hta
      cases letter with
      | some i =>
          simp only [spaceTimeDerivativeWord, ih t ht hta]
          funext x
          simp [covD, torusPartial]
      | none =>
          funext x
          have hEq : (fun s => spaceTimeDerivativeWord act B T φ w s x) =ᶠ[𝓝[Ioc 0 T] t]
              Function.const ℝ (0 : E) := by
            filter_upwards [eventually_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hta)] with s hs hsa
            simpa using congrFun (ih s hs hsa) x
          simp only [spaceTimeDerivativeWord, hEq.derivWithin_eq_of_mem ht, derivWithin_const,
            Pi.zero_apply]

-- The fixed signatures of the next two theorems retain the finite-dimensional instance.
set_option linter.unusedSectionVars false in
/-- Internal (L8301, L8305 with the endpoint `t = 0` of `C_t^{β/2}([0, T])`): the same with the
closed time interval `[0, T]`. At `t = 0` the letter `∂_t` is `derivWithin` over `Ioc 0 T` at
`0`: the inner word is `0` at `0` (induction) and on `Ioc 0 T ∩ Iio a`, so the derivative is `0`
(for `T ≤ 0`, `𝓝[∅] 0 = ⊥` and `derivWithin` is `0`).
At positive times, apply `spaceTimeDerivativeWord_eq_zero_of_forall_Ioc`. -/
theorem spaceTimeDerivativeWord_eq_zero_of_forall_Icc {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T a : ℝ} {φ : ℝ → Torus2 → E}
    (hφ : ∀ s ∈ Icc (0 : ℝ) T, s < a → φ s = 0) (w : List (Option (Fin 2))) :
    ∀ t ∈ Icc (0 : ℝ) T, t < a → spaceTimeDerivativeWord act B T φ w t = 0 := by
  have hIoc (v : List (Option (Fin 2))) :=
    spaceTimeDerivativeWord_eq_zero_of_forall_Ioc (act := act) (B := B)
      (fun s hs => hφ s (Ioc_subset_Icc_self hs)) v
  intro t ht hta
  rcases ht.1.eq_or_lt with rfl | htpos
  · induction w with
    | nil => exact hφ 0 ht hta
    | cons letter w ih =>
        cases letter with
        | some i =>
            simp only [spaceTimeDerivativeWord, ih]
            funext x
            simp [covD, torusPartial]
        | none =>
            funext x
            have hEq : (fun s => spaceTimeDerivativeWord act B T φ w s x) =ᶠ[𝓝[Ioc 0 T] 0]
                Function.const ℝ (0 : E) := by
              filter_upwards [eventually_mem_nhdsWithin,
                mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hta)] with s hs hsa
              simpa using congrFun (hIoc w s hs hsa) x
            simp only [spaceTimeDerivativeWord, hEq.derivWithin_eq (congrFun ih x),
              derivWithin_const, Pi.zero_apply]
  · exact hIoc w t ⟨htpos, ht.2⟩ hta

set_option linter.unusedSectionVars false in
/-- Internal (L8318–8337, core of `local:lem-sol-different-regularities-weights`): if
`α₁ + η₁ ≤ α₂ + η₂` and `η₂ ≤ η₁`, then for `0 < T ≤ 1/128`, `M ≥ N_lo` and `φ` vanishing at the
times `t ∈ (0, T]` with `t < c M⁻²`,
`‖φ‖_{S_M^{α₁,η₁}} ≤ C T^{(α₂+η₂−(α₁+η₁))/2} ‖φ‖_{S_M^{α₂,η₂}}` with `C` depending only on the
exponents and `c` (not on `T`, `M`, `act`, `B`, `φ`).
Both sides branch on the same `IsParabolicC10On` (⊤ = `ofReal (C T^…) * ⊤`, `C T^… > 0`). In the
class, for each `m ≤ 10`, word `w` of order `m` and `(t, x) ∈ (0, T] × 𝕋²`: if `t < c M⁻²` the word
is `0` (`spaceTimeDerivativeWord_eq_zero_of_forall_Ioc`); otherwise
`M^{α₁−m} t^{−η₁/2} = M^{−m} (M^{α₁} t^{−η₁/2}) ≤ C T^{…} M^{α₂−m} t^{−η₂/2}` by
`exists_rpow_mul_rpow_neg_le_of_isGreatest_lowScale` with `Nlo := lowDyadicScale T`
(`isGreatest_lowDyadicScale`, companion). Then `iSup` / `List.sum` / `iSup` monotonicity. The
source hypotheses `η₁, η₂ ≤ 0` are not needed by the core. -/
theorem exists_solBlockNorm_le_rpow_mul_solBlockNorm {α₁ α₂ η₁ η₂ c : ℝ}
    (hαη : α₁ + η₁ ≤ α₂ + η₂) (hη : η₂ ≤ η₁) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T M : ℝ)
      (φ : ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ M →
      (∀ t ∈ Ioc (0 : ℝ) T, t < c / M ^ 2 → φ t = 0) →
      solBlockNorm act B T α₁ η₁ M φ ≤
        ENNReal.ofReal (C * T ^ ((α₂ + η₂ - (α₁ + η₁)) / 2)) * solBlockNorm act B T α₂ η₂ M φ := by
  obtain ⟨C, hC, hWeight⟩ := exists_rpow_mul_rpow_neg_le_of_isGreatest_lowScale hαη hη hc
  refine ⟨C, hC, ?_⟩
  intro act B T M φ hT hT' hM hφ
  let K := C * T ^ ((α₂ + η₂ - (α₁ + η₁)) / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  change solBlockNorm act B T α₁ η₁ M φ ≤ ENNReal.ofReal K * solBlockNorm act B T α₂ η₂ M φ
  classical
  by_cases hClass : IsParabolicC10On act B T φ
  · have hNlo := isGreatest_lowDyadicScale hT hT'
    have hMpos : 0 < M := by
      obtain ⟨j, hj⟩ := hNlo.1.1
      rw [← hj] at hM
      exact (by positivity : 0 < (2 : ℝ) ^ j).trans_le hM
    simp only [solBlockNorm, ite_eq_left hClass, ENNReal.mul_iSup]
    refine iSup_mono fun m => ?_
    unfold weightedSpaceTimeSup
    rw [← mul_assoc, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun w _ => ?_
    simp only [weightedWordSup, ENNReal.mul_iSup]
    refine iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => ?_
    by_cases hCut : t < c / M ^ 2
    · have hz := spaceTimeDerivativeWord_eq_zero_of_forall_Ioc (act := act) (B := B) hφ w t ht hCut
      simp [hz]
    · have hm : ∀ α : ℝ, M ^ (α - (m : ℕ)) = M ^ (-(m : ℕ) : ℝ) * M ^ α := by
        intro α
        rw [← Real.rpow_add hMpos]
        congr 1
        ring
      have h := hWeight T (lowDyadicScale T) M t hT hNlo hM (le_of_not_gt hCut)
      have hScaled : M ^ (α₁ - (m : ℕ)) * t ^ (-η₁ / 2) ≤
          K * M ^ (α₂ - (m : ℕ)) * t ^ (-η₂ / 2) := by
        rw [hm, hm]
        calc
          _ = M ^ (-(m : ℕ) : ℝ) * (M ^ α₁ * t ^ (-η₁ / 2)) := by ring
          _ ≤ M ^ (-(m : ℕ) : ℝ) * (K * M ^ α₂ * t ^ (-η₂ / 2)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
      have hCoeff := ENNReal.ofReal_le_ofReal hScaled
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hK.le] at hCoeff
      simp only [← mul_assoc] at hCoeff ⊢
      gcongr
  · simp [solBlockNorm, hClass, ENNReal.mul_top, ENNReal.ofReal_ne_zero_iff.mpr hK]

/-- Internal (L8298–8314, core of `local:lem-solution-spaces-hoelder`, one word): for
`0 ≤ β ≤ 2`, a word `w` of parabolic order `m ≤ 8`, `M ≥ 1` and `φ` vanishing at the times
`t ∈ [0, T]` with `t < c M⁻²`,
`‖t^{−η/2} ∇^w φ‖_{C_t^{β/2} L_x^∞([0,T])} ≤ C M^{−α+β+m} ‖φ‖_{S_M^{α,η}}`, `C` depending only on
`β, η, c` and uniform over the words `w` of order `≤ 8` (route constant
`1 + 2^{1−θ} (|η|/(2c) + 1)^θ`, `θ = β/2`), so the source-facing sum over `spaceTimeWords m` costs
one factor `(spaceTimeWords m).length`. Out of the class the right side is ⊤. In the class, put
`g t x := t^{−η/2} • ∇^w φ(t, x)` and `X := solBlockNorm`:
* `g` vanishes for `t < c M⁻²` (`spaceTimeDerivativeWord_eq_zero_of_forall_Icc`; this covers
  `t = 0`, where `0 ^ (−η/2)` may be `1`), and `g t` is continuous in `x` for `t ∈ (0, T]`
  (first conjunct of `IsParabolicC10On`), so every `eLpNorm (g t …) ⊤` is an `eLpNormEssSup`
  (`eLpNorm_exponent_top`, `Continuous.aestronglyMeasurable`; else `eLpNorm` would be ⊤);
* sup: `‖g t‖_∞ ≤ weightedWordSup … w ≤ M^{−α+m} X ≤ M^{−α+β+m} X` (`mem_spaceTimeWords_iff`,
  companion; `M ≥ 1`, `β ≥ 0`);
* Lipschitz (β = 2): on `(0, T]`, `∂_t g = (−η/2) t^{−η/2−1} ∇^w φ + t^{−η/2} ∇^{none :: w} φ`
  (second conjunct of `IsParabolicC10On`, `parabolicOrder (none :: w) = m + 2 ≤ 10`;
  `HasDerivWithinAt.smul`, `Real.hasDerivAt_rpow_const`), bounded by
  `(|η|/(2c) + 1) M^{2−α+m} X` via `rpow_neg_half_sub_one_le_of_le`; then
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `Ioc 0 T` (the `HasDerivWithinAt` comes
  from the class, `∇^{none :: w} φ` being `derivWithin … (Ioc 0 T)` by `rfl`), and for `s = 0`
  compare with a small positive time where `g = 0`;
* interpolation: `norm_sub_le_of_norm_le_of_lipschitz` with `θ = β/2` gives the seminorm bound
  `2^{1−θ} A^{1−θ} L^θ ≲ M^{−α+m+β} X`.
The source hypothesis `η ∈ (−2, 0]` is not needed by the core (the support condition makes
`t^{−1} ≲ M²` for every real `η`). -/
theorem exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm {α β η c : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 2) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : List (Option (Fin 2))), parabolicOrder w ≤ 8 →
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T M : ℝ)
      (φ : ℝ → Torus2 → E), 1 ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, t < c / M ^ 2 → φ t = 0) →
      timeHolderLrENorm T (β / 2) ⊤
          (fun t x => t ^ (-η / 2) • spaceTimeDerivativeWord act B T φ w t x) ≤
        ENNReal.ofReal (C * M ^ (-α + β + (parabolicOrder w : ℝ))) *
          solBlockNorm act B T α η M φ := by
  let θ := β / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 := by dsimp [θ]; linarith
  let K := |η| / (2 * c) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let D := (2 : ℝ) ^ (1 - θ) * K ^ θ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1 + D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro w hw act B T M φ hM hφ
  let X := solBlockNorm act B T α η M φ
  let W := spaceTimeDerivativeWord act B T φ
  let g (t : ℝ) (x : Torus2) := t ^ (-η / 2) • W w t x
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  change timeHolderLrENorm T θ ⊤ g ≤
    ENNReal.ofReal (C * M ^ (-α + β + (parabolicOrder w : ℝ))) * X
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
    exact le_top
  have hClass : IsParabolicC10On act B T φ := by
    classical
    by_contra h
    exact hX (by simp [X, solBlockNorm, h])
  have hCut : 0 < c / M ^ 2 := by positivity
  have hZero (v : List (Option (Fin 2))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
      (htCut : t < c / M ^ 2) : W v t = 0 :=
    spaceTimeDerivativeWord_eq_zero_of_forall_Icc hφ v t ht htCut
  have hgZero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (htCut : t < c / M ^ 2) : g t = 0 := by
    funext x
    simp [g, hZero w ht htCut]
  -- Each pointwise weighted word is controlled by its summand in the block norm.
  have hPoint (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 10)
      {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      ‖t ^ (-η / 2) • W v t x‖ ≤ M ^ (-α + (parabolicOrder v : ℝ)) * X.toReal := by
    let m : Fin 11 := ⟨parabolicOrder v, Nat.lt_succ_of_le hv⟩
    have hvMem : v ∈ spaceTimeWords m := (mem_spaceTimeWords_iff _ _).2 rfl
    have hsum : weightedWordSup act B T η φ v ≤ weightedSpaceTimeSup act B T η φ m := by
      unfold weightedSpaceTimeSup
      exact List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨v, hvMem, rfl⟩)
    have hAt : ENNReal.ofReal (t ^ (-η / 2)) * ‖W v t x‖ₑ ≤
        weightedWordSup act B T η φ v :=
      le_iSup_of_le t (le_iSup_of_le ht
        (le_iSup (fun y => ENNReal.ofReal (t ^ (-η / 2)) *
          ‖spaceTimeDerivativeWord act B T φ v t y‖ₑ) x))
    have hBlock : ENNReal.ofReal (M ^ (α - (parabolicOrder v : ℝ))) *
        weightedSpaceTimeSup act B T η φ m ≤ X := by
      classical
      simp only [X, solBlockNorm, ite_eq_left hClass]
      exact le_iSup (fun j : Fin 11 => ENNReal.ofReal (M ^ (α - (j : ℕ))) *
        weightedSpaceTimeSup act B T η φ j) m
    have hScaled : M ^ (α - (parabolicOrder v : ℝ)) * ‖t ^ (-η / 2) • W v t x‖ ≤
        X.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hX).1
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
        ofReal_norm]
      refine le_trans ?_ hBlock
      gcongr
      exact hAt.trans hsum
    rw [show -α + (parabolicOrder v : ℝ) = -(α - (parabolicOrder v : ℝ)) by ring,
      Real.rpow_neg hMpos.le]
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hMpos _)).2 hScaled
  let a := -α + (parabolicOrder w : ℝ)
  let A := M ^ a * X.toReal
  let L := K * M ^ (2 : ℝ) * A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hw10 : parabolicOrder w ≤ 10 := hw.trans (by decide)
  have hNext : parabolicOrder (none :: w) ≤ 10 := by
    simp only [parabolicOrder_cons, Option.elim]
    omega
  have hBound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) : ‖g t x‖ ≤ A := by
    rcases ht.1.eq_or_lt with rfl | htpos
    · simp [hgZero ht hCut, hA]
    · exact hPoint w hw10 ⟨htpos, ht.2⟩ x
  -- The time derivative uses the word with one additional time letter.
  let g' (t : ℝ) (x : Torus2) :=
    t ^ (-η / 2) • W (none :: w) t x + (-η / 2 * t ^ (-η / 2 - 1)) • W w t x
  have hDeriv (x : Torus2) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      HasDerivWithinAt (fun s => g s x) (g' t x) (Ioc 0 T) t := by
    have hW : HasDerivWithinAt (fun s => W w s x) (W (none :: w) t x) (Ioc 0 T) t :=
      ((hClass w hw10).2.1 hw t ht x).hasDerivWithinAt
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt.smul hW
  have hDerivBound (x : Torus2) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : ‖g' t x‖ ≤ L := by
    by_cases htCut : t < c / M ^ 2
    · simp [g', hZero w (Ioc_subset_Icc_self ht) htCut,
        hZero (none :: w) (Ioc_subset_Icc_self ht) htCut, hL]
    have hNextScale : M ^ (-α + (parabolicOrder (none :: w) : ℝ)) * X.toReal =
        M ^ (2 : ℝ) * A := by
      dsimp only [A, a]
      rw [← mul_assoc, ← Real.rpow_add hMpos]
      simp only [parabolicOrder_cons, Option.elim, Nat.cast_add, Nat.cast_ofNat]
      congr 2
      ring
    have hPower : t ^ (-η / 2 - 1) ≤ M ^ 2 / c * t ^ (-η / 2) :=
      rpow_neg_half_sub_one_le_of_le hc hMpos (le_of_not_gt htCut)
    have hgNorm : ‖g t x‖ = t ^ (-η / 2) * ‖W w t x‖ := by
      simp only [g, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc
      ‖g' t x‖ ≤ M ^ (2 : ℝ) * A + ‖(-η / 2 * t ^ (-η / 2 - 1)) • W w t x‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          ((hPoint (none :: w) hNext ht x).trans_eq hNextScale) le_rfl)
      _ ≤ M ^ (2 : ℝ) * A + (|η| / 2) * (M ^ 2 / c * ‖g t x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
          abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hgNorm,
          ← mul_assoc (M ^ 2 / c), ← mul_assoc (|η| / 2)]
        gcongr
      _ ≤ M ^ (2 : ℝ) * A + (|η| / 2) * (M ^ 2 / c * A) := by
        gcongr
        exact hPoint w hw10 ht x
      _ = L := by
        dsimp only [L, K]
        rw [Real.rpow_two]
        ring
  have hLipschitz (x : Torus2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : ‖g t x - g s x‖ ≤ L * |t - s| := by
    have hMVT {t s : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hs : s ∈ Ioc (0 : ℝ) T) :
        ‖g t x - g s x‖ ≤ L * |t - s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Ioc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
          (hDeriv x) (hDerivBound x) hs ht
    have hAtZero {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) : ‖g t x - g 0 x‖ ≤ L * |t - 0| := by
      let u := min t (c / M ^ 2) / 2
      have hu : 0 < u := half_pos (lt_min ht.1 hCut)
      have hut : u ≤ t :=
        (div_le_self (lt_min ht.1 hCut).le (by norm_num)).trans (min_le_left _ _)
      have huCut : u < c / M ^ 2 := by
        dsimp [u]
        linarith [min_le_right t (c / M ^ 2)]
      have huT : u ∈ Ioc (0 : ℝ) T := ⟨hu, hut.trans ht.2⟩
      have hZeroMem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
      have hEq : g 0 = g u := (hgZero hZeroMem hCut).trans
        (hgZero (Ioc_subset_Icc_self huT) huCut).symm
      rw [hEq]
      exact (hMVT ht huT).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr hut), sub_zero, abs_of_nonneg ht.1.le]; linarith)
        hL)
    rcases ht.1.eq_or_lt with rfl | htpos <;> rcases hs.1.eq_or_lt with rfl | hspos
    · simp
    · rw [norm_sub_rev, abs_sub_comm]
      exact hAtZero ⟨hspos, hs.2⟩
    · exact hAtZero ⟨htpos, ht.2⟩
    · exact hMVT ⟨htpos, ht.2⟩ ⟨hspos, hs.2⟩
  let P := M ^ (a + β) * X.toReal
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hAP : A ≤ P :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM (le_add_of_nonneg_right hβ))
      ENNReal.toReal_nonneg
  have hInterp : (2 : ℝ) ^ (1 - θ) * A ^ (1 - θ) * L ^ θ = D * P := by
    calc
      _ = D * M ^ (2 * θ) * (A ^ (1 - θ) * A ^ θ) := by
        dsimp only [L]
        rw [Real.mul_rpow (by positivity : 0 ≤ K * M ^ (2 : ℝ)) hA,
          Real.mul_rpow hK.le (Real.rpow_nonneg hMpos.le _), ← Real.rpow_mul hMpos.le]
        dsimp only [D]
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hA (sub_nonneg.mpr hθ') hθ,
          show 1 - θ + θ = 1 by ring, Real.rpow_one, show 2 * θ = β by dsimp [θ]; ring]
        dsimp only [P, A]
        rw [mul_assoc, ← mul_assoc (M ^ β), ← Real.rpow_add hMpos, add_comm β a]
  -- Convert the pointwise estimates using measurability of the spatial slices.
  have hContinuous {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Continuous (g t) := by
    rcases ht.1.eq_or_lt with rfl | htpos
    · rw [hgZero ht hCut]
      exact continuous_const
    have hSlice : Continuous (W w t) := continuousOn_univ.mp
      ((hClass w hw10).1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨show t ∈ Ioc (0 : ℝ) T from ⟨htpos, ht.2⟩, mem_univ x⟩))
    exact hSlice.const_smul _
  have hLp {f : Torus2 → E} {b : ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ b) :
      eLpNorm f ⊤ volume ≤ ENNReal.ofReal b := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb x))
  unfold timeHolderLrENorm
  calc
    _ ≤ ENNReal.ofReal P + ENNReal.ofReal (D * P) := by
      apply add_le_add
      · exact iSup_le fun t => iSup_le fun ht =>
          hLp (hContinuous ht) (fun x => (hBound ht x).trans hAP)
      · refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht => ?_
        have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
        apply ENNReal.div_le_of_le_mul
        rw [← ENNReal.ofReal_mul (mul_nonneg hD hP)]
        refine hLp ((hContinuous ht').sub (hContinuous hs)) (fun x => ?_)
        have h := norm_sub_le_of_norm_le_of_lipschitz hθ hθ'
          (fun t ht => hBound ht x) (hLipschitz x) t ht' s hs
        simpa only [hInterp, Pi.sub_apply, abs_of_pos (sub_pos.mpr ht.1)] using h
    _ = _ := by
      rw [← ENNReal.ofReal_add hP (mul_nonneg hD hP), ← ENNReal.ofReal_toReal hX,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have ha : a + β = -α + β + (parabolicOrder w : ℝ) := by dsimp [a]; ring
      simp only [C, P, ha]
      ring

end WeightedNormEstimates

open MeasureTheory

section SchauderSpatialRow

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (L4714–4728 and L8541–8546): moving a spatial covariant derivative from the input
onto an operator row,
`∫ row (∇_{A,i} f) = ∫ (covDSourceKernel (kernelConnection act A i) i row) f`.
It holds for every action `act`; no skewness is needed.

Route: write the covariant derivative as `∂ᵢ` plus the connection, and compose the connection
term into the row. The `∂ᵢ` term is the derivative of `row f` minus `(∂ᵢ row) f`; tested
against a vector, its integral vanishes by `integral_torusPartial_eq_zero`. -/
theorem schauderIntegral_spatial_covD_row (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (row : Torus2 → E →L[ℝ] E) (f : Torus2 → E) (i : Fin 2)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hrow : ContDiff ℝ 1 (row ∘ torusProj))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    (∫ y, row y (covD act A i f y)) =
      ∫ y, covDSourceKernel (kernelConnection act A i) i row y (f y) := by
  let g : Torus2 → E := fun y => row y (f y)
  have hg : ContDiff ℝ 1 (g ∘ torusProj) := hrow.clm_apply hf
  have hPartial (y : Torus2) :
      torusPartial i g y = row y (torusPartial i f y) + torusPartial i row y (f y) := by
    obtain ⟨z, rfl⟩ := torusProj_surjective y
    have hrow' := hrow.differentiable (by simp) z
    have hf' := hf.differentiable (by simp) z
    have h := hrow'.hasFDerivAt.clm_apply hf'.hasFDerivAt
    change HasFDerivAt (g ∘ torusProj) _ z at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
      torusPartial_torusProj hrow', torusPartial_torusProj hf']
    rfl
  have hPartialInt : Integrable (torusPartial i g) volume :=
    (continuous_torusPartial hg i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hZero : (∫ y, torusPartial i g y) = 0 := by
    let L : E →L[ℝ] ℝ := innerSL ℝ (∫ y, torusPartial i g y)
    have hLg : ContDiff ℝ 1 ((L ∘ g) ∘ torusProj) := L.contDiff.comp hg
    have hLPartial (y : Torus2) : torusPartial i (L ∘ g) y = L (torusPartial i g y) := by
      obtain ⟨z, rfl⟩ := torusProj_surjective y
      have hg' := hg.differentiable (by simp) z
      have h := L.hasFDerivAt.comp z hg'.hasFDerivAt
      change HasFDerivAt ((L ∘ g) ∘ torusProj) _ z at h
      rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hg']
      rfl
    have h := integral_torusPartial_eq_zero hLg i
    simp only [hLPartial, L.integral_comp_comm hPartialInt] at h
    exact inner_self_eq_zero.mp h
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  have hAi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hAc
  have hConn : Continuous (kernelConnection act A i) :=
    act.toContinuousBilinearMap.continuous.comp hAi
  have hrowc := continuous_of_continuous_comp_torusProj hrow.continuous
  have hfc := continuous_of_continuous_comp_torusProj hf.continuous
  have hSource : Integrable (fun y => covDSourceKernel (kernelConnection act A i) i row y (f y))
      volume := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact ((continuous_torusPartial hrow i).neg.clm_apply hfc).add
      (hrowc.clm_apply (hConn.clm_apply hfc))
  have hPoint (y : Torus2) : row y (covD act A i f y) =
      torusPartial i g y + covDSourceKernel (kernelConnection act A i) i row y (f y) := by
    simp only [hPartial, covD, map_add, covDSourceKernel, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, kernelConnection, LinearMap.coe_toContinuousLinearMap',
      add_assoc, add_neg_cancel_left]
  simp only [hPoint, integral_add hPartialInt hSource, hZero, zero_add]

end SchauderSpatialRow

end YangMillsGlobal
