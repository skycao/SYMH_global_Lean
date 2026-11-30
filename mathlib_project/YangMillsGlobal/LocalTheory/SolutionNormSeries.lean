/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.SolutionNorms
public import YangMillsGlobal.LocalTheory.SchauderInterfaces
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LowDyadicScale

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits and series in the solution norms

Internal helpers for issue #105 (Wave 4, block D), target file
`LocalTheory/SolutionNormSeries.lean`, from `Yang-Mills_Global.tex` §6–7: the paraproducts of
`local:def-paraproduct` (L7944–7955) as pointwise `tsum`s over index pairs (ruling 6), the
decompositions `local:eq-Duhamel-N` (L7896–7898) and `local:eq-weighted-Schauder-p1`
(L8653–8657), the triangle inequality over the double sums of §7.3 (e.g. L8858–8920), and
completeness of the solution spaces for the ball `local:eq-ball` (L10575–10610).

Contents:
- the one-sided endpoint `t = T`: a `derivWithin` version of `hasDerivAt_of_tendstoUniformlyOn`
  on `Ioc a b` (Mathlib has only the open-set version);
- uniform limits: if the words of order `≤ 10` of a family in the parabolic `C¹⁰` class
  (ruling 17) are uniformly Cauchy on every `[a, T] × 𝕋²` (`a > 0`), the pointwise limit on
  `(0, T]` is in the class and its words are the uniform limits of the words;
- absolutely summable `tsum`s: if the weighted sups of all words of order `≤ 10` are summable,
  the words of the pointwise `tsum` are the `tsum`s of the words, and the class is closed;
- countable subadditivity of `solBlockNorm`, `solNorm` and `nlBlockNorm` (ruling 7: `ℝ≥0∞`,
  `⊤` off the class), lower semicontinuity and completeness of `solBlockNorm`;
- `dyadicDuhamel` commutes with `tsum`s of integrands (`integral_tsum`), in particular with the
  dyadic partitions of unity in the lag `t − s` and in the integration time `s`.
- `hasSum_tsum_dyadicDuhamel_and_solBlockNorm_le` bounds the blockwise series and proves
  absolute convergence of its words (L7944–7955, L8344–8355, L8874–8918, R-032 item 6).

Every limit statement states its convergence or summability hypothesis on the space-time words
explicitly (issue #105, comment 7091943843). Two side conditions recur:
- `hB`, boundedness of `y ↦ B t y` at every `t ∈ (0, T]`, and finite dimension of `𝔤` and `E`:
  the proofs pass the spatial letter `∇_{B(t),i} = ∂_i + act (B t · i)` through a uniform
  limit by making its zeroth-order term converge uniformly, which uses `‖act (B t y i)‖`
  bounded in `y` (whether `hB` can be dropped is open); it holds for every `B` with
  `IsYMFlowOn S (Ioc 0 T) B`, by compactness of `𝕋²`;
- `0 < M` in the norm-level statements: the weights `M^{α−m}` must be positive for a finite
  block norm to control every word.

Junk values: the words are read only on `(0, T]`; at `t = T` the time letter is the one-sided
`derivWithin` (handled by `hasDerivWithinAt_Ioc_of_tendstoUniformlyOn`); `t = 0` is never used;
the Bochner junk `0` of `dyadicDuhamel` is excluded by explicit integrability hypotheses.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-! ## The one-sided endpoint: derivatives within `Ioc a b` of uniform limits -/

section Endpoint

/-- Internal (L2552–2554: the letter `∂_t` is `derivWithin … (Ioc 0 T)`, one-sided at `T`):
the `HasDerivWithinAt` version on `Ioc a b` of Mathlib's `hasDerivAt_of_tendstoUniformlyOn`.
At `s ∈ Ioo a b` the set `Ioc a b` is a neighbourhood of `s`, so `HasDerivWithinAt` is
`HasDerivAt` (`hasDerivWithinAt_iff_hasDerivAt`, `Ioc_mem_nhds`), and Mathlib's lemma applies on
the open set `Ioo a b`. At `s = b`, reflect: `f̃ n u = f n u` for `u ≤ b` and
`2 • f n b - f n (2 * b - u)` for `u > b` have `HasDerivAt` on `Ioo a (2 * b - a)`
(`HasDerivWithinAt.union` of `Iic b` and `Ici b`, `HasDerivWithinAt.comp` with `u ↦ 2 * b - u`);
their derivatives converge uniformly there; apply Mathlib's lemma to `f̃` and restrict to `Ioc a b`
(`HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.congr` on `Ioc a b`). Alternatively the mean
value inequality on the convex set `Ioc a b` (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`)
in the ε/3 argument of `difference_quotients_converge_uniformly`. -/
theorem hasDerivWithinAt_Ioc_of_tendstoUniformlyOn {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : Filter ι} [l.NeBot] {f f' : ι → ℝ → F} {g g' : ℝ → F} {a b : ℝ}
    (hf' : TendstoUniformlyOn f' g' l (Ioc a b))
    (hf : ∀ᶠ n in l, ∀ s ∈ Ioc a b, HasDerivWithinAt (f n) (f' n s) (Ioc a b) s)
    (hfg : ∀ s ∈ Ioc a b, Tendsto (fun n => f n s) l (𝓝 (g s))) :
    ∀ s ∈ Ioc a b, HasDerivWithinAt g (g' s) (Ioc a b) s := by
  intro s hs
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hev := Metric.tendstoUniformlyOn_iff.1 hf' (ε / 4) hε4
  obtain ⟨n, hn1, hn2⟩ := (hev.and hf).exists
  have hdiff : ∀ y ∈ Ioc a b,
      ‖(g y - f n y) - (g s - f n s)‖ ≤ (2 * (ε / 4)) * ‖y - s‖ := by
    intro y hy
    have ht : Tendsto (fun m => (f m y - f n y) - (f m s - f n s)) l
        (𝓝 ((g y - f n y) - (g s - f n s))) :=
      ((hfg y hy).sub tendsto_const_nhds).sub ((hfg s hs).sub tendsto_const_nhds)
    refine le_of_tendsto ht.norm ?_
    filter_upwards [hev, hf] with m hm1 hm2
    have hmv := (convex_Ioc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f m u - f n u) (f' := fun u => f' m u - f' n u) (C := 2 * (ε / 4))
      (fun u hu => (hm2 u hu).sub (hn2 u hu)) (fun u hu => by
        have h1 := hm1 u hu
        have h2 := hn1 u hu
        rw [dist_eq_norm] at h1 h2
        calc ‖f' m u - f' n u‖ = ‖(g' u - f' n u) - (g' u - f' m u)‖ := by
              congr 1
              abel
          _ ≤ ‖g' u - f' n u‖ + ‖g' u - f' m u‖ := norm_sub_le _ _
          _ ≤ 2 * (ε / 4) := by linarith) hs hy
    simpa using hmv
  have hloc := (hn2 s hs).isLittleO
  rw [Asymptotics.isLittleO_iff] at hloc
  filter_upwards [hloc hε4, self_mem_nhdsWithin] with y hy1 hy2
  have h3 : ‖(y - s) • (f' n s - g' s)‖ ≤ ε / 4 * ‖y - s‖ := by
    rw [norm_smul, mul_comm]
    have h := hn1 s hs
    rw [dist_eq_norm, ← norm_neg] at h
    gcongr
    simpa using h.le
  calc ‖g y - g s - (y - s) • g' s‖
      = ‖((g y - f n y) - (g s - f n s)) + (f n y - f n s - (y - s) • f' n s)
          + (y - s) • (f' n s - g' s)‖ := by
        congr 1
        rw [smul_sub]
        abel
    _ ≤ ‖(g y - f n y) - (g s - f n s)‖ + ‖f n y - f n s - (y - s) • f' n s‖
          + ‖(y - s) • (f' n s - g' s)‖ := norm_add₃_le
    _ ≤ (2 * (ε / 4)) * ‖y - s‖ + ε / 4 * ‖y - s‖ + ε / 4 * ‖y - s‖ := by
        gcongr
        exact hdiff y hy2
    _ = ε * ‖y - s‖ := by ring

end Endpoint

/-! ## Word bounds and Cauchy sequences (no finite dimension needed) -/

section WordBounds

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

/-- Internal (L8247–8253): a word at a time `t ∈ (0, T]` is bounded by `t^{η/2}` times its
weighted sup, for every field (no class hypothesis). `le_iSup₂` at `(t, x)` gives
`ofReal (t^{−η/2}) * ‖∇^w φ (t, x)‖ₑ ≤ weightedWordSup`; multiply by `ofReal (t^{η/2})` and use
`ENNReal.ofReal_mul`, `Real.rpow_add` (`t > 0`), `neg_div`, `add_neg_cancel`, `Real.rpow_zero`. -/
theorem enorm_spaceTimeDerivativeWord_le_weightedWordSup (η : ℝ) (φ : ℝ → Torus2 → E)
    (w : List (Option (Fin 2))) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖spaceTimeDerivativeWord act B T φ w t x‖ₑ ≤
      ENNReal.ofReal (t ^ (η / 2)) * weightedWordSup act B T η φ w := by
  have h : ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act B T φ w t x‖ₑ ≤
      weightedWordSup act B T η φ w := by
    unfold weightedWordSup
    exact le_iSup₂_of_le t ht (le_iSup
      (fun y : Torus2 => ENNReal.ofReal (t ^ (-η / 2)) *
        ‖spaceTimeDerivativeWord act B T φ w t y‖ₑ) x)
  calc
    _ = ENNReal.ofReal (t ^ (η / 2)) *
        (ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act B T φ w t x‖ₑ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
        ← Real.rpow_add ht.1, neg_div, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- Internal (L8247–8253; the summability hypothesis of the series lemmas from the source's
bounds `∑ᵢ ‖φᵢ‖_{S_M^{α,η}} < ∞`): if the block norms are summable and `M > 0`, then the weighted
sups of every word of order `≤ 10` are summable. With `m = parabolicOrder w` as `Fin 11` and
`w ∈ spaceTimeWords m` (`mem_spaceTimeWords_iff`, block A), `weightedWordSup_le_solBlockNorm`
termwise, `ENNReal.tsum_mul_left`, `ENNReal.tsum_le_tsum`, and the weight is positive and finite
(`Real.rpow_pos_of_pos`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`), so
`ENNReal.ne_top_of_mul_ne_top_right`. `0 < M` is needed: for `M = 0` the weights `0 ^ (α − m)`
vanish for `m ≠ α` and the block norm controls no word. -/
theorem tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top {ι : Type*} {α η M : ℝ}
    (hM : 0 < M) {φ : ι → ℝ → Torus2 → E}
    (h : ∑' i, solBlockNorm act B T α η M (φ i) ≠ ⊤) :
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤ := by
  intro w hw
  let m : Fin 11 := ⟨parabolicOrder w, by omega⟩
  have hm : w ∈ spaceTimeWords m := (mem_spaceTimeWords_iff _ _).2 rfl
  have hweight : ENNReal.ofReal (M ^ (α - (m : ℕ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne'
  have hle : ENNReal.ofReal (M ^ (α - (m : ℕ))) *
      (∑' i, weightedWordSup act B T η (φ i) w) ≤ ∑' i, solBlockNorm act B T α η M (φ i) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => weightedWordSup_le_solBlockNorm α η M (φ i) m hm
  intro htop
  rw [htop, ENNReal.mul_top hweight] at hle
  exact h (top_le_iff.mp hle)

private theorem rpow_le_max_endpoints {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b) (p : ℝ) :
    t ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (ha.le.trans ht.1) ht.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha ht.1 hp).trans (le_max_left _ _)

/-- Internal (L8247–8253; completeness of `local:eq-ball`, L10575–10610): a Cauchy family for
`S_M^{α,η}` (`M > 0`) of fields in the class has uniformly Cauchy words of order `≤ 10` on every
`[a, T] × 𝕋²`, `a > 0`. On the class the word of `φ p.1 − φ p.2` is the difference
(`spaceTimeDerivativeWord_sub`); by `enorm_spaceTimeDerivativeWord_le_weightedWordSup` and
`weightedWordSup_le_solBlockNorm` its norm at `(s, y)`, `a ≤ s ≤ T`, is at most
`max (a^{η/2}) (T^{η/2}) * M^{m−α} * solBlockNorm (φ p.1 − φ p.2)`; conclude with
`Metric.uniformity_basis_dist` and `ENNReal.tendsto_nhds_zero`. If `a > T` the set is empty. -/
theorem uniformCauchySeqOn_spaceTimeDerivativeWord_of_solBlockNorm {ι : Type*} {l : Filter ι}
    {α η M : ℝ} (hM : 0 < M) {φ : ι → ℝ → Torus2 → E}
    (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hcau : Tendsto (fun p : ι × ι => solBlockNorm act B T α η M (φ p.1 - φ p.2)) (l ×ˢ l)
      (𝓝 0))
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) {a : ℝ} (ha : 0 < a) :
    UniformCauchySeqOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w)) l
      (Icc a T ×ˢ univ) := by
  let m : Fin 11 := ⟨parabolicOrder w, by omega⟩
  have hm : w ∈ spaceTimeWords m := (mem_spaceTimeWords_iff _ _).2 rfl
  let c := ENNReal.ofReal (M ^ ((m : ℕ) - α))
  have hcancel : c * ENNReal.ofReal (M ^ (α - (m : ℕ))) = 1 := by
    dsimp [c]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _), ← Real.rpow_add hM]
    rw [show ((m : ℕ) : ℝ) - α + (α - (m : ℕ)) = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  let d := ENNReal.ofReal (max (a ^ (η / 2)) (T ^ (η / 2))) * c
  have hd : d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsmall : Tendsto
      (fun p : ι × ι => d * solBlockNorm act B T α η M (φ p.1 - φ p.2)) (l ×ˢ l) (𝓝 0) := by
    simpa [Function.comp_def, mul_comm d] using
      ((ENNReal.continuous_mul_const hd).tendsto 0).comp hcau
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  filter_upwards [(tendsto_order.1 hsmall).2 _ (ENNReal.ofReal_pos.mpr hε)] with p hp z hz
  have ht : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hz.1.1, hz.1.2⟩
  apply hsub
  rw [← edist_lt_ofReal, edist_dist, dist_eq_norm, ofReal_norm]
  change ‖spaceTimeDerivativeWord act B T (φ p.1) w z.1 z.2 -
    spaceTimeDerivativeWord act B T (φ p.2) w z.1 z.2‖ₑ < ENNReal.ofReal ε
  have hsubWord := congrFun (spaceTimeDerivativeWord_sub (hφ p.1) (hφ p.2) hw z.1 ht) z.2
  rw [Pi.sub_apply] at hsubWord
  rw [← hsubWord]
  refine lt_of_le_of_lt ?_ hp
  have hweight := weightedWordSup_le_solBlockNorm (act := act) (B := B) (T := T) α η M
    (φ p.1 - φ p.2) m hm
  have hword : weightedWordSup act B T η (φ p.1 - φ p.2) w ≤
      c * solBlockNorm act B T α η M (φ p.1 - φ p.2) := by
    simpa only [← mul_assoc, hcancel, one_mul] using mul_le_mul_right hweight c
  refine (enorm_spaceTimeDerivativeWord_le_weightedWordSup (act := act) (B := B)
    η _ w ht z.2).trans ?_
  dsimp [d]
  rw [mul_assoc]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal (rpow_le_max_endpoints ha hz.1 _)) hword bot_le bot_le

end WordBounds

/-! ## Uniform limits and absolutely summable series of fields -/

section WordLimits

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

private theorem spaceTimeDerivativeWord_limit_with_derivative {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : ι → ℝ → Torus2 → E} {ψ : ℝ → Torus2 → E}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hlim : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => φ n t x) l (𝓝 (ψ t x)))
    (hc : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
      UniformCauchySeqOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
        l (Icc a T ×ˢ univ))
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
    (∀ a : ℝ, 0 < a →
      TendstoUniformlyOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
        (Function.uncurry (spaceTimeDerivativeWord act B T ψ w)) l (Icc a T ×ˢ univ)) ∧
    (match w with
    | [] => True
    | none :: v => ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        DifferentiableWithinAt ℝ (fun s => spaceTimeDerivativeWord act B T ψ v s x) (Ioc 0 T) t
    | some i :: v => ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        DifferentiableAt ℝ (fun τ : ℝ =>
          spaceTimeDerivativeWord act B T ψ v t (x + Pi.single i (τ : AddCircle (2 * Real.pi)))) 0)
    := by
  induction w with
  | nil =>
      exact ⟨fun a ha => (hc [] hw a ha).tendstoUniformlyOn_of_tendsto
        (fun z hz => hlim z.1 ⟨ha.trans_le hz.1.1, hz.1.2⟩ z.2), trivial⟩
  | cons head w ih =>
      have hw' : parabolicOrder w ≤ 10 := by
        cases head <;> simp only [parabolicOrder_cons, Option.elim] at hw <;> omega
      specialize ih hw'
      let g := fun t x =>
        limUnder l (fun n => spaceTimeDerivativeWord act B T (φ n) (head :: w) t x)
      have hg : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          Tendsto (fun n => spaceTimeDerivativeWord act B T (φ n) (head :: w) t x) l
            (𝓝 (g t x)) := by
        intro t ht x
        have htx : (t, x) ∈ Icc t T ×ˢ (univ : Set Torus2) := ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
        exact tendsto_nhds_limUnder
          (cauchy_map_iff_exists_tendsto.1 ((hc _ hw t ht.1).cauchy_map htx))
      have hgu (a : ℝ) (ha : 0 < a) :
          TendstoUniformlyOn
            (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) (head :: w)))
            (Function.uncurry g) l (Icc a T ×ˢ univ) :=
        (hc _ hw a ha).tendstoUniformlyOn_of_tendsto
          (fun z hz => hg z.1 ⟨ha.trans_le hz.1.1, hz.1.2⟩ z.2)
      suffices h :
          (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
            spaceTimeDerivativeWord act B T ψ (head :: w) t x = g t x) ∧
          (match head with
          | none => ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              DifferentiableWithinAt ℝ
                (fun s => spaceTimeDerivativeWord act B T ψ w s x) (Ioc 0 T) t
          | some i => ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              DifferentiableAt ℝ (fun τ : ℝ => spaceTimeDerivativeWord act B T ψ w t
                (x + Pi.single i (τ : AddCircle (2 * Real.pi)))) 0) by
        refine ⟨fun a ha => (hgu a ha).congr_right
          (fun z hz => (h.1 z.1 ⟨ha.trans_le hz.1.1, hz.1.2⟩ z.2).symm), ?_⟩
        cases head <;> exact h.2
      cases head with
      | none =>
          have horder : parabolicOrder w ≤ 8 := by
            simp only [parabolicOrder_cons, Option.elim] at hw
            omega
          have hder (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
              HasDerivWithinAt (fun s => spaceTimeDerivativeWord act B T ψ w s x)
                (g t x) (Ioc 0 T) t := by
            have ha : 0 < t / 2 := by linarith [ht.1]
            have hat : t / 2 < t := by linarith [ht.1]
            have hu := ((hgu (t / 2) ha).comp (fun s : ℝ => (s, x))).mono
              (fun s (hs : s ∈ Ioc (t / 2) T) => ⟨⟨hs.1.le, hs.2⟩, mem_univ _⟩)
            have hv := hasDerivWithinAt_Ioc_of_tendstoUniformlyOn
              (a := t / 2) (b := T) hu
              (Eventually.of_forall fun n s hs => by
                have hs' : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans hs.1, hs.2⟩
                have hd : HasDerivWithinAt (fun u => spaceTimeDerivativeWord act B T (φ n) w u x)
                    (spaceTimeDerivativeWord act B T (φ n) (none :: w) s x) (Ioc 0 T) s :=
                  ((hφ n w hw').2.1 horder s hs' x).hasDerivWithinAt
                exact hd.mono (Ioc_subset_Ioc_left ha.le))
              (fun s hs => (ih.1 (t / 2) ha).tendsto_at
                (show (s, x) ∈ Icc (t / 2) T ×ˢ univ from ⟨⟨hs.1.le, hs.2⟩, mem_univ _⟩))
              t ⟨hat, ht.2⟩
            apply hv.mono_of_mem_nhdsWithin
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat : Ioi (t / 2) ∈ 𝓝 t),
              self_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs hs'
            exact ⟨hs, hs'.2⟩
          refine ⟨fun t ht x => ?_, fun t ht x => (hder t ht x).differentiableWithinAt⟩
          exact (hder t ht x).derivWithin (uniqueDiffOn_Ioc (0 : ℝ) T t ht)
      | some i =>
          have horder : parabolicOrder w ≤ 9 := by
            simp only [parabolicOrder_cons, Option.elim] at hw
            omega
          have hder (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
              HasDerivAt (fun τ : ℝ => spaceTimeDerivativeWord act B T ψ w t
                (x + Pi.single i (τ : AddCircle (2 * Real.pi))))
                (g t x - act (B t x i) (spaceTimeDerivativeWord act B T ψ w t x)) 0 := by
            let y := fun τ : ℝ => x + Pi.single i (τ : AddCircle (2 * Real.pi))
            let A : 𝔤 →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
              ((LinearMap.toContinuousLinearMap :
                (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap ∘ₗ act)
            have hA (X : 𝔤) (v : E) : A X v = act X v := rfl
            obtain ⟨C, hC⟩ := hB t ht
            let c := 1 + ‖A‖ * max C 0
            have hcpos : 0 < c := by
              change 0 < 1 + ‖A‖ * max C 0
              positivity
            have hbound (z : Torus2) (v : E) : ‖act (B t z i) v‖ ≤ c * ‖v‖ := by
              rw [← hA]
              refine (A.le_opNorm₂ _ _).trans ?_
              have hi := (PiLp.norm_apply_le (B t z) i).trans ((hC z).trans (le_max_left C 0))
              have hcoef : ‖A‖ * ‖B t z i‖ ≤ c := calc
                _ ≤ ‖A‖ * max C 0 := mul_le_mul_of_nonneg_left hi (norm_nonneg A)
                _ ≤ 1 + ‖A‖ * max C 0 := le_add_of_nonneg_left (by norm_num)
              exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg v)
            have hfd : TendstoUniformly
                (fun n τ => spaceTimeDerivativeWord act B T (φ n) (some i :: w) t (y τ) -
                  act (B t (y τ) i) (spaceTimeDerivativeWord act B T (φ n) w t (y τ)))
                (fun τ => g t (y τ) -
                  act (B t (y τ) i) (spaceTimeDerivativeWord act B T ψ w t (y τ))) l := by
              rw [← tendstoUniformlyOn_univ, Metric.tendstoUniformlyOn_iff]
              intro ε hε
              have hε' : 0 < ε / (2 * c) := by positivity
              filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hgu t ht.1) (ε / 2) (by positivity),
                Metric.tendstoUniformlyOn_iff.1 (ih.1 t ht.1) (ε / (2 * c)) hε']
                with n h₁ h₂ τ _
              have hmem : (t, y τ) ∈ Icc t T ×ˢ univ := ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
              specialize h₁ _ hmem
              specialize h₂ _ hmem
              rw [dist_eq_norm] at h₁ h₂ ⊢
              rw [sub_sub_sub_comm, ← map_sub]
              have hsmall : ‖act (B t (y τ) i)
                  (spaceTimeDerivativeWord act B T ψ w t (y τ) -
                    spaceTimeDerivativeWord act B T (φ n) w t (y τ))‖ < ε / 2 := by
                refine (hbound _ _).trans_lt ?_
                have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * c)).mp h₂
                change ‖spaceTimeDerivativeWord act B T ψ w t (y τ) -
                  spaceTimeDerivativeWord act B T (φ n) w t (y τ)‖ * (2 * c) < ε at hlt
                linarith only [hlt]
              exact (norm_sub_le _ _).trans_lt ((add_lt_add h₁ hsmall).trans_le (by linarith))
            have hall : ∀ᶠ n in l, ∀ τ : ℝ,
                HasDerivAt (fun δ : ℝ => spaceTimeDerivativeWord act B T (φ n) w t (y δ))
                  (spaceTimeDerivativeWord act B T (φ n) (some i :: w) t (y τ) -
                    act (B t (y τ) i) (spaceTimeDerivativeWord act B T (φ n) w t (y τ))) τ := by
              filter_upwards with n τ
              have h := ((hφ n w hw').2.2 horder t ht (y τ) i).hasDerivAt
              have h' := HasDerivAt.comp_sub_const τ τ (by simpa only [sub_self] using h)
              have hpath :
                  (fun δ : ℝ => spaceTimeDerivativeWord act B T (φ n) w t
                    (y τ + Pi.single i ((δ - τ : ℝ) : AddCircle (2 * Real.pi)))) =
                  (fun δ => spaceTimeDerivativeWord act B T (φ n) w t (y δ)) := by
                funext δ
                congr 1
                dsimp [y]
                rw [add_assoc, ← Pi.single_add, add_comm (τ : AddCircle (2 * Real.pi)),
                  sub_add_cancel]
              rw [hpath] at h'
              simpa only [spaceTimeDerivativeWord, covD, torusPartial, add_sub_cancel_right]
                using h'
            have h := hasDerivAt_of_tendstoUniformly hfd hall (fun τ =>
              (ih.1 t ht.1).tendsto_at
                (show (t, y τ) ∈ Icc t T ×ˢ univ from ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩)) 0
            simpa [y] using h
          refine ⟨fun t ht x => ?_, fun t ht x => (hder t ht x).differentiableAt⟩
          change torusPartial i (spaceTimeDerivativeWord act B T ψ w t) x +
            act (B t x i) (spaceTimeDerivativeWord act B T ψ w t x) = g t x
          rw [torusPartial, (hder t ht x).deriv, sub_add_cancel]

/-- Internal (L2552–2556, A1; completeness of `local:eq-ball`, L10575–10610): words of order
`≤ 10` pass to uniform limits. Hypotheses: the fields are in the class, converge pointwise on
`(0, T]` to `ψ`, and every word of order `≤ 10` is uniformly Cauchy on every `[a, T] × 𝕋²`.
Conclusion: each such word of `ψ` is the uniform limit there.
Route: induction on `w`, for all `a > 0` at once; each limit `g_w` exists
(`UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`, `E` complete) and the claim is
`∇^w ψ = g_w` on `(0, T] × 𝕋²`.
- `[]`: `hlim`.
- `none :: w` (`order w ≤ 8`): fix `t ∈ (0, T]`, `x`, `0 < a < t`. `s ↦ ∇^w φ n (s, x)` has
  `HasDerivWithinAt … (Ioc 0 T)` with derivative `∇^{none :: w} φ n (s, x)` (second conjunct
  of the class); restrict to `Ioc a T` (`HasDerivWithinAt.mono`). Apply
  `hasDerivWithinAt_Ioc_of_tendstoUniformlyOn` with the uniform limits of the induction
  hypothesis, then go back to `Ioc 0 T` (`HasDerivWithinAt.mono_of_mem_nhdsWithin`,
  `Ioc_mem_nhdsWithin_Ioc`). Conclude with `derivWithin_congr` (equality of `∇^w ψ` and `g_w` on
  `Ioc 0 T`) and `HasDerivWithinAt.derivWithin` (`uniqueDiffOn_Ioc`).
- `some i :: w` (`order w ≤ 9`): fix `t ∈ (0, T]`. The maps `τ ↦ ∇^w φ n (t, x + τ eᵢ)` have
  `HasDerivAt` at every `τ` (third conjunct at `x + τ eᵢ`, `AddCircle.coe_add`,
  `Pi.single_add`). The derivative is `∇^{i :: w} φ n − act (B t · i) (∇^w φ n)` at
  `x + τ eᵢ`, which converges uniformly in `τ`: by `hB` and finite dimension,
  `‖act (B t y i) v‖ ≤ C ‖v‖` uniformly in `y` (`LinearMap.toContinuousLinearMap`,
  `PiLp.norm_apply_le`). Apply `hasDerivAt_of_tendstoUniformly`, then the continuity of
  `act (B t x i)` for the zeroth-order term.
The class conjuncts make every word a genuine derivative, so no `derivWithin`/`deriv` junk enters.
`hB` is used only in the spatial step. -/
theorem tendstoUniformlyOn_spaceTimeDerivativeWord {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : ι → ℝ → Torus2 → E} {ψ : ℝ → Torus2 → E}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hlim : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => φ n t x) l (𝓝 (ψ t x)))
    (hc : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
      UniformCauchySeqOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
        l (Icc a T ×ˢ univ))
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
      (Function.uncurry (spaceTimeDerivativeWord act B T ψ w)) l (Icc a T ×ˢ univ) := by
  exact (spaceTimeDerivativeWord_limit_with_derivative hB hφ hlim hc w hw).1 a ha

/-- Internal (A1, ruling 17; L10575–10610): the class is closed under the limits of
`tendstoUniformlyOn_spaceTimeDerivativeWord` (same hypotheses).
- Continuity: on `Icc a T ×ˢ univ` each word of `ψ` is a uniform limit of continuous functions
  (`TendstoUniformlyOn.continuousOn`, first conjunct restricted by `ContinuousOn.mono`), and
  `Icc (t / 2) T ×ˢ univ` is a neighbourhood of `(t, x)` within `Ioc 0 T ×ˢ univ`
  (`ContinuousWithinAt.mono_of_mem_nhdsWithin`).
- Differentiability: the two derivative facts are the `HasDerivWithinAt` and `HasDerivAt`
  produced in the proof of `tendstoUniformlyOn_spaceTimeDerivativeWord`. The worker should share
  one private lemma for both statements. -/
theorem isParabolicC10On_of_uniformCauchySeqOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : ι → ℝ → Torus2 → E} {ψ : ℝ → Torus2 → E}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hlim : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => φ n t x) l (𝓝 (ψ t x)))
    (hc : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
      UniformCauchySeqOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
        l (Icc a T ×ˢ univ)) :
    IsParabolicC10On act B T ψ := by
  intro w hw
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ hx
    have ha : 0 < t / 2 := by linarith [hx.1.1]
    have hat : t / 2 < t := by linarith [hx.1.1]
    have hu := tendstoUniformlyOn_spaceTimeDerivativeWord hB hφ hlim hc hw ha
    have hs : Icc (t / 2) T ×ˢ (univ : Set Torus2) ⊆ Ioc 0 T ×ˢ univ :=
      fun _ hz => ⟨⟨ha.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
    have hcont := hu.continuousOn (Frequently.of_forall fun n => (hφ n w hw).1.mono hs)
    have hwithin : Icc (t / 2) T ×ˢ (univ : Set Torus2) ∈ 𝓝[Ioc 0 T ×ˢ univ] (t, x) := by
      rw [nhdsWithin_prod_eq]
      refine prod_mem_prod ?_ self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat : Ioi (t / 2) ∈ 𝓝 t),
        self_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs hs'
      exact ⟨hs.le, hs'.2⟩
    exact (hcont (t, x) ⟨⟨hat.le, hx.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hwithin
  · intro hw₈
    exact (spaceTimeDerivativeWord_limit_with_derivative hB hφ hlim hc (none :: w)
      (by simp only [parabolicOrder_cons, Option.elim]; omega)).2
  · intro hw₉ t ht x i
    exact (spaceTimeDerivativeWord_limit_with_derivative hB hφ hlim hc (some i :: w)
      (by simp only [parabolicOrder_cons, Option.elim]; omega)).2 t ht x

omit [FiniteDimensional ℝ 𝔤] in
private theorem spaceTimeDerivativeWord_partialSums {ι : Type*} {φ : ι → ℝ → Torus2 → E}
    (η : ℝ) (hφ : ∀ i, IsParabolicC10On act B T (φ i))
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10)
    (hs : ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun F : Finset ι => Function.uncurry (spaceTimeDerivativeWord act B T (∑ i ∈ F, φ i) w))
      (fun z : ℝ × Torus2 => ∑' i, spaceTimeDerivativeWord act B T (φ i) w z.1 z.2)
      atTop (Icc a T ×ˢ univ) := by
  let c := max (a ^ (η / 2)) (T ^ (η / 2))
  have h :=
    tendstoUniformlyOn_tsum (f := fun i (z : ℝ × Torus2) =>
      spaceTimeDerivativeWord act B T (φ i) w z.1 z.2)
      ((ENNReal.summable_toReal hs).mul_left c) (s := Icc a T ×ˢ univ) (fun i z hz => by
        have ht : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hz.1.1, hz.1.2⟩
        have hle := enorm_spaceTimeDerivativeWord_le_weightedWordSup
          (act := act) (B := B) η (φ i) w ht z.2
        have htop : weightedWordSup act B T η (φ i) w ≠ ⊤ := ne_top_of_tsum_ne_top hs i
        have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hle
        rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)]
          at hle'
        exact hle'.trans
          (mul_le_mul_of_nonneg_right (rpow_le_max_endpoints ha hz.1 _) ENNReal.toReal_nonneg))
  refine h.congr (Eventually.of_forall fun F z hz => ?_)
  have ht : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hz.1.1, hz.1.2⟩
  simpa only [Function.uncurry, Finset.sum_apply] using
    (congrFun (spaceTimeDerivativeWord_finset_sum F (fun i _ => hφ i) hw z.1 ht) z.2).symm

omit [FiniteDimensional ℝ 𝔤] in
private theorem spaceTimeWord_partialSums_limit_data {ι : Type*} {φ : ι → ℝ → Torus2 → E}
    (η : ℝ) (hφ : ∀ i, IsParabolicC10On act B T (φ i))
    (hs : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤) :
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Tendsto (fun F : Finset ι => (∑ i ∈ F, φ i) t x) atTop (𝓝 (∑' i, φ i t x))) ∧
    (∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
      UniformCauchySeqOn (fun F : Finset ι =>
        Function.uncurry (spaceTimeDerivativeWord act B T (∑ i ∈ F, φ i) w))
        atTop (Icc a T ×ˢ univ)) := by
  refine ⟨?_, fun w hw a ha =>
    (spaceTimeDerivativeWord_partialSums η hφ hw (hs w hw) ha).uniformCauchySeqOn⟩
  intro t ht x
  have hw : parabolicOrder ([] : List (Option (Fin 2))) ≤ 10 := by decide
  exact (spaceTimeDerivativeWord_partialSums η hφ hw (hs [] hw) ht.1).tendsto_at
    (show (t, x) ∈ Icc t T ×ˢ univ from ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩)

/-- Internal (L2552–2556; ruling 6; L8653–8666): the words of order `≤ 10` of an absolutely
summable pointwise `tsum` of fields in the class are the `tsum`s of the words at every
`(t, x) ∈ (0, T] × 𝕋²`. The hypothesis `hs` is summability, in `ℝ≥0∞`, of the weighted sups of
all words of order `≤ 10`; `tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top` derives it
from summable block norms.
Route: `tendstoUniformlyOn_spaceTimeDerivativeWord` along `atTop : Filter (Finset ι)` for the
partial sums `∑ i ∈ F, φ i` (in the class by `IsParabolicC10On.finset_sum`):
- their words on `(0, T]` are the partial sums of the words (`spaceTimeDerivativeWord_finset_sum`);
- on `[a, T] × 𝕋²` the words are bounded by `max (a^{η/2}) (T^{η/2}) * (weightedWordSup …).toReal`
  (`enorm_spaceTimeDerivativeWord_le_weightedWordSup`), which is summable
  (`ENNReal.summable_toReal`);
- so they converge uniformly (`tendstoUniformlyOn_tsum`, `TendstoUniformlyOn.congr`) and are
  uniformly Cauchy (`TendstoUniformlyOn.uniformCauchySeqOn`);
- `hlim` is `Summable.hasSum` (`Summable.of_norm_bounded`, the word `[]`).
Evaluate the uniform limit at `(t, x)` with `a = t` (`TendstoUniformlyOn.tendsto_at`). -/
theorem hasSum_spaceTimeDerivativeWord_tsum {ι : Type*} {φ : ι → ℝ → Torus2 → E} (η : ℝ)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ i, IsParabolicC10On act B T (φ i))
    (hs : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      HasSum (fun i => spaceTimeDerivativeWord act B T (φ i) w t x)
        (spaceTimeDerivativeWord act B T (fun s y => ∑' i, φ i s y) w t x) := by
  intro t ht x
  have data := spaceTimeWord_partialSums_limit_data η hφ hs
  have htx : (t, x) ∈ Icc t T ×ˢ (univ : Set Torus2) := ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
  have h := (tendstoUniformlyOn_spaceTimeDerivativeWord hB
    (fun F : Finset ι => IsParabolicC10On.finset_sum F (fun i _ => hφ i))
    data.1 data.2 hw ht.1).tendsto_at htx
  change Tendsto (fun F : Finset ι => ∑ i ∈ F, spaceTimeDerivativeWord act B T (φ i) w t x)
    atTop _
  refine h.congr (fun F => ?_)
  simpa only [Function.uncurry_apply_pair, Finset.sum_apply] using
    congrFun (spaceTimeDerivativeWord_finset_sum F (fun i _ => hφ i) hw t ht) x

/-- Internal (A1, ruling 17; ruling 6): the class is closed under absolutely summable pointwise
`tsum`s (hypotheses of `hasSum_spaceTimeDerivativeWord_tsum`). Same partial-sum data, then
`isParabolicC10On_of_uniformCauchySeqOn`. -/
theorem isParabolicC10On_tsum {ι : Type*} {φ : ι → ℝ → Torus2 → E} (η : ℝ)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ i, IsParabolicC10On act B T (φ i))
    (hs : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤) :
    IsParabolicC10On act B T (fun s y => ∑' i, φ i s y) := by
  have data := spaceTimeWord_partialSums_limit_data η hφ hs
  exact isParabolicC10On_of_uniformCauchySeqOn hB
    (fun F : Finset ι => IsParabolicC10On.finset_sum F (fun i _ => hφ i)) data.1 data.2

/-- Internal (L8247–8253, L8660–8666): a weighted sup of a word of order `≤ 10` of an absolutely
summable `tsum` is at most the `tsum` of the weighted sups, for any weight exponent `ζ` (the
hypothesis `hs` is at `η`). Pointwise on `(0, T] × 𝕋²` by `hasSum_spaceTimeDerivativeWord_tsum`:
`‖∑' vᵢ‖ₑ ≤ ∑' ‖vᵢ‖ₑ` (`norm_tsum_le_tsum_norm`, `ENNReal.ofReal_tsum_of_nonneg`,
`ofReal_norm_eq_enorm`), then `ENNReal.tsum_mul_left`, `ENNReal.tsum_le_tsum` with `le_iSup₂`,
and `iSup₂_le`. -/
theorem weightedWordSup_tsum_le {ι : Type*} {φ : ι → ℝ → Torus2 → E} (η ζ : ℝ)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ i, IsParabolicC10On act B T (φ i))
    (hs : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∑' i, weightedWordSup act B T η (φ i) w ≠ ⊤)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    weightedWordSup act B T ζ (fun s y => ∑' i, φ i s y) w ≤
      ∑' i, weightedWordSup act B T ζ (φ i) w := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have h := hasSum_spaceTimeDerivativeWord_tsum η hB hφ hs hw t ht x
  rw [← h.tsum_eq]
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  unfold weightedWordSup
  exact le_iSup₂_of_le t ht (le_iSup
    (fun y : Torus2 => ENNReal.ofReal (t ^ (-ζ / 2)) *
      ‖spaceTimeDerivativeWord act B T (φ i) w t y‖ₑ) x)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal (L10691, `‖R_ε‖_{L^∞} ≲ ∑_N N^{−(1−λ)} ‖R_{ε,N}‖`; L7936, `A = ∑ A_N`): the weighted
sup of the empty word (the value itself) of a pointwise `tsum` is at most the `tsum` of the
weighted sups, with no hypotheses. Pointwise `‖∑' vᵢ‖ₑ ≤ ∑' ‖vᵢ‖ₑ` (`enorm_tsum_le_tsum_enorm`;
the junk value `0` off summability is also bounded), then `ENNReal.tsum_mul_left`,
`ENNReal.tsum_le_tsum` with `le_iSup₂`, and `iSup₂_le`. -/
theorem weightedWordSup_nil_tsum_le {ι : Type*} (η : ℝ) (φ : ι → ℝ → Torus2 → E) :
    weightedWordSup act B T η (fun s y => ∑' i, φ i s y) [] ≤
      ∑' i, weightedWordSup act B T η (φ i) [] := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖∑' i, φ i t x‖ₑ ≤ _
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  unfold weightedWordSup
  exact le_iSup₂_of_le t ht (le_iSup
    (fun y : Torus2 => ENNReal.ofReal (t ^ (-η / 2)) * ‖φ i t y‖ₑ) x)

private theorem ennreal_add_liminf_le {ι : Type*} {l : Filter ι} {u v : ι → ℝ≥0∞} :
    liminf u l + liminf v l ≤ liminf (fun n => u n + v n) l := by
  rw [liminf_eq (u := u), liminf_eq (u := v), sSup_eq_iSup, sSup_eq_iSup]
  refine ENNReal.biSup_add_biSup_le' (f := id) (g := id)
    (p := fun a : ℝ≥0∞ => ∀ᶠ n in l, a ≤ u n) (q := fun a : ℝ≥0∞ => ∀ᶠ n in l, a ≤ v n)
    ⟨0, Eventually.of_forall fun _ => bot_le⟩ ⟨0, Eventually.of_forall fun _ => bot_le⟩ ?_
  intro a ha b hb
  exact le_liminf_of_le (h := (ha.and hb).mono fun _ h => add_le_add h.1 h.2)

/-- Internal (L8247–8253, ruling 7; L8660–8666): lower semicontinuity of `S_M^{α,η}` under the
limits of `tendstoUniformlyOn_spaceTimeDerivativeWord` (same hypotheses; no condition on `M`).
`ψ` is in the class (`isParabolicC10On_of_uniformCauchySeqOn`), so `solBlockNorm_le_of_forall`.
For each `m` and each word of order `m`, at every `(t, x) ∈ (0, T] × 𝕋²` the weighted value of
`ψ` is the limit of those of `φ n` (`TendstoUniformlyOn.tendsto_at`,
`ENNReal.continuous_ofReal`, `continuous_enorm`). So it is `≤ liminf` of their weighted sups
(`Tendsto.liminf_eq`, `liminf_le_liminf`, `iSup₂_le`). The finite word sum uses superadditivity
of `liminf` (`ENNReal.le_liminf_add`, or induction on the list), and the weight uses
`ENNReal.liminf_const_mul` (finite weight). Finally the `m`-th term of `φ n` is `≤ solBlockNorm`
(`le_iSup` when `φ n` is in the class, `le_top` otherwise). -/
theorem solBlockNorm_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot] (α η M : ℝ)
    {φ : ι → ℝ → Torus2 → E} {ψ : ℝ → Torus2 → E}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hlim : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => φ n t x) l (𝓝 (ψ t x)))
    (hc : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ a : ℝ, 0 < a →
      UniformCauchySeqOn (fun n => Function.uncurry (spaceTimeDerivativeWord act B T (φ n) w))
        l (Icc a T ×ˢ univ)) :
    solBlockNorm act B T α η M ψ ≤ liminf (fun n => solBlockNorm act B T α η M (φ n)) l := by
  have hψ := isParabolicC10On_of_uniformCauchySeqOn hB hφ hlim hc
  have hword (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      weightedWordSup act B T η ψ w ≤ liminf (fun n => weightedWordSup act B T η (φ n) w) l := by
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have htx : (t, x) ∈ Icc t T ×ˢ (univ : Set Torus2) := ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
    have h := (tendstoUniformlyOn_spaceTimeDerivativeWord hB hφ hlim hc hw ht.1).tendsto_at htx
    have hval := ((ENNReal.continuous_const_mul (a := ENNReal.ofReal (t ^ (-η / 2)))
      ENNReal.ofReal_ne_top).tendsto ‖spaceTimeDerivativeWord act B T ψ w t x‖ₑ).comp h.enorm
    refine hval.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    unfold weightedWordSup
    exact le_iSup₂_of_le t ht (le_iSup
      (fun y : Torus2 => ENNReal.ofReal (t ^ (-η / 2)) *
        ‖spaceTimeDerivativeWord act B T (φ n) w t y‖ₑ) x)
  have hlist (ws : List (List (Option (Fin 2))))
      (hws : ∀ w ∈ ws, parabolicOrder w ≤ 10) :
      (ws.map (weightedWordSup act B T η ψ)).sum ≤
        liminf (fun n => (ws.map (weightedWordSup act B T η (φ n))).sum) l := by
    induction ws with
    | nil => exact bot_le
    | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (add_le_add (hword w (hws w List.mem_cons_self))
          (ih fun v hv => hws v (List.mem_cons_of_mem _ hv))).trans ?_
        exact ennreal_add_liminf_le (u := fun n => weightedWordSup act B T η (φ n) w)
          (v := fun n => (ws.map (weightedWordSup act B T η (φ n))).sum)
  refine solBlockNorm_le_of_forall hψ fun m => ?_
  have hm (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords m) :
      parabolicOrder w ≤ 10 :=
    ((mem_spaceTimeWords_iff _ _).1 hw).le.trans (Nat.le_of_lt_succ m.isLt)
  have hle := hlist (spaceTimeWords m) hm
  calc
    _ ≤ ENNReal.ofReal (M ^ (α - (m : ℕ))) *
        liminf (fun n => weightedSpaceTimeSup act B T η (φ n) m) l :=
      mul_le_mul_right hle _
    _ = liminf (fun n => ENNReal.ofReal (M ^ (α - (m : ℕ))) *
        weightedSpaceTimeSup act B T η (φ n) m) l :=
      (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => by
      rw [solBlockNorm, ite_eq_left (hφ n)]
      exact le_iSup (fun j : Fin 11 => ENNReal.ofReal (M ^ (α - (j : ℕ))) *
        weightedSpaceTimeSup act B T η (φ n) j) m)

/-- Internal (L8247–8253, ruling 6, ruling 7; the double sums of §7.3, e.g. L8858–8920):
countable subadditivity of `S_M^{α,η}` for the pointwise `tsum`, for `M > 0` and every family.
If the right side is `⊤` there is nothing to prove (`le_top`). Otherwise:
- every `φ i` is in the class (`ne_top_of_tsum_ne_top`,
  `isParabolicC10On_of_solBlockNorm_ne_top`);
- `hs` holds (`tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top`);
- the partial sums satisfy the hypotheses of `solBlockNorm_le_liminf` along
  `atTop : Filter (Finset ι)` (as in `hasSum_spaceTimeDerivativeWord_tsum`).
Then `solBlockNorm_sum_le` bounds each partial sum, and
`liminf (∑ i ∈ F, ‖φ i‖) = ∑' i, ‖φ i‖` (`ENNReal.summable.hasSum`, `Tendsto.liminf_eq`). -/
theorem solBlockNorm_tsum_le {ι : Type*} (α η : ℝ) {M : ℝ} (hM : 0 < M)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (φ : ι → ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (fun s y => ∑' i, φ i s y) ≤
      ∑' i, solBlockNorm act B T α η M (φ i) := by
  by_cases h : ∑' i, solBlockNorm act B T α η M (φ i) = ⊤
  · rw [h]
    exact le_top
  have hφ (i : ι) : IsParabolicC10On act B T (φ i) :=
    isParabolicC10On_of_solBlockNorm_ne_top (ne_top_of_tsum_ne_top h i)
  have data := spaceTimeWord_partialSums_limit_data η hφ
    (tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top hM h)
  have hsum : Tendsto (fun F : Finset ι => ∑ i ∈ F, solBlockNorm act B T α η M (φ i)) atTop
      (𝓝 (∑' i, solBlockNorm act B T α η M (φ i))) := CompleteLattice.summable.hasSum
  calc
    _ ≤ liminf (fun F : Finset ι => solBlockNorm act B T α η M (∑ i ∈ F, φ i)) atTop :=
      solBlockNorm_le_liminf α η M hB
        (fun F => IsParabolicC10On.finset_sum F (fun i _ => hφ i)) data.1 data.2
    _ ≤ liminf (fun F : Finset ι => ∑ i ∈ F, solBlockNorm act B T α η M (φ i)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun F => solBlockNorm_sum_le α η M F φ)
    _ = _ := hsum.liminf_eq

/-- Internal (L8254–8259, ruling 4): countable subadditivity of the sequence norm `S^{α,η}`,
blockwise (`solNorm_le_iff`; the scales `2^j` are positive, `pow_pos`), by
`solBlockNorm_tsum_le` and `ENNReal.tsum_le_tsum` with `le_iSup₂`. -/
theorem solNorm_tsum_le {ι : Type*} (α η : ℝ)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (φ : ι → ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (fun j s y => ∑' i, φ i j s y) ≤ ∑' i, solNorm act B T α η (φ i) := by
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  refine (solBlockNorm_tsum_le α η (pow_pos (by norm_num) j) hB (fun i => φ i j)).trans ?_
  exact tsum_le_tsum fun i => (solNorm_le_iff α η (φ i)).1 le_rfl j hj

/-- Internal (L8247–8253; completeness of the solution spaces for the contraction on
`local:eq-ball`, L10575–10610): a Cauchy sequence for `S_M^{α,η}` (`M > 0`) of fields in the
class has a limit `ψ` in the class, pointwise on `(0, T]` and in `S_M^{α,η}`.
- `uniformCauchySeqOn_spaceTimeDerivativeWord_of_solBlockNorm` gives the uniform Cauchy property
  of every word.
- With `w = []` and `a = t` the values `φ n t x` are Cauchy (`UniformCauchySeqOn.cauchySeq`), so
  `ψ t x := limUnder atTop (φ · t x)` (`cauchySeq_tendsto_of_complete`, `tendsto_nhds_limUnder`).
- `isParabolicC10On_of_uniformCauchySeqOn` puts `ψ` in the class.
- For the norm, fix `ε` and `N` with `solBlockNorm (φ n − φ m) ≤ ε` for `n, m ≥ N`. For `n ≥ N`,
  apply `solBlockNorm_le_liminf` to `m ↦ φ n − φ m`: its limit is `φ n − ψ`, it is in the class
  (`IsParabolicC10On.sub`), and its words are uniformly Cauchy (`spaceTimeDerivativeWord_sub`).
  Hence `solBlockNorm (φ n − ψ) ≤ ε` (`ENNReal.tendsto_nhds_zero`). -/
theorem exists_tendsto_solBlockNorm_sub {α η M : ℝ} (hM : 0 < M)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    {φ : ℕ → ℝ → Torus2 → E} (hφ : ∀ n, IsParabolicC10On act B T (φ n))
    (hcau : Tendsto (fun p : ℕ × ℕ => solBlockNorm act B T α η M (φ p.1 - φ p.2))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ ψ : ℝ → Torus2 → E, IsParabolicC10On act B T ψ ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, Tendsto (fun n => φ n t x) atTop (𝓝 (ψ t x))) ∧
      Tendsto (fun n => solBlockNorm act B T α η M (φ n - ψ)) atTop (𝓝 0) := by
  have hc (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (a : ℝ) (ha : 0 < a) :=
    uniformCauchySeqOn_spaceTimeDerivativeWord_of_solBlockNorm hM hφ hcau hw ha
  let ψ := fun t x => limUnder atTop (fun n => φ n t x)
  have hlim (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      Tendsto (fun n => φ n t x) atTop (𝓝 (ψ t x)) := by
    have hw : parabolicOrder ([] : List (Option (Fin 2))) ≤ 10 := by decide
    have htx : (t, x) ∈ Icc t T ×ˢ (univ : Set Torus2) := ⟨⟨le_rfl, ht.2⟩, mem_univ _⟩
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hc [] hw t ht.1).cauchySeq htx))
  refine ⟨ψ, isParabolicC10On_of_uniformCauchySeqOn hB hφ hlim hc, hlim, ?_⟩
  have hdiff (n : ℕ) (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (a : ℝ) (ha : 0 < a) :
      UniformCauchySeqOn (fun m => Function.uncurry (spaceTimeDerivativeWord act B T (φ n - φ m) w))
        atTop (Icc a T ×ˢ univ) := by
    intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.mp hU
    have he : {p : E × E | dist p.1 p.2 < ε} ∈ uniformity E :=
      Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun _ _ hd => hd⟩
    filter_upwards [hc w hw a ha _ he] with p hp z hz
    have ht : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hz.1.1, hz.1.2⟩
    apply hUε
    change dist (spaceTimeDerivativeWord act B T (φ n - φ p.1) w z.1 z.2)
      (spaceTimeDerivativeWord act B T (φ n - φ p.2) w z.1 z.2) < ε
    rw [spaceTimeDerivativeWord_sub (hφ n) (hφ p.1) hw z.1 ht,
      spaceTimeDerivativeWord_sub (hφ n) (hφ p.2) hw z.1 ht, Pi.sub_apply, Pi.sub_apply,
      dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
    exact hp z hz
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' := ENNReal.tendsto_nhds_zero.1 hcau ε hε
  rw [prod_atTop_atTop_eq, eventually_atTop] at hε'
  obtain ⟨⟨j, k⟩, hjk⟩ := hε'
  refine (eventually_ge_atTop j).mono fun n hn => ?_
  refine (solBlockNorm_le_liminf α η M hB (fun m => (hφ n).sub (hφ m))
    (fun t ht x => tendsto_const_nhds.sub (hlim t ht x)) (hdiff n)).trans ?_
  exact liminf_le_of_frequently_le' ((eventually_ge_atTop k).mono fun m hm =>
    hjk (n, m) ⟨hn, hm⟩).frequently

end WordLimits

/-! ## The dyadic Duhamel block and series of integrands -/

section DuhamelSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Internal (L7879–7892, L8235–8241; ruling 6): the Duhamel block at `(t, x)` commutes with a
pointwise `tsum` of integrands. Hypotheses:
- `hsum`: the integrands are summable at every `(s, y) ∈ (0, t) × 𝕋²`;
- `hint`: each kernel integrand is integrable (the guard of `nlBlockNorm`);
- `hdom`: the `tsum` of the `L¹` norms of the kernel integrands is finite.
Conclusion: the summed kernel integrand is integrable and the blocks sum to the block of the sum.
On the set, `dyadicKernel … (∑' i, ψ i s y) = ∑' i, dyadicKernel … (ψ i s y)`
(`ContinuousLinearMap.map_tsum`, `hsum`), so `setIntegral_congr_fun` and `integral_tsum`
(`Integrable.aestronglyMeasurable` from `hint`, `hdom`). Summability of the blocks from
`‖∫ fᵢ‖ₑ ≤ ∫⁻ ‖fᵢ‖ₑ` (`enorm_integral_le_lintegral_enorm`) and `hdom`
(`ENNReal.tsum_coe_ne_top_iff_summable`, `Summable.of_norm_bounded`). Integrability of the sum
from `‖∑' fᵢ‖ₑ ≤ ∑' ‖fᵢ‖ₑ`, `lintegral_tsum` and `hdom`, with `AEStronglyMeasurable` as an a.e.
limit of the finite partial sums (`aestronglyMeasurable_of_tendsto_ae`). The guards are needed:
the Bochner integral is the junk `0` off integrability, and a non-summable point of the
integrand is the `tsum` junk `0`. -/
theorem hasSum_dyadicDuhamel_tsum {ι : Type*} [Countable ι]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (N : ℝ)
    {ψ : ι → ℝ → Torus2 → E} {t : ℝ} {x : Torus2}
    (hsum : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y : Torus2, Summable fun i => ψ i s y)
    (hint : ∀ i, IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (ψ i z.1 z.2)) (Ioo 0 t ×ˢ univ))
    (hdom : ∑' i, ∫⁻ z in Ioo 0 t ×ˢ univ,
      ‖dyadicKernel K χ N t x z.1 z.2 (ψ i z.1 z.2)‖ₑ ≠ ⊤) :
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (∑' i, ψ i z.1 z.2))
        (Ioo 0 t ×ˢ univ) ∧
      HasSum (fun i => dyadicDuhamel K χ N (ψ i) t x)
        (dyadicDuhamel K χ N (fun s y => ∑' i, ψ i s y) t x) := by
  let μ := volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))
  let f (i : ι) (z : ℝ × Torus2) :=
    dyadicKernel K χ N t x z.1 z.2 (ψ i z.1 z.2)
  have hμ : ∀ᵐ z ∂μ, z ∈ Ioo 0 t ×ˢ (univ : Set Torus2) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hs : ∀ᵐ z ∂μ, Summable (fun i => f i z) := by
    filter_upwards [hμ] with z hz
    exact (hsum z.1 hz.1 z.2).mapL (dyadicKernel K χ N t x z.1 z.2)
  have heq : (fun z : ℝ × Torus2 =>
      dyadicKernel K χ N t x z.1 z.2 (∑' i, ψ i z.1 z.2)) =ᵐ[μ] (fun z => ∑' i, f i z) := by
    filter_upwards [hμ] with z hz
    exact (dyadicKernel K χ N t x z.1 z.2).map_tsum (hsum z.1 hz.1 z.2)
  have hmeas : ∀ i, AEStronglyMeasurable (f i) μ := fun i => (hint i).aestronglyMeasurable
  have hmeasSum : AEStronglyMeasurable (fun z => ∑' i, f i z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun F z => ∑ i ∈ F, f i z) (fun F => F.aestronglyMeasurable_fun_sum fun i _ => hmeas i)
    exact hs.mono fun _ hz => hz.hasSum
  refine ⟨(integrable_congr heq).2 ⟨hmeasSum, hasFiniteIntegral_iff_enorm.2 ?_⟩, ?_⟩
  · calc
      ∫⁻ z, ‖∑' i, f i z‖ₑ ∂μ ≤ ∫⁻ z, ∑' i, ‖f i z‖ₑ ∂μ :=
        lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∑' i, ∫⁻ z, ‖f i z‖ₑ ∂μ := lintegral_tsum fun i => (hmeas i).enorm
      _ < ⊤ := hdom.lt_top
  · have hnorm : Summable (fun i => ∫ z, ‖f i z‖ ∂μ) := by
      have heqNorm (i : ι) : (∫ z, ‖f i z‖ ∂μ) = (∫⁻ z, ‖f i z‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_enorm (hmeas i)
      simpa only [heqNorm] using ENNReal.summable_toReal hdom
    change HasSum (fun i => ∫ z, f i z ∂μ)
      (∫ z : ℝ × Torus2, dyadicKernel K χ N t x z.1 z.2 (∑' i, ψ i z.1 z.2) ∂μ)
    rw [integral_congr_ae heq, integral_tsum hmeas hdom]
    exact (hnorm.of_norm_bounded fun i => norm_integral_le_integral_norm _).hasSum

omit [CompleteSpace E] in
private theorem integrable_smul_hasSum_integral_of_partition [CompleteSpace E]
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → E} {w : ℕ → X → ℝ}
    (hm : ∀ j, Measurable (w j)) (hb : ∀ᵐ z ∂μ, ∀ j, w j z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ᵐ z ∂μ, HasSum (fun j => w j z) 1) (hf : Integrable f μ) :
    (∀ j, Integrable (fun z => w j z • f z) μ) ∧
      HasSum (fun j => ∫ z, w j z • f z ∂μ) (∫ z, f z ∂μ) := by
  have hi (j : ℕ) : Integrable (fun z => w j z • f z) μ := by
    apply hf.bdd_smul 1 (hm j).aestronglyMeasurable
    filter_upwards [hb] with z hz
    simpa [Real.norm_of_nonneg (hz j).1] using (hz j).2
  have hdom : ∑' j, ∫⁻ z, ‖w j z • f z‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum (fun j => (hi j).aestronglyMeasurable.enorm)]
    have hweights : (fun z => ∑' j, ‖w j z • f z‖ₑ) =ᵐ[μ] (fun z => ‖f z‖ₑ) := by
      filter_upwards [hb, hp] with z hz hs
      have hw (j : ℕ) : ‖w j z • f z‖ₑ = ENNReal.ofReal (w j z) * ‖f z‖ₑ := by
        rw [enorm_smul, Real.enorm_of_nonneg (hz j).1]
      simp only [hw]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (hz j).1) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one, one_mul]
    rw [lintegral_congr_ae hweights]
    exact (hasFiniteIntegral_iff_enorm.1 hf.hasFiniteIntegral).ne
  refine ⟨hi, ?_⟩
  have hnorm : Summable (fun j => ∫ z, ‖w j z • f z‖ ∂μ) := by
    have hnorm_eq (j : ℕ) : (∫ z, ‖w j z • f z‖ ∂μ) = (∫⁻ z, ‖w j z • f z‖ₑ ∂μ).toReal :=
      integral_norm_eq_lintegral_enorm (hi j).aestronglyMeasurable
    simpa only [hnorm_eq] using ENNReal.summable_toReal hdom
  have heq : (fun z => ∑' j, w j z • f z) =ᵐ[μ] f := by
    filter_upwards [hp] with z hz using ((hz.smul_const (f z)).tsum_eq).trans (one_smul ℝ (f z))
  rw [← integral_congr_ae heq, integral_tsum (fun j => (hi j).aestronglyMeasurable) hdom]
  exact (hnorm.of_norm_bounded fun j => norm_integral_le_integral_norm _).hasSum

private theorem hasSum_dyadicCutoffN_one {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => dyadicCutoffN χ ((2 : ℝ) ^ j) u) 1 := by
  have h : (∑' j : ℕ, dyadicCutoffN χ ((2 : ℝ) ^ j) u) = 1 := hχ.2.2.2 u hu
  have hs : Summable fun j : ℕ => dyadicCutoffN χ ((2 : ℝ) ^ j) u := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at h
    exact zero_ne_one h
  rw [← h]
  exact hs.hasSum

/-- Internal (L8653–8657, `local:eq-weighted-Schauder-p1`; L2485–2489): for `χ'` in the cutoff
class and `t ≤ 1`, the Duhamel block of `ψ` is the sum over `j` of the blocks of
`χ'_{2^j}(s) ψ(s, y)`, each with an integrable kernel integrand. The weights are measurable
(`ContDiff.continuous`) and lie in `[0, 1]` at `s > 0` (`(2^j)^2 s ≥ 0`). For fixed `s` only
finitely many are nonzero (support in `[1/16, 16]`), so `hsum` holds (`summable_of_finite_support`)
with sum `ψ s y` (`tsum_smul_const`, partition of unity on `(0, 1]`). `hdom` holds by
`lintegral_tsum` and `ENNReal.tsum_mul_right`: `∑' j ∫⁻ χ'_j ‖f‖ₑ = ∫⁻ ‖f‖ₑ < ⊤` (`hint`). Then
`hasSum_dyadicDuhamel_tsum` and `setIntegral_congr_fun` on `Ioo 0 t ×ˢ univ`. The cutoff is a
function of the integration time `s` only. -/
theorem hasSum_dyadicDuhamel_cutoff_smul (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    (N : ℝ) {χ' : ℝ → ℝ} (hχ' : χ' ∈ dyadicCutoffClass) {ψ : ℝ → Torus2 → E} {t : ℝ}
    (ht : t ≤ 1) {x : Torus2}
    (hint : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (ψ z.1 z.2))
      (Ioo 0 t ×ˢ univ)) :
    (∀ j : ℕ, IntegrableOn (fun z : ℝ × Torus2 =>
        dyadicKernel K χ N t x z.1 z.2 (dyadicCutoffN χ' ((2 : ℝ) ^ j) z.1 • ψ z.1 z.2))
        (Ioo 0 t ×ˢ univ)) ∧
      HasSum (fun j : ℕ =>
          dyadicDuhamel K χ N (fun s y => dyadicCutoffN χ' ((2 : ℝ) ^ j) s • ψ s y) t x)
        (dyadicDuhamel K χ N ψ t x) := by
  let μ := volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))
  let w (j : ℕ) (z : ℝ × Torus2) := dyadicCutoffN χ' ((2 : ℝ) ^ j) z.1
  have hμ : ∀ᵐ z ∂μ, z ∈ Ioo 0 t ×ˢ (univ : Set Torus2) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hm (j : ℕ) : Measurable (w j) :=
    hχ'.1.continuous.measurable.comp (measurable_const.mul measurable_fst)
  have hb : ∀ᵐ z ∂μ, ∀ j, w j z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hμ] with z hz j
    exact hχ'.2.1 _ (mul_nonneg (sq_nonneg _) hz.1.1.le)
  have hp : ∀ᵐ z ∂μ, HasSum (fun j => w j z) 1 := by
    filter_upwards [hμ] with z hz
    exact hasSum_dyadicCutoffN_one hχ' ⟨hz.1.1, hz.1.2.le.trans ht⟩
  simpa only [IntegrableOn, dyadicDuhamel, μ, w, map_smul] using
    integrable_smul_hasSum_integral_of_partition (μ := μ) hm hb hp hint

/-- Internal (L7896–7898, `local:eq-Duhamel-N`; L7858–7877): for `χ` in the cutoff class and
`t ≤ 1`, the full Duhamel integral `∬_{0<s<t} K(s, y; t, x) Ψ(s, y)` is the sum over `j` of the
dyadic blocks `dyadicDuhamel K χ (2^j) Ψ t x`, each with an integrable kernel integrand. The
lag `t − s` lies in `(0, 1)` for `s ∈ (0, t)`. The same route as
`hasSum_dyadicDuhamel_cutoff_smul`, with the weight `χ((2^j)^2 (t − s))` (`dyadicKernel`,
`ContinuousLinearMap.smul_apply`) and the partition of unity at `t − s`. -/
theorem hasSum_dyadicDuhamel_lag (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {Ψ : ℝ → Torus2 → E} {t : ℝ} (ht : t ≤ 1) {x : Torus2}
    (hint : IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (Ψ z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    (∀ j : ℕ, IntegrableOn
        (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (Ψ z.1 z.2))
        (Ioo 0 t ×ˢ univ)) ∧
      HasSum (fun j : ℕ => dyadicDuhamel K χ ((2 : ℝ) ^ j) Ψ t x)
        (∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), K z.1 z.2 t x (Ψ z.1 z.2)) := by
  let μ := volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))
  let w (j : ℕ) (z : ℝ × Torus2) := dyadicCutoffN χ ((2 : ℝ) ^ j) (t - z.1)
  have hμ : ∀ᵐ z ∂μ, z ∈ Ioo 0 t ×ˢ (univ : Set Torus2) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hm (j : ℕ) : Measurable (w j) :=
    hχ.1.continuous.measurable.comp (measurable_const.mul (measurable_const.sub measurable_fst))
  have hb : ∀ᵐ z ∂μ, ∀ j, w j z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hμ] with z hz j
    exact hχ.2.1 _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1.2.le))
  have hp : ∀ᵐ z ∂μ, HasSum (fun j => w j z) 1 := by
    filter_upwards [hμ] with z hz
    exact hasSum_dyadicCutoffN_one hχ
      ⟨sub_pos.mpr hz.1.2, (sub_le_self _ hz.1.1.le).trans ht⟩
  simpa only [IntegrableOn, dyadicDuhamel, dyadicKernel, smul_apply, μ, w] using
    integrable_smul_hasSum_integral_of_partition (μ := μ) hm hb hp hint

end DuhamelSeries

/-- Internal (L7896–7902, L8653: the sums over `N ≥ N_lo`): for `0 < T ≤ 1/128` and `u ≤ T`,
the cutoff `χ_{2^j}(u)` vanishes at every scale `2^j < N_lo`. This removes the scales below
`N_lo` from `hasSum_dyadicDuhamel_cutoff_smul` and `hasSum_dyadicDuhamel_lag`
(`hasSum_subtype_iff_of_support_subset`). By `isGreatest_lowDyadicScale` (block A),
`N_lo ≤ (32T)^{−1/2}` is a power of two, so `2^j < N_lo` gives `2^j ≤ N_lo / 2`
(`pow_lt_pow_iff_right₀`, `pow_succ`) and `(2^j)^2 u ≤ (32T)^{−1} T / 4 = 1/128 < 1/16` for
`u ≥ 0` (`Real.rpow_natCast`, `Real.rpow_neg`, `Real.sq_sqrt`); for `u < 0` the argument is
negative. In both cases the argument is outside `[1/16, 16] ⊇ support χ`
(`Function.notMem_support`). -/
theorem dyadicCutoffN_eq_zero_of_lt_lowDyadicScale {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {T u : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (hu : u ≤ T) {j : ℕ}
    (hj : (2 : ℝ) ^ j < lowDyadicScale T) : dyadicCutoffN χ ((2 : ℝ) ^ j) u = 0 := by
  apply Function.notMem_support.mp
  intro hmem
  have harg := (hχ.2.2.1 hmem).1
  have hMT := hj.le.trans (isGreatest_lowDyadicScale hT hT').1.2
  have hT₃₂ : 0 < 32 * T := by positivity
  have hsq : ((32 * T) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (32 * T)⁻¹ := by
    rw [← Real.rpow_mul_natCast hT₃₂.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hle : (((2 : ℝ) ^ j) ^ 2) * u ≤ 1 / 32 := calc
    _ ≤ (((2 : ℝ) ^ j) ^ 2) * T := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ ≤ ((32 * T) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMT 2) hT.le
    _ = 1 / 32 := by rw [hsq]; field_simp
  exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 1 / 32) (harg.trans hle)

/-! ## Countable subadditivity of `𝒩_M^{α,ν}` -/

section NlSeries

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

/-- Internal (L8344–8351, ruling 6, ruling 7; the double sums of §7.3, e.g. L8858–8920):
countable subadditivity of `𝒩_M^{α,ν}` for a pointwise `tsum` of inputs, for `M > 0`, under the
hypotheses of `hasSum_dyadicDuhamel_tsum` at every `(t, x) ∈ (0, T] × 𝕋²` (`hsum` on `(0, T)`
covers every `(0, t)`).
- If the right side is `⊤`, `le_top`.
- Otherwise every guard holds (`ne_top_of_tsum_ne_top`,
  `integrableOn_of_nlBlockNorm_ne_top`). `hasSum_dyadicDuhamel_tsum` gives the guard of the sum
  and `dyadicDuhamel … (∑' ψ) t x = ∑' i, dyadicDuhamel … (ψ i) t x` on `(0, T] × 𝕋²`
  (`HasSum.tsum_eq`). So `nlBlockNorm_eq_of_integrableOn` (for the sum and for each `ψ i`),
  `solBlockNorm_congr_Ioc` and `solBlockNorm_tsum_le` with `φ i = dyadicDuhamel K χ M (ψ i)`.
`hsum` and `hdom` are needed: without them the integrand of the sum is a `tsum` junk value, or
the integral of the sum differs from the sum of the integrals. -/
theorem nlBlockNorm_tsum_le {ι : Type*} [Countable ι] (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (χ : ℝ → ℝ) (α ν : ℝ) {M : ℝ} (hM : 0 < M)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    {ψ : ι → ℝ → Torus2 → E}
    (hsum : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y : Torus2, Summable fun i => ψ i s y)
    (hdom : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, ∑' i, ∫⁻ z in Ioo 0 t ×ˢ univ,
      ‖dyadicKernel K χ M t x z.1 z.2 (ψ i z.1 z.2)‖ₑ ≠ ⊤) :
    nlBlockNorm act B K χ T α ν M (fun s y => ∑' i, ψ i s y) ≤
      ∑' i, nlBlockNorm act B K χ T α ν M (ψ i) := by
  by_cases h : ∑' i, nlBlockNorm act B K χ T α ν M (ψ i) = ⊤
  · rw [h]
    exact le_top
  have hi (i : ι) := integrableOn_of_nlBlockNorm_ne_top (ne_top_of_tsum_ne_top h i)
  have hblocks (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :=
    hasSum_dyadicDuhamel_tsum K χ M (ψ := ψ)
      (fun s hs => hsum s ⟨hs.1, hs.2.trans_le ht.2⟩) (fun i => hi i t ht x) (hdom t ht x)
  rw [nlBlockNorm_eq_of_integrableOn K χ α ν M (fun t ht x => (hblocks t ht x).1),
    solBlockNorm_congr_Ioc (act := act) (B := B) (α + 2) ν M
      (fun t ht => funext fun x => (hblocks t ht x).2.tsum_eq.symm)]
  refine (solBlockNorm_tsum_le (α + 2) ν hM hB (fun i => dyadicDuhamel K χ M (ψ i))).trans ?_
  exact tsum_le_tsum fun i => (nlBlockNorm_eq_of_integrableOn K χ α ν M (hi i)).ge

/-- Internal (L8344–8351, ruling 6, ruling 7; the double sums of §7.3, e.g. L8858–8920): the
`S_M^{α+2,ν}` norm of the pointwise `tsum` of the Duhamel blocks of a family is at most the
`tsum` of the `𝒩_M^{α,ν}` norms, for `M > 0` and every family; no summability of the
integrands. If the right side is finite, every guard holds (`ne_top_of_tsum_ne_top`,
`integrableOn_of_nlBlockNorm_ne_top`), so each term is the `S_M^{α+2,ν}` norm of its block
(`nlBlockNorm_eq_of_integrableOn`); then `solBlockNorm_tsum_le`. -/
theorem solBlockNorm_tsum_dyadicDuhamel_le {ι : Type*}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν : ℝ) {M : ℝ} (hM : 0 < M)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (ψ : ι → ℝ → Torus2 → E) :
    solBlockNorm act B T (α + 2) ν M (fun t x => ∑' i, dyadicDuhamel K χ M (ψ i) t x) ≤
      ∑' i, nlBlockNorm act B K χ T α ν M (ψ i) := by
  by_cases h : ∑' i, nlBlockNorm act B K χ T α ν M (ψ i) = ⊤
  · rw [h]
    exact le_top
  have hi (i : ι) : nlBlockNorm act B K χ T α ν M (ψ i) ≠ ⊤ := ne_top_of_tsum_ne_top h i
  calc
    _ ≤ ∑' i, solBlockNorm act B T (α + 2) ν M (dyadicDuhamel K χ M (ψ i)) :=
      solBlockNorm_tsum_le (α + 2) ν hM hB (fun i => dyadicDuhamel K χ M (ψ i))
    _ = ∑' i, nlBlockNorm act B K χ T α ν M (ψ i) := by
      congr 1
      funext i
      exact (nlBlockNorm_eq_of_integrableOn K χ α ν M
        (integrableOn_of_nlBlockNorm_ne_top (hi i))).symm

end NlSeries

namespace Proofs

/-- Internal (L7944–7955, L8344–8355, L8874–8918). Sum the Duhamel outputs using
`solBlockNorm_tsum_dyadicDuhamel_le`, extract the integrability guard and sum every
word using `tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top`,
`isParabolicC10On_tsum`, and `hasSum_spaceTimeDerivativeWord_tsum`.
For Duhamel of the sum of the forcings, see `nlBlockNorm_tsum_le`. -/
theorem hasSum_tsum_dyadicDuhamel_and_solBlockNorm_le {ι 𝔤 E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : OperatorKernel E) (χ : ℝ → ℝ) {T γ ν L : ℝ} (hL : 0 < L)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ R : ℝ, ∀ x : Torus2, ‖B t x‖ ≤ R)
    (ψ : ι → SchauderCylinderField E) (majorant : ι → ℝ≥0∞)
    (hψ : ∀ i, nlBlockNorm act B K χ T γ ν L (ψ i) ≤ majorant i)
    (hfin : (∑' i, majorant i) ≠ ⊤) :
    let F := fun i => dyadicDuhamel K χ L (ψ i)
    let H := fun t x => ∑' i, F i t x
    (∀ i, nlBlockNorm act B K χ T γ ν L (ψ i) ≠ ⊤) ∧
    solBlockNorm act B T (γ + 2) ν L H ≤ ∑' i, majorant i ∧
    IsParabolicC10On act B T H ∧
    ∀ (w : List (Option (Fin 2))), parabolicOrder w ≤ 10 →
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        (Summable fun i => ‖spaceTimeDerivativeWord act B T (F i) w t x‖) ∧
        HasSum (fun i => spaceTimeDerivativeWord act B T (F i) w t x)
          (spaceTimeDerivativeWord act B T H w t x) := by
  intro F H
  have hnl_le := tsum_le_tsum hψ
  have hnl := ne_top_of_le_ne_top hfin hnl_le
  have hguard (i : ι) := ne_top_of_tsum_ne_top hnl i
  have hnorm (i : ι) : solBlockNorm act B T (γ + 2) ν L (F i) =
      nlBlockNorm act B K χ T γ ν L (ψ i) :=
    (nlBlockNorm_eq_of_integrableOn K χ γ ν L (integrableOn_of_nlBlockNorm_ne_top (hguard i))).symm
  have hsol : (∑' i, solBlockNorm act B T (γ + 2) ν L (F i)) ≠ ⊤ := by
    simpa only [hnorm] using hnl
  have hF (i : ι) : IsParabolicC10On act B T (F i) :=
    isParabolicC10On_of_solBlockNorm_ne_top (ne_top_of_tsum_ne_top hsol i)
  have hwords := tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top hL hsol
  refine ⟨hguard, (solBlockNorm_tsum_dyadicDuhamel_le K χ γ ν hL hB ψ).trans hnl_le,
    isParabolicC10On_tsum ν hB hF hwords, ?_⟩
  intro w hw t ht x
  refine ⟨?_, hasSum_spaceTimeDerivativeWord_tsum ν hB hF hwords hw t ht x⟩
  have habs : (∑' i, ‖spaceTimeDerivativeWord act B T (F i) w t x‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (a := ENNReal.ofReal (t ^ (ν / 2))) ENNReal.ofReal_ne_top
        (hwords w hw)) ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i =>
      enorm_spaceTimeDerivativeWord_le_weightedWordSup ν (F i) w ht x
  simpa only [toReal_enorm] using ENNReal.summable_toReal habs

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- TeX L8649–8650 and L8653–8657. Restrict the a.e. equality to each row's slab.
The row integrability guards agree, and the Bochner integrals agree at every output point. -/
theorem nlBlockNorm_congr_ae_cylinder
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) (χ : ℝ → ℝ) {T : ℝ} (α ν N : ℝ)
    {f g : SchauderCylinderField E}
    (hfg : Function.uncurry f =ᵐ[schauderCylinder T] Function.uncurry g) :
    nlBlockNorm act B K χ T α ν N f = nlBlockNorm act B K χ T α ν N g := by
  let row (u : SchauderCylinderField E) (t : ℝ) (x : Torus2) (z : ℝ × Torus2) :=
    dyadicKernel K χ N t x z.1 z.2 (u z.1 z.2)
  have hrow (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      row f t x =ᵐ[volume.restrict (Ioo 0 t ×ˢ univ)] row g t x := by
    have hμ : (volume : Measure (ℝ × Torus2)).restrict (Ioo 0 t ×ˢ univ) ≤
        schauderCylinder T := by
      rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono_set _
        (prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) Subset.rfl)
    filter_upwards [hfg.filter_mono (ae_mono hμ)] with z hz
    exact congrArg (dyadicKernel K χ N t x z.1 z.2) hz
  let guard (u : SchauderCylinderField E) : Prop :=
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, IntegrableOn (row u t x) (Ioo 0 t ×ˢ univ)
  have hguard : guard f ↔ guard g :=
    forall_congr' fun t => forall_congr' fun ht => forall_congr' fun x =>
      integrable_congr (hrow t ht x)
  unfold nlBlockNorm
  by_cases hf : guard f
  · rw [ite_eq_left hf, ite_eq_left (hguard.mp hf)]
    apply solBlockNorm_congr_Ioc
    intro t ht
    funext x
    exact integral_congr_ae (hrow t ht x)
  · rw [ite_eq_right hf, ite_eq_right (mt hguard.mpr hf)]

variable [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E]

/-- TeX L8653–8666. Split the integrable row with the time partition, discard scales
below the floor, and pass the summable unweighted block norms through the word series. -/
theorem hasSum_spaceTimeDerivativeWord_dyadicDuhamel_input_partition
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {T N : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (hN : 0 < N)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (hrows : DyadicRowsPreserveL1 K χ T N)
    (f : SchauderCylinderField E) (hf : Integrable (Function.uncurry f) (schauderCylinder T))
    (hsum : (∑' j : ℕ, nlBlockNorm act B K χ T 0 0 N
      (fun s y => dyadicCutoffN χ ((2 : ℝ) ^ j) s • f s y)) < ⊤) :
    IsParabolicC10On act B T (dyadicDuhamel K χ N f) ∧
      ∀ (w : List (Option (Fin 2))), parabolicOrder w ≤ 10 →
        ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          HasSum (fun j : ℕ => spaceTimeDerivativeWord act B T
              (dyadicDuhamel K χ N (fun s y => dyadicCutoffN χ ((2 : ℝ) ^ j) s • f s y))
              w t x)
            (spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N f) w t x) := by
  let input (j : ℕ) : SchauderCylinderField E :=
    fun s y => dyadicCutoffN χ ((2 : ℝ) ^ j) s • f s y
  let φ (j : ℕ) := dyadicDuhamel K χ N (input j)
  let J : Set ℕ := {j | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  have hzero {j : ℕ} (hj : j ∉ J) : ∀ t ∈ Ioc (0 : ℝ) T,
      φ j t = (0 : SchauderCylinderField E) t := by
    have hj' : (2 : ℝ) ^ j < lowDyadicScale T := lt_of_not_ge hj
    intro t ht
    funext x
    change dyadicDuhamel K χ N (input j) t x = 0
    unfold dyadicDuhamel
    calc
      _ = ∫ _ in Ioo 0 t ×ˢ (univ : Set Torus2), (0 : E) := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
        have hs : z.1 ≤ T := hz.1.2.le.trans ht.2
        simp only [input, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT' hs hj',
          zero_smul, map_zero]
      _ = 0 := integral_zero _ _
  have hEq : ∀ t ∈ Ioc (0 : ℝ) T,
      (fun x => ∑' j : J, φ j t x) = dyadicDuhamel K χ N f t := by
    intro t ht
    funext x
    have hrow := (hasSum_dyadicDuhamel_cutoff_smul K χ N hχ
      (ht.2.trans (hT'.trans (by norm_num))) (hrows f hf t ht x)).2
    have hsupport : Function.support (fun j => φ j t x) ⊆ J := by
      intro j hj
      by_contra hnot
      exact (Function.mem_support.mp hj) (congrFun (hzero hnot t ht) x)
    exact ((hasSum_subtype_iff_of_support_subset hsupport).2 hrow).tsum_eq
  let blockNorm (j : ℕ) := nlBlockNorm act B K χ T 0 0 N (input j)
  have hNorm (j : ℕ) : blockNorm j = solBlockNorm act B T (0 + 2) 0 N (φ j) :=
    nlBlockNorm_eq_of_integrableOn K χ 0 0 N
      (integrableOn_of_nlBlockNorm_ne_top (ne_top_of_tsum_ne_top hsum.ne j))
  have hSol : (∑' j : J, solBlockNorm act B T (0 + 2) 0 N (φ j)) < ⊤ := by
    calc
      _ = ∑' j : J, blockNorm j := tsum_congr fun j => (hNorm j).symm
      _ ≤ ∑' j : ℕ, blockNorm j :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective blockNorm
      _ < ⊤ := hsum
  have hφ (j : J) : IsParabolicC10On act B T (φ j) :=
    isParabolicC10On_of_solBlockNorm_ne_top (ne_top_of_tsum_ne_top hSol.ne j)
  have hwords := tsum_weightedWordSup_ne_top_of_tsum_solBlockNorm_ne_top hN hSol.ne
  refine ⟨(isParabolicC10On_congr_Ioc hEq).mp (isParabolicC10On_tsum 0 hB hφ hwords), ?_⟩
  intro w hw t ht x
  have hsupport : Function.support (fun j => spaceTimeDerivativeWord act B T (φ j) w t x) ⊆
      J := by
    intro j hj
    by_contra hnot
    apply Function.mem_support.mp hj
    rw [spaceTimeDerivativeWord_congr_Ioc (hzero hnot) w t ht, spaceTimeDerivativeWord_zero]
    rfl
  have hword := hasSum_spaceTimeDerivativeWord_tsum 0 hB hφ hwords hw t ht x
  rw [spaceTimeDerivativeWord_congr_Ioc hEq w t ht] at hword
  exact (hasSum_subtype_iff_of_support_subset hsupport).mp hword

end Proofs

end YangMillsGlobal
