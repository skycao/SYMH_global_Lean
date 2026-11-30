/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.NlBlockNorm
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.TimeHolderLrENorm
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Local.WeightedWordSup
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.TemporalProduct
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Prelim.AnalyticEstimates

/-! # Shorter horizons and Duhamel support

Internal helpers for issue #105, from `Yang-Mills_Global.tex` rev `54eeb35`,
L7887–7902, L8247–8355, L9150–9156, L10202–10214, and L10254–10261.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-! ## J8-R: restriction in `T`, weight shift, slabs, Duhamel support -/

section Restriction

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}

/-- Internal (L8247–8253 on `[0, T′] ⊆ [0, T]`; used at L10203–10214 and wherever a bound on
`[0, T]` is applied on a shorter horizon): on the class at horizon `T`, every word of parabolic
order `≤ 10` computed at horizon `T′ ≤ T` agrees with the word at horizon `T` at the times
`t ∈ (0, T′]`. Induction on the word. A spatial letter is `covD` at the fixed time `t` of equal
functions (induction hypothesis). The time letter `∂_t` of a word `w` (order `≤ 8`): congruence of
`derivWithin` on `Ioc 0 T′` (`derivWithin_congr`, induction hypothesis on `Ioc 0 T′` and at `t`),
then the class at `T` gives `HasDerivWithinAt` on `Ioc 0 T`, restricted to `Ioc 0 T′`
(`HasDerivWithinAt.mono`), and uniqueness of the one-sided derivative on `Ioc 0 T′`
(`uniqueDiffOn_Ioc`/`UniqueDiffWithinAt`, `t ∈ Ioc 0 T′` forces `0 < T′`). Without the class the
statement fails at `t = T′` (the junk `derivWithin` value at `T` differs). -/
theorem spaceTimeDerivativeWord_restrict {T T' : ℝ} (hT : T' ≤ T) {φ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    ∀ t ∈ Ioc (0 : ℝ) T',
      spaceTimeDerivativeWord act B T' φ w t = spaceTimeDerivativeWord act B T φ w t := by
  have hsub : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT
  induction w with
  | nil => exact fun _ _ => rfl
  | cons a w ih =>
      intro t ht
      cases a with
      | none =>
          have h8 : parabolicOrder w ≤ 8 := by
            simp only [parabolicOrder, List.map_cons, Option.elim, List.sum_cons] at hw ⊢
            omega
          have hw' : parabolicOrder w ≤ 10 := h8.trans (by decide)
          funext x
          simp only [spaceTimeDerivativeWord]
          rw [derivWithin_congr (fun s hs => congrFun (ih hw' s hs) x)
            (congrFun (ih hw' t ht) x)]
          have hd := (hφ w hw').2.1 h8 t (hsub ht) x
          exact (hd.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Ioc _ _ t ht)
      | some i =>
          have hw' : parabolicOrder w ≤ 10 := by
            simp only [parabolicOrder, List.map_cons, Option.elim, List.sum_cons] at hw ⊢
            omega
          simp only [spaceTimeDerivativeWord, ih hw' t ht]

/-- Internal (L8247–8253): the parabolic `C¹⁰` class is inherited by every shorter horizon.
Continuity: `ContinuousOn.mono` and `ContinuousOn.congr` with `spaceTimeDerivativeWord_restrict`;
time differentiability: `DifferentiableWithinAt.mono` then `congr` on `Ioc 0 T′`; spatial
differentiability at fixed `t`: congruence of the functions. -/
theorem IsParabolicC10On.restrict {T T' : ℝ} (hT : T' ≤ T) {φ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) : IsParabolicC10On act B T' φ := by
  have hsub : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT
  intro w hw
  have hWord := spaceTimeDerivativeWord_restrict hT hφ hw
  obtain ⟨hc, hd, hx⟩ := hφ w hw
  have hprod : Ioc (0 : ℝ) T' ×ˢ (univ : Set Torus2) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hz => ⟨hsub hz.1, hz.2⟩
  refine ⟨(hc.mono hprod).congr
    (fun z hz => congrFun (hWord z.1 hz.1) z.2), ?_, ?_⟩
  · intro h8 t ht x
    exact ((hd h8 t (hsub ht) x).mono hsub).congr
      (fun s hs => congrFun (hWord s hs) x) (congrFun (hWord t ht) x)
  · intro h9 t ht x i
    rw [hWord t ht]
    exact hx h9 t (hsub ht) x i

/-- Internal (L8252): `‖t^{−η/2} ∇^w φ‖_{L^∞([0,T′])} ≤ ‖t^{−η/2} ∇^w φ‖_{L^∞([0,T])}` for words of
order `≤ 10` on the class at `T` (`spaceTimeDerivativeWord_restrict`, `iSup_mono` over
`Ioc 0 T′ ⊆ Ioc 0 T`). -/
theorem weightedWordSup_restrict_le {T T' : ℝ} (hT : T' ≤ T) (η : ℝ) {φ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) {w : List (Option (Fin 2))}
    (hw : parabolicOrder w ≤ 10) :
    weightedWordSup act B T' η φ w ≤ weightedWordSup act B T η φ w := by
  unfold weightedWordSup
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [spaceTimeDerivativeWord_restrict hT hφ hw t ht]
  exact le_iSup_of_le t (le_iSup_of_le (Ioc_subset_Ioc_right hT ht) (le_iSup_of_le x le_rfl))

/-- Internal (L8247–8253, restriction in `T`): `‖φ_M‖_{S_M^{α,η}([0,T′])} ≤
‖φ_M‖_{S_M^{α,η}([0,T])}` for every field. Off the class at `T` the right side is `⊤`; on it,
`IsParabolicC10On.restrict`
and `weightedWordSup_restrict_le` (the words of `spaceTimeWords m`, `m ≤ 10`, have order `m`:
`mem_spaceTimeWords_iff`). No hypothesis on `α, η, M`. -/
theorem solBlockNorm_restrict_le {T T' : ℝ} (hT : T' ≤ T) (α η M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act B T' α η M φ ≤ solBlockNorm act B T α η M φ := by
  by_cases hc : IsParabolicC10On act B T φ
  · simp only [solBlockNorm, ite_eq_left hc, ite_eq_left (hc.restrict hT)]
    refine iSup_mono fun m => mul_le_mul_right (List.sum_le_sum fun w hw => ?_) _
    have hOrder : parabolicOrder w ≤ 10 :=
      ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ m.isLt)
    exact weightedWordSup_restrict_le hT η hc hOrder
  · simp [solBlockNorm, hc]

/-- Internal (`local:eq-N-lo`, L7899–7902): `N_lo` is antitone in `T` on `(0, 1/128]`: the set
for `T` is contained in the set for `T′ ≤ T` (`(32T)^{−1/2} ≤ (32T′)^{−1/2}`,
`Real.rpow_le_rpow_of_exponent_nonpos`), it is nonempty (`1` is in it for `T ≤ 1/32`) and the
set for `T′ > 0` is bounded above, so `csSup_le_csSup`. -/
theorem lowDyadicScale_le_of_le {T T' : ℝ} (hT' : 0 < T') (hT : T' ≤ T) (hT1 : T ≤ 1 / 128) :
    lowDyadicScale T ≤ lowDyadicScale T' := by
  have hmax := isGreatest_lowDyadicScale (hT'.trans_le hT) hT1
  refine (isGreatest_lowDyadicScale hT' (hT.trans hT1)).2 ⟨hmax.1.1, ?_⟩
  exact hmax.1.2.trans (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left hT (by norm_num)) (by norm_num))

/-- Internal (L8254–8259, restriction in `T`): the sequence norm on `[0, T′]` is at most that on
`[0, T]`: fewer admissible blocks (`lowDyadicScale_le_of_le`) and each block smaller
(`solBlockNorm_restrict_le`); `solNorm_le_iff` and `le_iSup₂`. -/
theorem solNorm_restrict_le {T T' : ℝ} (hT' : 0 < T') (hT : T' ≤ T) (hT1 : T ≤ 1 / 128)
    (α η : ℝ) (φ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T' α η φ ≤ solNorm act B T α η φ := by
  refine (solNorm_le_iff α η φ).2 fun j hj => ?_
  exact (solBlockNorm_restrict_le hT α η _ (φ j)).trans
    ((solNorm_le_iff α η φ).1 le_rfl j ((lowDyadicScale_le_of_le hT' hT hT1).trans hj))

omit [NormedSpace ℝ E] in
/-- Internal (L3567–3581): the frozen `C^γ_t L^r_x` norm on `[0, T′]` is at most that on `[0, T]`
(both suprema range over subsets: `Icc 0 T′ ⊆ Icc 0 T`, `Ioc s T′ ⊆ Ioc s T`). -/
theorem timeHolderLrENorm_restrict_le {T T' : ℝ} (hT : T' ≤ T) (γ : ℝ) (r : ℝ≥0∞)
    (g : ℝ → Torus2 → E) :
    timeHolderLrENorm T' γ r g ≤ timeHolderLrENorm T γ r g := by
  unfold timeHolderLrENorm
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · exact le_iSup_of_le t (le_iSup_of_le (Icc_subset_Icc_right hT ht) le_rfl)
  · exact le_iSup_of_le s (le_iSup_of_le (Icc_subset_Icc_right hT hs)
      (le_iSup_of_le t (le_iSup_of_le (Ioc_subset_Ioc_right hT ht) le_rfl)))

private theorem timeRegLrENorm_restrict_of_neg {T T' a : ℝ} (ha : a < 0) (hT : T' ≤ T)
    (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    timeRegLrENorm T' a r f ≤ timeRegLrENorm T a r f := by
  simp only [timeRegLrENorm, ite_eq_left ha]
  by_cases hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · have hsub : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT
    have hf' : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T')).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T') :=
      ⟨hf.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl),
        hf.2.mono fun _ hx => hx.mono_set hsub⟩
    rw [ite_eq_left hf, ite_eq_left hf']
    exact timeHolderLrENorm_restrict_le hT _ _ _
  · rw [ite_eq_right hf]
    exact le_top

/-- Internal (L8271–8281, restriction in `T`, for the source range `α < 0` as in
`modSolBlockNorm_add_le`): `‖φ_M‖_{S̃_M^α([0,T′])} ≤ ‖φ_M‖_{S̃_M^α([0,T])}`. If the class fails at
`T` the right side is `⊤`. Otherwise the words agree on `(0, T′]`
(`spaceTimeDerivativeWord_restrict`); for `a ∈ [−1, α]`, `a < 0`, only the primitive branch of
`timeRegLrENorm` occurs: its guard at `T` implies the guard at `T′` (`AEStronglyMeasurable` for
the smaller restricted measure, a.e. congruence; `IntegrableOn.mono_set`), the primitives
`∫_0^t` agree for `t ≤ T′`, and `timeHolderLrENorm_restrict_le`. -/
theorem modSolBlockNorm_restrict_le {ϰ α : ℝ} (hα : α < 0) {T T' : ℝ} (hT : T' ≤ T) (M : ℝ)
    (φ : ℝ → Torus2 → E) :
    modSolBlockNorm act B ϰ T' α M φ ≤ modSolBlockNorm act B ϰ T α M φ := by
  by_cases hc : IsParabolicC10On act B T φ
  · unfold modSolBlockNorm
    refine add_le_add (solBlockNorm_restrict_le hT α 0 M φ)
      (iSup_mono fun a => iSup_mono fun ha => iSup_mono fun m => ?_)
    refine mul_le_mul_right (List.sum_le_sum fun w hw => ?_) _
    have hOrder : parabolicOrder w ≤ 10 :=
      ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ m.isLt)
    have haNeg : a / 2 < 0 := by linarith [ha.2]
    rw [timeRegLrENorm_congr_of_neg _ haNeg (spaceTimeDerivativeWord_restrict hT hc hOrder)]
    exact timeRegLrENorm_restrict_of_neg haNeg hT _ _
  · simp [modSolBlockNorm, solBlockNorm, hc]

/-- Internal (L8283–8287, restriction in `T`): as `solNorm_restrict_le`, from
`modSolBlockNorm_restrict_le` and `lowDyadicScale_le_of_le`. -/
theorem modSolNorm_restrict_le {ϰ α : ℝ} (hα : α < 0) {T T' : ℝ} (hT' : 0 < T') (hT : T' ≤ T)
    (hT1 : T ≤ 1 / 128) (φ : ℕ → ℝ → Torus2 → E) :
    modSolNorm act B ϰ T' α φ ≤ modSolNorm act B ϰ T α φ := by
  refine (modSolNorm_le_iff ϰ α φ).2 fun j hj => ?_
  exact (modSolBlockNorm_restrict_le hα hT _ (φ j)).trans
    ((modSolNorm_le_iff ϰ α φ).1 le_rfl j ((lowDyadicScale_le_of_le hT' hT hT1).trans hj))

/-- Internal ("the trivial bound `t ≤ T`", L9384, L9404–9405, L9416, L9426, L9441–9445, L9467,
L9493, L9768, L9811 and L10426): for `η₁ ≤ η₂` and `0 < T`,
`‖φ_M‖_{S_M^{α,η₁}} ≤ T^{(η₂−η₁)/2} ‖φ_M‖_{S_M^{α,η₂}}`, for every field and every `α, M`.
On `(0, T]`, `t^{−η₁/2} = t^{(η₂−η₁)/2} t^{−η₂/2} ≤ T^{(η₂−η₁)/2} t^{−η₂/2}`
(`Real.rpow_add`, `Real.rpow_le_rpow`); then `ENNReal.ofReal_mul`, `ENNReal.mul_iSup` and the
finite word sums (`List.sum_map_mul_left`). Off the class both sides are `⊤` (`T^… > 0`).
This complements `exists_solBlockNorm_le_rpow_mul_solBlockNorm`
(`local:lem-sol-different-regularities-weights`, which needs `η₂ ≤ η₁`): e.g. at L9768 the
step `‖Φ_R‖_{S^{1−ϱ₁,−1+ϱ₁−κ}} ≲ T^{(1−λ−ϱ₁+κ)/2} ‖Φ_R‖_{S^{1−ϱ₁,−λ}}` is this shift, not that
lemma. -/
theorem solBlockNorm_le_rpow_mul_of_eta_le {T : ℝ} (hT : 0 < T) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (α M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act B T α η₁ M φ ≤
      ENNReal.ofReal (T ^ ((η₂ - η₁) / 2)) * solBlockNorm act B T α η₂ M φ := by
  let c := ENNReal.ofReal (T ^ ((η₂ - η₁) / 2))
  change solBlockNorm act B T α η₁ M φ ≤ c * solBlockNorm act B T α η₂ M φ
  by_cases hc : IsParabolicC10On act B T φ
  · have hWord (w : List (Option (Fin 2))) :
        weightedWordSup act B T η₁ φ w ≤ c * weightedWordSup act B T η₂ φ w := by
      simp only [weightedWordSup, ENNReal.mul_iSup]
      refine iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => ?_
      have hpow : t ^ (-η₁ / 2) ≤ T ^ ((η₂ - η₁) / 2) * t ^ (-η₂ / 2) := by
        calc
          t ^ (-η₁ / 2) = t ^ ((η₂ - η₁) / 2) * t ^ (-η₂ / 2) := by
            rw [← Real.rpow_add ht.1]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) (Real.rpow_nonneg ht.1.le _)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
    simp only [solBlockNorm, ite_eq_left hc, ENNReal.mul_iSup, weightedSpaceTimeSup]
    refine iSup_mono fun m => (mul_le_mul_right (List.sum_le_sum fun w _ => hWord w) _).trans ?_
    rw [List.sum_map_mul_left, mul_left_comm]
  · have hc0 : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _))
    simp only [solBlockNorm, ite_eq_right hc, ENNReal.mul_top hc0, le_refl]

/-- Internal (as `solBlockNorm_le_rpow_mul_of_eta_le`, for the sequence norm `S^{α,η}`):
`solNorm_le_iff`, `le_iSup₂` and `mul_le_mul_left'`. -/
theorem solNorm_le_rpow_mul_of_eta_le {T : ℝ} (hT : 0 < T) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (α : ℝ)
    (φ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η₁ φ ≤ ENNReal.ofReal (T ^ ((η₂ - η₁) / 2)) * solNorm act B T α η₂ φ := by
  refine (solNorm_le_iff α η₁ φ).2 fun j hj => ?_
  exact (solBlockNorm_le_rpow_mul_of_eta_le hT hη α _ (φ j)).trans
    (mul_le_mul_right ((solNorm_le_iff α η₂ φ).1 le_rfl j hj) _)

/-- Internal (L10211–10214, restriction in `T` combined with the weight shift): for
`0 < T′ ≤ T` and `η₁ ≤ η₂`,
`‖W_M‖_{S_M^{α,η₁}([0,T′])} ≤ T′^{(η₂−η₁)/2} ‖W_M‖_{S_M^{α,η₂}([0,T])}`
(`solBlockNorm_le_rpow_mul_of_eta_le` at `T′`, then `solBlockNorm_restrict_le`). -/
theorem solBlockNorm_restrict_le_rpow_mul {T T' : ℝ} (hT' : 0 < T') (hT : T' ≤ T) {η₁ η₂ : ℝ}
    (hη : η₁ ≤ η₂) (α M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act B T' α η₁ M φ ≤
      ENNReal.ofReal (T' ^ ((η₂ - η₁) / 2)) * solBlockNorm act B T α η₂ M φ := by
  exact (solBlockNorm_le_rpow_mul_of_eta_le hT' hη α M φ).trans
    (mul_le_mul_right (solBlockNorm_restrict_le hT α η₂ M φ) _)

omit [NormedSpace ℝ E] in
/-- Internal (L10203–10210, the dyadic time decomposition used in the endpoint-weight argument):
for `η₁ ≤ η₂` and `0 < T`, the `t^{−η₂/2}`-weighted supremum over `(0, T]` is
at most `2^{(η₂−η₁)/2}` times the supremum over `k` of
`(T/2^k)^{(η₁−η₂)/2} ‖t^{−η₁/2} f‖_{L^∞((0, T/2^k])}`. Every `t ∈ (0, T]` lies in a slab
`(T/2^{k+1}, T/2^k]`, where
`t^{(η₁−η₂)/2} ≤ (T/2^{k+1})^{(η₁−η₂)/2} = 2^{(η₂−η₁)/2} (T/2^k)^{(η₁−η₂)/2}`
by monotonicity at nonpositive exponent. Applying the e2 estimate on a shortened horizon
still requires its dyadic floors there, including those for `M` and `N` in F-8c. -/
theorem iSup_weighted_le_iSup_dyadic_slab {T : ℝ} (hT : 0 < T) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (f : ℝ → Torus2 → E) :
    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η₂ / 2)) * ‖f t x‖ₑ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((η₂ - η₁) / 2)) *
        ⨆ k : ℕ, ENNReal.ofReal ((T / 2 ^ k) ^ ((η₁ - η₂) / 2)) *
          ⨆ t ∈ Ioc (0 : ℝ) (T / 2 ^ k), ⨆ x : Torus2,
            ENNReal.ofReal (t ^ (-η₁ / 2)) * ‖f t x‖ₑ := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div ht.1).2 ht.2)
    (by norm_num : 1 < (2 : ℝ))
  have htHi : t ≤ T / (2 : ℝ) ^ k := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [mul_comm t] using (le_div_iff₀ ht.1).1 hk
  have htLo : T / (2 : ℝ) ^ (k + 1) < t := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa only [mul_comm t] using (div_lt_iff₀ ht.1).1 hk'
  have hpow : (T / (2 : ℝ) ^ (k + 1)) ^ ((η₁ - η₂) / 2) =
      (2 : ℝ) ^ ((η₂ - η₁) / 2) * (T / (2 : ℝ) ^ k) ^ ((η₁ - η₂) / 2) := by
    rw [pow_succ, ← div_div, Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -((η₁ - η₂) / 2) = (η₂ - η₁) / 2 by ring, mul_comm]
  have hFactor : ENNReal.ofReal (t ^ ((η₁ - η₂) / 2)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((η₂ - η₁) / 2)) *
        ENNReal.ofReal ((T / (2 : ℝ) ^ k) ^ ((η₁ - η₂) / 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← hpow]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) htLo.le (by linarith))
  rw [show -η₂ / 2 = (η₁ - η₂) / 2 + -η₁ / 2 by ring, Real.rpow_add ht.1,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
  refine (mul_le_mul_left hFactor _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_iSup_of_le k ?_
  refine mul_le_mul_right ?_ _
  exact le_iSup_of_le t (le_iSup_of_le (⟨ht.1, htHi⟩ : t ∈ Ioc 0 _) (le_iSup_of_le x le_rfl))

end Restriction

section DuhamelSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Internal (L7887–7892, causality of the time-localised Duhamel block): `(D_{K,N}Ψ)(t, x)` depends
only on `Ψ` at the times `s ∈ (0, t)` (`setIntegral_congr_fun` on `Ioo 0 t ×ˢ univ`). Used for
the restriction of the fixed-point map to a shorter horizon. -/
theorem dyadicDuhamel_congr_Ioo (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (N : ℝ)
    {Ψ Ψ' : ℝ → Torus2 → E} {t : ℝ} (h : ∀ s ∈ Ioo (0 : ℝ) t, Ψ s = Ψ' s) (x : Torus2) :
    dyadicDuhamel K χ N Ψ t x = dyadicDuhamel K χ N Ψ' t x := by
  unfold dyadicDuhamel
  refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
  rw [h z.1 hz.1]

omit [CompleteSpace E] in
/-- Internal (`local:Duh-LWP-block#initial-support`, L7887–7895; the support clause of
`local:eq-ball`, L10583–10585, and of `local:assumption-nonlinear-setup`, L9527): for `χ` in the
cutoff class, `(D_{K,N}Ψ)(t, x) = 0` for `t ≤ 1/(16N²)`. For `s ∈ (0, t)`,
`0 ≤ N²(t − s) < N² t ≤ 1/16`, outside `supp χ ⊆ [1/16, 16]`, so the kernel `χ_N(t − s) K` is
`0` (`dyadicKernel`, `zero_smul`) and the integral is `0`. For `N = 0` the hypothesis reads
`t ≤ 0` (`1/0 = 0`) and the domain `Ioo 0 t` is empty. No hypothesis on `K` or `Ψ`. -/
theorem dyadicDuhamel_eq_zero_of_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (N : ℝ) (Ψ : ℝ → Torus2 → E) {t : ℝ}
    (ht : t ≤ 1 / (16 * N ^ 2)) (x : Torus2) :
    dyadicDuhamel K χ N Ψ t x = 0 := by
  by_cases hN : N = 0
  · have ht0 : t ≤ 0 := by simpa [hN] using ht
    simp [dyadicDuhamel, Ioo_eq_empty_of_le ht0]
  have hN2 : 0 < N ^ 2 := sq_pos_of_ne_zero hN
  unfold dyadicDuhamel
  calc
    _ = ∫ _ in Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2), (0 : E) := by
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
      have hu : N ^ 2 * (t - z.1) < 1 / 16 := by
        calc
          N ^ 2 * (t - z.1) < N ^ 2 * t := by
            exact mul_lt_mul_of_pos_left (sub_lt_self _ hz.1.1) hN2
          _ ≤ 1 / 16 := by
            have hb := (le_div_iff₀ (mul_pos (by norm_num) hN2)).1 ht
            nlinarith
      have hzero : χ (N ^ 2 * (t - z.1)) = 0 := by
        by_contra hne
        exact (not_le_of_gt hu) (hχ.2.2.1 hne).1
      simp [dyadicKernel, dyadicCutoffN, hzero]
    _ = 0 := integral_zero _ _

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}

omit [CompleteSpace E] in
/-- Internal (L8344–8351): `‖φ‖_{𝒩_M^{α,ν}([0,T])}` depends only on `φ` at the times `t ∈ (0, T]`
(the guard: integrands agree on `Ioo 0 t ⊆ Ioc 0 T`; the block: `dyadicDuhamel_congr_Ioo` at every
`t ∈ (0, T]`, then `solBlockNorm_congr_Ioc`). -/
theorem nlBlockNorm_congr_Ioc (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T : ℝ} (α ν M : ℝ) {φ ψ : ℝ → Torus2 → E} (h : ∀ t ∈ Ioc (0 : ℝ) T, φ t = ψ t) :
    nlBlockNorm act B K χ T α ν M φ = nlBlockNorm act B K χ T α ν M ψ := by
  have hlocal (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      φ s = ψ s :=
    h s ⟨hs.1, hs.2.le.trans ht.2⟩
  have hInt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ) ↔
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (ψ z.1 z.2))
        (Ioo 0 t ×ˢ univ) :=
    integrableOn_congr_fun (fun z hz => by rw [hlocal t ht z.1 hz.1])
      (measurableSet_Ioo.prod MeasurableSet.univ)
  by_cases hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  · have hψ t ht x := (hInt t ht x).1 (hφ t ht x)
    rw [nlBlockNorm_eq_of_integrableOn K χ α ν M hφ, nlBlockNorm_eq_of_integrableOn K χ α ν M hψ]
    exact solBlockNorm_congr_Ioc (α + 2) ν M fun t ht =>
      funext (dyadicDuhamel_congr_Ioo K χ M (hlocal t ht))
  · simp only [nlBlockNorm, ite_eq_right hφ]
    rw [ite_eq_right (fun hψ => hφ fun t ht x => (hInt t ht x).2 (hψ t ht x))]

omit [CompleteSpace E] in
/-- Internal (L8344–8351, restriction in `T`): `‖φ‖_{𝒩_M^{α,ν}([0,T′])} ≤ ‖φ‖_{𝒩_M^{α,ν}([0,T])}`.
If the guard fails at `T` the right side is `⊤`; otherwise it holds at `T′ ≤ T`, the Duhamel
block does not depend on the horizon, and `solBlockNorm_restrict_le`. -/
theorem nlBlockNorm_restrict_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T T' : ℝ} (hT : T' ≤ T) (α ν M : ℝ) (φ : ℝ → Torus2 → E) :
    nlBlockNorm act B K χ T' α ν M φ ≤ nlBlockNorm act B K χ T α ν M φ := by
  by_cases hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  · rw [nlBlockNorm_eq_of_integrableOn K χ α ν M
      (fun t ht => hφ t (Ioc_subset_Ioc_right hT ht)), nlBlockNorm_eq_of_integrableOn K χ α ν M hφ]
    exact solBlockNorm_restrict_le hT (α + 2) ν M _
  · simp only [nlBlockNorm, ite_eq_right hφ, le_top]

omit [CompleteSpace E] in
/-- Internal (L8353–8355, restriction in `T`): from `nlBlockNorm_restrict_le` and
`lowDyadicScale_le_of_le`. -/
theorem nlNorm_restrict_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T T' : ℝ} (hT' : 0 < T') (hT : T' ≤ T) (hT1 : T ≤ 1 / 128) (α ν : ℝ)
    (φ : ℝ → Torus2 → E) :
    nlNorm act B K χ T' α ν φ ≤ nlNorm act B K χ T α ν φ := by
  refine (nlNorm_le_iff K χ α ν φ).2 fun j hj => ?_
  exact (nlBlockNorm_restrict_le K χ hT α ν _ φ).trans
    ((nlNorm_le_iff K χ α ν φ).1 le_rfl j ((lowDyadicScale_le_of_le hT' hT hT1).trans hj))

omit [CompleteSpace E] in
/-- Internal (weight shift for `𝒩`, as `solBlockNorm_le_rpow_mul_of_eta_le`, e.g. L10426):
for `ν₁ ≤ ν₂` and `0 < T`, `‖φ‖_{𝒩_M^{α,ν₁}} ≤ T^{(ν₂−ν₁)/2} ‖φ‖_{𝒩_M^{α,ν₂}}` (same guard on
both sides). -/
theorem nlBlockNorm_le_rpow_mul_of_nu_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    {T : ℝ} (hT : 0 < T) {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) (α M : ℝ) (φ : ℝ → Torus2 → E) :
    nlBlockNorm act B K χ T α ν₁ M φ ≤
      ENNReal.ofReal (T ^ ((ν₂ - ν₁) / 2)) * nlBlockNorm act B K χ T α ν₂ M φ := by
  by_cases hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  · rw [nlBlockNorm_eq_of_integrableOn K χ α ν₁ M hφ, nlBlockNorm_eq_of_integrableOn K χ α ν₂ M hφ]
    exact solBlockNorm_le_rpow_mul_of_eta_le hT hν (α + 2) M _
  · have hc : ENNReal.ofReal (T ^ ((ν₂ - ν₁) / 2)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _))
    simp only [nlBlockNorm, ite_eq_right hφ, ENNReal.mul_top hc, le_refl]

end DuhamelSupport

section ShortHorizon

/-- Internal: a horizon `T'` comparable to the evaluation time `t` on which the original
dyadic scales stay admissible.

The proof takes `T' = min T (max 1 (1/(32c)) * t)`. If `T' = T`, the given floors apply.
Otherwise `T' ≥ t ≥ 1/(16K²)` and `T' ≥ t/(32c) ≥ 1/(32M²)`, so `(32T')^(-1/2) ≤ 2^j, 2^l ≤ 2^k`
(`csSup_le`; the set is nonempty since `T ≤ 1/128`). In the second trichotomy estimate,
`hMN` follows from `2^l ≤ (2^k)^(1-θ)`. -/
theorem exists_horizon_for_trichotomy_floor {T t c : ℝ} {j l k : ℕ}
    (ht : t ∈ Ioc (0 : ℝ) T) (hT : T ≤ 1 / 128) (hc : 0 < c)
    (hK : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (hM : lowDyadicScale T ≤ (2 : ℝ) ^ l)
    (hMN : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ k)
    (htK : 1 / (16 * ((2 : ℝ) ^ j) ^ 2) ≤ t)
    (htM : c / ((2 : ℝ) ^ l) ^ 2 ≤ t) :
    ∃ T' : ℝ, t ≤ T' ∧ T' ≤ T ∧ T' ≤ max 1 (1 / (32 * c)) * t ∧
      lowDyadicScale T' ≤ (2 : ℝ) ^ j ∧ lowDyadicScale T' ≤ (2 : ℝ) ^ l ∧
      lowDyadicScale T' ≤ (2 : ℝ) ^ k := by
  let U := max 1 (1 / (32 * c)) * t
  have htU : t ≤ U := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left 1 (1 / (32 * c))) ht.1.le
  refine ⟨min T U, le_min ht.2 htU, min_le_left _ _, min_le_right _ _, ?_⟩
  by_cases hTU : T ≤ U
  · rw [min_eq_left hTU]
    exact ⟨hK, hM, hM.trans hMN⟩
  have hUT : U ≤ T := le_of_not_ge hTU
  have hUpos : 0 < U := ht.1.trans_le htU
  have hUmax := isGreatest_lowDyadicScale hUpos (hUT.trans hT)
  have hFloor (P : ℝ) (hP : 0 < P) (hPtime : 1 / P ^ 2 ≤ 32 * U) :
      lowDyadicScale U ≤ P := by
    have h32U : 0 < 32 * U := by positivity
    have hbound : (32 * U) ^ (-(1 / 2 : ℝ)) ≤ P := by
      rw [Real.rpow_neg h32U.le, ← Real.sqrt_eq_rpow]
      apply (inv_le_comm₀ (Real.sqrt_pos.2 h32U) hP).2
      apply Real.le_sqrt_of_sq_le
      rwa [inv_pow, ← one_div]
    unfold lowDyadicScale
    exact csSup_le ⟨_, hUmax.1⟩ fun _ hN => hN.2.trans hbound
  have hj : lowDyadicScale U ≤ (2 : ℝ) ^ j := by
    apply hFloor _ (by positivity)
    calc
      1 / ((2 : ℝ) ^ j) ^ 2 = 16 * (1 / (16 * ((2 : ℝ) ^ j) ^ 2)) := by field_simp
      _ ≤ 16 * t := mul_le_mul_of_nonneg_left htK (by norm_num)
      _ ≤ 32 * U := by linarith
  have hl : lowDyadicScale U ≤ (2 : ℝ) ^ l := by
    have hct : (1 / (32 * c)) * t ≤ U :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1.le
    apply hFloor _ (by positivity)
    calc
      1 / ((2 : ℝ) ^ l) ^ 2 = 32 * ((1 / (32 * c)) * (c / ((2 : ℝ) ^ l) ^ 2)) := by
        field_simp [hc.ne']
      _ ≤ 32 * ((1 / (32 * c)) * t) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htM (by positivity))
          (by norm_num)
      _ ≤ 32 * U := mul_le_mul_of_nonneg_left hct (by norm_num)
  rw [min_eq_right hUT]
  exact ⟨hj, hl, hl.trans hMN⟩

/-- Internal: a dyadic Duhamel block of a bilinear input vanishes before the support time of
its first factor.

The proof applies `dyadicDuhamel_congr_Ioo` with zero source and `map_zero`, using `s < t ≤ a`
and `s ≤ T`. The input has the shape of the frozen second trichotomy estimate:
`Q (W s y) (covD … (g s) y)` with `t < c/(2^l)^2 → W t = 0`. -/
theorem dyadicDuhamel_bilinear_eq_zero_of_input_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (N : ℝ)
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) {W : ℝ → Torus2 → E}
    (G : ℝ → Torus2 → E) {a T t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hta : t ≤ a)
    (hW : ∀ s ∈ Ioc (0 : ℝ) T, s < a → W s = 0) (x : Torus2) :
    dyadicDuhamel K χ N (fun s y => Q (W s y) (G s y)) t x = 0 := by
  calc
    _ = dyadicDuhamel K χ N 0 t x := by
      apply dyadicDuhamel_congr_Ioo
      intro s hs
      funext y
      simp [hW s ⟨hs.1, hs.2.le.trans ht.2⟩ (hs.2.trans_le hta)]
    _ = 0 := by simp [dyadicDuhamel]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal: a flow from a rough initial datum stays one on a shorter positive horizon.

The proof unfolds `IsYMFlowFrom` and restricts as in `isYMFlowOn_mono_chart` and
`isContNegHolderOn_mono_chart`. -/
theorem isYMFlowFrom_mono_horizon (S : YMHSetting n 𝔤 V) {κ T T' : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT' : 0 < T') (hT'T : T' ≤ T) (hB : IsYMFlowFrom S κ T A₀ B) :
    IsYMFlowFrom S κ T' A₀ B := by
  unfold IsYMFlowFrom at hB ⊢
  obtain ⟨_, hflow, A, hA, hA₀, hrep⟩ := hB
  have hIoc : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT'T
  have hIcc : Icc (0 : ℝ) T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'T
  refine ⟨hT', ⟨hflow.1.mono (prod_mono hIoc Subset.rfl), ?_⟩, A, ⟨?_, ?_⟩, hA₀, ?_⟩
  · exact fun t ht x => hflow.2 t (interior_mono hIoc ht) x
  · exact fun t ht => hA.1 t (hIcc ht)
  · exact fun t ht => (hA.2 t (hIcc ht)).mono_left (nhdsWithin_mono t hIcc)
  · exact fun t ht => hrep t (hIoc ht)

end ShortHorizon

namespace Proofs

section WeightedInputCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Hölder in time followed by Tonelli gives the uniform-bound form of integral Minkowski.
omit [CompleteSpace E] in
private theorem eLpNorm_integral_le_of_slice_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r W : ℝ≥0∞} (hr : 1 ≤ r) {g : ℝ → Torus2 → E}
    (hg : AEStronglyMeasurable (Function.uncurry g) (μ.prod volume))
    (hW : ∀ᵐ t ∂μ, eLpNorm (g t) r volume ≤ W) :
    eLpNorm (fun x => ∫ t, g t x ∂μ) r volume ≤ μ univ * W := by
  have hI : AEStronglyMeasurable (fun x => ∫ t, g t x ∂μ) volume :=
    hg.prod_swap.integral_prod_right'
  by_cases htop : r = ⊤
  · subst r
    have hmk : ∀ᵐ z ∂μ.prod volume, ‖hg.mk (Function.uncurry g) z‖ₑ ≤ W := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.stronglyMeasurable_mk.enorm
        measurable_const)).2
      filter_upwards [hg.prodMk_left, hW, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with t ht hWt heq
      change AEStronglyMeasurable (g t) volume at ht
      rw [eLpNorm_exponent_top ht] at hWt
      filter_upwards [heq, enorm_ae_le_eLpNormEssSup (g t) volume] with x hx hnorm
      change ‖Function.uncurry g (t, x)‖ₑ ≤ _ at hnorm
      rw [hx] at hnorm
      exact hnorm.trans hWt
    have hle : ∀ᵐ z ∂volume.prod μ, ‖g z.2 z.1‖ₑ ≤ W :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (by
        filter_upwards [hg.ae_eq_mk, hmk] with z hz hnorm
        exact hz.symm ▸ hnorm)
    rw [eLpNorm_exponent_top hI]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [Measure.ae_ae_of_ae_prod hle] with x hx
    exact (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_ae hx).trans_eq (by rw [lintegral_const, mul_comm]))
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let p := r.toReal
  have hp : 1 ≤ p := by simpa [p] using ENNReal.toReal_mono htop hr
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hpow {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → E}
      (hf : AEStronglyMeasurable f ν) : (eLpNorm f r ν) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 htop hf, ← ENNReal.rpow_mul]
    change (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p * p) = _
    rw [one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hpt : ∀ᵐ x ∂(volume : Measure Torus2), ‖∫ t, g t x ∂μ‖ₑ ^ p ≤
      (∫⁻ t, ‖g t x‖ₑ ^ p ∂μ) * μ univ ^ (p - 1) := by
    filter_upwards [hg.prod_swap.prodMk_left] with x hx
    change AEStronglyMeasurable (fun t => g t x) μ at hx
    have hle := (enorm_integral_le_lintegral_enorm (g · x)).trans
      ((lintegral_enorm_le_eLpNorm_one (μ := μ)).trans
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr hx))
    have h := ENNReal.rpow_le_rpow hle hp0.le
    simpa only [ENNReal.toReal_one, div_one, ← show p = r.toReal from rfl,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      hpow hx, ← ENNReal.rpow_mul, show (1 - 1 / p) * p = p - 1 by field_simp] using h
  have hmeas : AEMeasurable (fun z : ℝ × Torus2 => ‖g z.1 z.2‖ₑ ^ p) (μ.prod volume) :=
    hg.enorm.pow_const p
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [hpow hI, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  calc
    _ ≤ ∫⁻ x, (∫⁻ t, ‖g t x‖ₑ ^ p ∂μ) * μ univ ^ (p - 1) := lintegral_mono_ae hpt
    _ = (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p ∂volume ∂μ) * μ univ ^ (p - 1) := by
      rw [lintegral_mul_const'' _ hmeas.lintegral_prod_left',
        lintegral_lintegral_swap hmeas.prod_swap]
    _ ≤ (W ^ p * μ univ) * μ univ ^ (p - 1) := by
      apply mul_le_mul' ?_ le_rfl
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_left, hW] with t ht hWt
      change AEStronglyMeasurable (g t) volume at ht
      rw [← hpow ht]
      exact ENNReal.rpow_le_rpow hWt hp0.le
    _ = _ := by
      have h := ENNReal.rpow_add_of_nonneg (x := μ univ) 1 (p - 1) zero_le_one hp'
      rw [show 1 + (p - 1) = p by ring, ENNReal.rpow_one] at h
      rw [mul_assoc, ← h, mul_comm]

omit [CompleteSpace E] in
private theorem eLpNorm_intervalIntegral_le_of_slice_bound {T a b : ℝ}
    {r W : ℝ≥0∞} (hr : 1 ≤ r) {g : SchauderCylinderField E}
    (hg : AEStronglyMeasurable (Function.uncurry g) (schauderCylinder T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hW : ∀ t ∈ Ioc a b, eLpNorm (g t) r volume ≤ W) :
    eLpNorm (fun x => ∫ t in a..b, g t x) r volume ≤ ENNReal.ofReal (b - a) * W := by
  rw [show (fun x => ∫ t in a..b, g t x) = fun x => ∫ t in Ioc a b, g t x by
    funext x; exact intervalIntegral.integral_of_le hab]
  simpa only [Measure.restrict_apply_univ, Real.volume_Ioc] using
    eLpNorm_integral_le_of_slice_bound hr
      (hg.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
        le_rfl)) ((ae_restrict_mem measurableSet_Ioc).mono hW)

omit [CompleteSpace E] in
private theorem cutoffPrimitive_aestronglyMeasurable {T a : ℝ} {g : SchauderCylinderField E}
    (ha : 0 ≤ a) (hg : AEStronglyMeasurable (Function.uncurry g) (schauderCylinder T)) :
    AEStronglyMeasurable (Function.uncurry (fun t x => ∫ u in Ioc a t, g u x))
      (schauderCylinder T) := by
  let G := hg.mk (Function.uncurry g)
  let F : (ℝ × Torus2) × ℝ → E := {z | a < z.2 ∧ z.2 ≤ z.1.1}.indicator
    (fun z => G (z.2, z.1.2))
  have hFm : StronglyMeasurable F :=
    (hg.stronglyMeasurable_mk.comp_measurable (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
  have heq : ∀ᵐ x ∂(volume : Measure Torus2),
      ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)), g u x = G (u, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.ae_eq_mk)
  have ht : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hG := hFm.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) T))
  refine hG.aestronglyMeasurable.congr ?_
  filter_upwards [ht, Measure.quasiMeasurePreserving_snd.ae heq] with z hz hzx
  have hsub : Ioc a z.1 ⊆ Ioc 0 T := Ioc_subset_Ioc ha hz.2
  change (∫ u, (Ioc a z.1).indicator (fun u => G (u, z.2)) u ∂volume.restrict (Ioc 0 T)) = _
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hzx.mono fun _ h => h.symm))

private theorem cutoff_primitive_increment_le {T L K q : ℝ} {r W : ℝ≥0∞}
    (hr : 1 ≤ r) (hL : 0 < L) (hK : 0 ≤ K) (hq : 0 ≤ q)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψK : ∀ t, ‖ψ t‖ ≤ K)
    (hdψK : ∀ t, ‖deriv ψ t‖ ≤ K) (hψ0 : ∀ t > 16, ψ t = 0)
    {g : SchauderCylinderField E} (hg : Integrable (Function.uncurry g) (schauderCylinder T))
    (hW : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc a T,
      eLpNorm (fun x => ∫ u in a..b, g u x) r volume ≤ ENNReal.ofReal ((b - a) ^ q) * W)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) :
    eLpNorm (fun x => ∫ u in s..t, ψ (L * u) • g u x) r volume ≤
      ENNReal.ofReal ((K + 16 * K) * (min (t - s) (16 / L)) ^ q) * W := by
  let h (u : ℝ) := ψ (L * u)
  have hh : ContDiff ℝ 1 h := hψ.comp (contDiff_const.mul contDiff_id)
  have hdh (u : ℝ) : ‖deriv h u‖ ≤ L * K := by
    have hd := (hψ.differentiable_one (L * u)).hasDerivAt.comp u
      ((hasDerivAt_id u).const_mul L)
    have heq : deriv h u = deriv ψ (L * u) * L := by simpa [h, Function.comp_def] using hd.deriv
    rw [heq, norm_mul, Real.norm_of_nonneg hL.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (hdψK _) hL.le
  have hz {v w : ℝ} (hv : 16 / L ≤ v) (hvw : v ≤ w) (x : Torus2) :
      (∫ u in v..w, h u • g u x) = 0 := by
    rw [intervalIntegral.integral_of_le hvw]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    have hu' := (div_lt_iff₀ hL).mp (hv.trans_lt hu.1)
    simp [h, hψ0 _ (by rwa [mul_comm] at hu')]
  by_cases hsL : s ≤ 16 / L
  swap
  · have heq : (fun x => ∫ u in s..t, h u • g u x) = 0 :=
      funext (hz (le_of_not_ge hsL) ht.1)
    change eLpNorm (fun x => ∫ u in s..t, h u • g u x) r volume ≤ _
    rw [heq, eLpNorm_zero]
    exact bot_le
  let b := min t (16 / L)
  have hsb : s ≤ b := le_min ht.1 hsL
  have hbt : b ≤ t := min_le_left ..
  have hlen : L * (b - s) ≤ 16 := by
    rw [mul_comm, ← le_div_iff₀ hL]
    exact (sub_le_self _ hs.1).trans (min_le_right ..)
  have hclipped : b - s ≤ min (t - s) (16 / L) :=
    le_min (sub_le_sub_right hbt _) ((sub_le_self _ hs.1).trans (min_le_right ..))
  let G (u : ℝ) (x : Torus2) := ∫ v in Ioc s u, g v x
  let J (u : ℝ) (x : Torus2) := deriv h u • G u x
  have hGm : AEStronglyMeasurable (Function.uncurry J) (schauderCylinder T) := by
    exact (hh.continuous_deriv_one.measurable.comp measurable_fst).aestronglyMeasurable.smul
      (cutoffPrimitive_aestronglyMeasurable hs.1 hg.aestronglyMeasurable)
  have hIbP : (fun x => ∫ u in s..t, h u • g u x) =ᵐ[volume]
      h b • G b - (fun x => ∫ u in s..b, J u x) := by
    filter_upwards [hg.prod_left_ae] with x hx
    have hI {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ T) :
        IntervalIntegrable (fun u => g u x) volume v w :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hvw).mpr
        (hx.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hv hw) le_rfl))
    have hcut {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ T) :
        IntervalIntegrable (fun u => h u • g u x) volume v w :=
      (hI hv hvw hw).continuousOn_smul hh.continuous.continuousOn
    have hclip : (∫ u in s..t, h u • g u x) = ∫ u in s..b, h u • g u x := by
      by_cases htL : t ≤ 16 / L
      · simp [b, min_eq_left htL]
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcut hs.1 hsb (hbt.trans ht.2)) (hcut (hs.1.trans hsb) hbt ht.2),
          hz (by simp [b, min_eq_right (le_of_not_ge htL)]) hbt x, add_zero]
    rw [hclip, intervalIntegral_smul_eq_sub_intervalIntegral_deriv_smul_primitive hh
      (hI hs.1 hsb (hbt.trans ht.2)) hsb]
    change h b • (∫ u in s..b, g u x) - _ = h b • G b x - _
    rw [intervalIntegral.integral_of_le hsb]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hsb] at hu
    simp only [J, G, intervalIntegral.integral_of_le hu.1]
  have hC (u : ℝ) (hu : u ∈ Icc s b) :
      eLpNorm (G u) r volume ≤ ENNReal.ofReal ((b - s) ^ q) * W := by
    have h := (hW s hs u ⟨hu.1, hu.2.trans (hbt.trans ht.2)⟩).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (sub_nonneg.mpr hu.1) (sub_le_sub_right hu.2 _) hq)) le_rfl)
    simpa only [G, intervalIntegral.integral_of_le hu.1] using h
  have hJ : ∀ u ∈ Ioc s b, eLpNorm (J u) r volume ≤
      ENNReal.ofReal (L * K) * (ENNReal.ofReal ((b - s) ^ q) * W) := by
    intro u hu
    change eLpNorm (deriv h u • G u) r volume ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hdh u)) (hC u (Ioc_subset_Icc_self hu))
  have hterm : eLpNorm (h b • G b) r volume ≤
      ENNReal.ofReal K * (ENNReal.ofReal ((b - s) ^ q) * W) := by
    rw [eLpNorm_const_smul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hψK _)) (hC b ⟨hsb, le_rfl⟩)
  change eLpNorm (fun x => ∫ u in s..t, h u • g u x) r volume ≤ _
  rw [eLpNorm_congr_ae hIbP]
  calc
    _ ≤ eLpNorm (h b • G b) r volume + eLpNorm (fun x => ∫ u in s..b, J u x) r volume :=
      eLpNorm_sub_le hr
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((b - s) ^ q) * W) +
        ENNReal.ofReal (b - s) * (ENNReal.ofReal (L * K) * (ENNReal.ofReal ((b - s) ^ q) * W)) :=
      add_le_add hterm (eLpNorm_intervalIntegral_le_of_slice_bound hr hGm hs.1 hsb
        (hbt.trans ht.2) hJ)
    _ ≤ _ := by
      rw [← mul_assoc (ENNReal.ofReal (b - s)), ← add_mul,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hsb), ← ENNReal.ofReal_add hK (by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hbound : K + (b - s) * (L * K) ≤ K + 16 * K := by
        nlinarith [mul_le_mul_of_nonneg_right hlen hK]
      exact mul_le_mul hbound (Real.rpow_le_rpow (sub_nonneg.mpr hsb) hclipped hq)
        (Real.rpow_nonneg (sub_nonneg.mpr hsb) _) (by positivity)

omit [CompleteSpace E] in
private theorem cutoff_primitive_sub_ae {T s t : ℝ} {g : SchauderCylinderField E}
    (hg : Integrable (Function.uncurry g) (schauderCylinder T))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (fun x => (∫ u in (0 : ℝ)..t, g u x) - ∫ u in (0 : ℝ)..s, g u x) =ᵐ[volume]
      fun x => ∫ u in s..t, g u x := by
  filter_upwards [hg.prod_left_ae] with x hx
  have hI {v : ℝ} (hv : 0 ≤ v) (hvT : v ≤ T) :
      IntervalIntegrable (fun u => g u x) volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
      (hx.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hvT) le_rfl))
  exact intervalIntegral.integral_interval_sub_left (hI (hs.trans hst) ht) (hI hs (hst.trans ht))

/-- TeX L3598–3624 and L8667–8673. Integrate the scaled cutoff against the primitive,
bound its increments at short and long time separations, and use the slice norm at order zero. -/
theorem exists_timeRegLrENorm_weighted_input_cutoff_le
    {β β' η : ℝ} (hβ' : -2 < β') (hβ'β : β' ≤ β) (hβ : β ≤ 0) (hη : η ≤ 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (j : ℕ) (f : SchauderCylinderField E),
      0 < T → T ≤ 1 →
      Integrable (Function.uncurry f) (schauderCylinder T) →
      timeRegLrENorm T (β' / 2) r (fun t x => dyadicCutoffN χ ((2 : ℝ) ^ j) t • f t x) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (β' - β - η)) *
          timeRegLrENorm T (β / 2) r (schauderWeightedField η f) := by
  let ψ (u : ℝ) := χ u * u ^ (η / 2)
  have hχ0 {u : ℝ} (hu : u ∉ Icc (1 / 16 : ℝ) 16) : χ u = 0 :=
    Function.notMem_support.mp (fun hn => hu (hχ.2.2.1 hn))
  have hψ : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = 0
    · subst u
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)] with v hv
      simp [ψ, hχ0 (fun hn => hv.not_ge hn.1)]
    · exact (hχ.1.of_le (by simp)).contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne hu)
  have hψc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1 / 16 : ℝ)) (b := 16))
    intro u hu
    by_contra hn
    exact hu (by simp [ψ, hχ0 hn])
  obtain ⟨K₀, hK₀⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨K₁, hK₁⟩ := hψ.continuous_deriv_one.bounded_above_of_compact_support hψc.deriv
  let K := max 1 (max K₀ K₁)
  have hK : 1 ≤ K := le_max_left ..
  have hψK (u : ℝ) : ‖ψ u‖ ≤ K := (hK₀ u).trans ((le_max_left ..).trans (le_max_right ..))
  have hdψK (u : ℝ) : ‖deriv ψ u‖ ≤ K :=
    (hK₁ u).trans ((le_max_right ..).trans (le_max_right ..))
  let p := 1 + β' / 2
  let q := 1 + β / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpq : p ≤ q := by dsimp [p, q]; linarith
  let B := (K + 16 * K) * (16 : ℝ) ^ (q - p)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * B, by positivity, ?_⟩
  intro T j f hT hT₁ hf
  let M := (2 : ℝ) ^ j
  let L := M ^ 2
  let A := M ^ (-η)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := pow_pos hM _
  have hA : 0 < A := Real.rpow_pos_of_pos hM _
  let g := schauderWeightedField η f
  let k (t : ℝ) (x : Torus2) := ψ (L * t) • g t x
  let W := timeRegLrENorm T (β / 2) r g
  have hcut : (fun t x => dyadicCutoffN χ M t • f t x) = A • k := by
    funext t x
    change χ (L * t) • f t x = A • ((χ (L * t) * (L * t) ^ (η / 2)) •
      (t ^ (-η / 2) • f t x))
    by_cases ht : 0 < t
    · have hAL : A * L ^ (η / 2) = 1 := by
        dsimp [A, L]
        rw [← Real.rpow_natCast_mul hM.le, ← Real.rpow_add hM]
        rw [show -η + (2 : ℕ) * (η / 2) = 0 by push_cast; ring, Real.rpow_zero]
      have htη : t ^ (η / 2) * t ^ (-η / 2) = 1 := by
        rw [← Real.rpow_add ht, show η / 2 + -η / 2 = 0 by ring, Real.rpow_zero]
      simp only [smul_smul]
      congr 1
      rw [Real.mul_rpow hL.le ht.le]
      calc
        χ (L * t) = χ (L * t) * ((A * L ^ (η / 2)) * (t ^ (η / 2) * t ^ (-η / 2))) := by
          rw [hAL, htη, one_mul, mul_one]
        _ = _ := by ring
    · have hz : χ (L * t) = 0 := hχ0 (fun hn => by
        have := mul_nonpos_of_nonneg_of_nonpos hL.le (le_of_not_gt ht)
        linarith [hn.1])
      simp [hz]
  have hscale : A * (2 * B * L ^ (p - q)) = 2 * B * M ^ (β' - β - η) := by
    dsimp [A, L]
    rw [← Real.rpow_natCast_mul hM.le]
    have heq : M ^ (-η) * M ^ ((2 : ℕ) * (p - q)) = M ^ (β' - β - η) := by
      rw [← Real.rpow_add hM]
      congr 1
      dsimp [p, q]
      ring
    rw [← heq]
    ring
  change timeRegLrENorm T (β' / 2) r (fun t x => dyadicCutoffN χ M t • f t x) ≤
    ENNReal.ofReal (2 * B * M ^ (β' - β - η)) * W
  rw [hcut, timeRegLrENorm_smul, ← ofReal_norm, Real.norm_of_nonneg hA.le, ← hscale,
    ENNReal.ofReal_mul hA.le, mul_assoc]
  apply mul_le_mul' le_rfl
  by_cases hp₀ : β' = 0
  · have hq₀ : β = 0 := le_antisymm hβ (hp₀ ▸ hβ'β)
    have hC : K ≤ 2 * B * L ^ (p - q) := by
      simp [B, p, q, hp₀, hq₀]
      linarith [hK]
    simp only [hp₀, zero_div, timeRegLrENorm, lt_self_iff_false, ite_false, ite_true]
    refine iSup₂_le fun t ht => ?_
    change eLpNorm (ψ (L * t) • g t) r volume ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((hψK _).trans hC)) ?_
    simp only [W, hq₀, zero_div, timeRegLrENorm, lt_self_iff_false, ite_false, ite_true]
    exact le_iSup₂ (f := fun t _ => eLpNorm (g t) r volume) t ht
  have hneg : β' / 2 < 0 := by
    have := hβ'β.trans hβ
    exact div_neg_of_neg_of_pos (lt_of_le_of_ne this hp₀) (by norm_num)
  have hg : Integrable (Function.uncurry g) (schauderCylinder T) := by
    apply hf.bdd_smul 1
    · exact ((Real.continuous_rpow_const (by linarith : 0 ≤ -η / 2)).comp
        continuous_fst).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc)] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
      exact Real.rpow_le_one hz.1.le (hz.2.trans hT₁) (by linarith)
  have hk : Integrable (Function.uncurry k) (schauderCylinder T) :=
    hg.bdd_smul K ((hψ.continuous.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => hψK (L * z.1))
  let F (t : ℝ) (x : Torus2) := ∫ u in (0 : ℝ)..t, k u x
  rw [timeRegLrENorm, ite_eq_left hneg, ite_eq_left ⟨hk.aestronglyMeasurable, hk.prod_left_ae⟩]
  change timeHolderLrENorm T p r F ≤ _
  have hW : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s T,
      eLpNorm (fun x => ∫ u in s..t, g u x) r volume ≤ ENNReal.ofReal ((t - s) ^ q) * W := by
    intro s hs t ht
    by_cases hb : β = 0
    · have hW₀ : W = ⨆ u ∈ Icc (0 : ℝ) T, eLpNorm (g u) r volume := by
        simp [W, hb, timeRegLrENorm]
      simpa only [q, hb, zero_div, add_zero, Real.rpow_one] using
        eLpNorm_intervalIntegral_le_of_slice_bound hr hg.aestronglyMeasurable hs.1 ht.1 ht.2
          (fun u hu => hW₀ ▸ le_iSup₂ (f := fun u _ => eLpNorm (g u) r volume) u
            ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩)
    rcases ht.1.eq_or_lt with rfl | hst
    · simp [intervalIntegral.integral_same]
    have hb' : β / 2 < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne hβ hb) (by norm_num)
    let G (t : ℝ) (x : Torus2) := ∫ u in (0 : ℝ)..t, g u x
    have hW₁ : W = timeHolderLrENorm T q r G := by
      change timeRegLrENorm T (β / 2) r g = _
      rw [timeRegLrENorm, ite_eq_left hb', ite_eq_left ⟨hg.aestronglyMeasurable, hg.prod_left_ae⟩]
    rw [← eLpNorm_congr_ae (cutoff_primitive_sub_ae hg hs.1 hst.le ht.2),
      mul_comm (ENNReal.ofReal ((t - s) ^ q)) W]
    change eLpNorm (G t - G s) r volume ≤ _
    have hd : 0 < ENNReal.ofReal ((t - s) ^ q) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) q)
    apply (ENNReal.div_le_iff_le_mul (Or.inl hd.ne') (Or.inl ENNReal.ofReal_ne_top)).mp
    calc
      _ ≤ ⨆ v ∈ Ioc s T, eLpNorm (G v - G s) r volume / ENNReal.ofReal ((v - s) ^ q) :=
        le_iSup₂ (f := fun v _ => eLpNorm (G v - G s) r volume /
          ENNReal.ofReal ((v - s) ^ q)) t ⟨hst, ht.2⟩
      _ ≤ _ := hW₁.symm ▸ (le_iSup₂ (f := fun u _ => ⨆ v ∈ Ioc u T,
        eLpNorm (G v - G u) r volume / ENNReal.ofReal ((v - u) ^ q)) s hs).trans le_add_self
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Icc s T) :
      eLpNorm (F t - F s) r volume ≤
        ENNReal.ofReal ((t - s) ^ p) * (ENNReal.ofReal (B * L ^ (p - q)) * W) := by
    have heq : F t - F s =ᵐ[volume] (fun x => ∫ u in s..t, k u x) :=
      cutoff_primitive_sub_ae hk hs.1 ht.1 ht.2
    rw [eLpNorm_congr_ae heq]
    refine (cutoff_primitive_increment_le hr hL (zero_le_one.trans hK) (hp.le.trans hpq) hψ
      hψK hdψK (fun u hu => by simp [ψ, hχ0 (fun hn => hu.not_ge hn.2)]) hg hW hs ht).trans ?_
    have hd : 0 ≤ t - s := sub_nonneg.mpr ht.1
    have he : 0 ≤ min (t - s) (16 / L) := le_min hd (by positivity)
    have hpow : (min (t - s) (16 / L)) ^ q ≤ (t - s) ^ p * (16 / L) ^ (q - p) := by
      conv_lhs => rw [show q = p + (q - p) by ring]
      rw [Real.rpow_add_of_nonneg he hp.le (sub_nonneg.mpr hpq)]
      exact mul_le_mul (Real.rpow_le_rpow he (min_le_left ..) hp.le)
        (Real.rpow_le_rpow he (min_le_right ..) (sub_nonneg.mpr hpq))
        (by positivity) (by positivity)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc
      _ ≤ (K + 16 * K) * ((t - s) ^ p * (16 / L) ^ (q - p)) := by gcongr
      _ = _ := by
        rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 16) hL.le,
          show p - q = -(q - p) by ring, Real.rpow_neg hL.le, div_eq_mul_inv]
        dsimp [B]
        ring
  have hzero : F 0 = 0 := by funext x; simp [F]
  unfold timeHolderLrENorm
  calc
    _ ≤ (ENNReal.ofReal (B * L ^ (p - q)) * W) + (ENNReal.ofReal (B * L ^ (p - q)) * W) := by
      refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
      · have h := hF 0 ⟨le_rfl, hT.le⟩ t ht
        rw [hzero, sub_zero, sub_zero] at h
        refine h.trans ?_
        have hle := Real.rpow_le_one ht.1 (ht.2.trans hT₁) hp.le
        simpa only [ENNReal.ofReal_one, one_mul] using
          mul_le_mul' (ENNReal.ofReal_le_ofReal hle) (le_rfl :
            ENNReal.ofReal (B * L ^ (p - q)) * W ≤ _)
      · have hd : 0 < ENNReal.ofReal ((t - s) ^ p) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) p)
        apply (ENNReal.div_le_iff_le_mul (Or.inl hd.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
        rw [mul_comm _ (ENNReal.ofReal ((t - s) ^ p))]
        exact hF s hs t (Ioc_subset_Icc_self ht)
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end WeightedInputCutoff

section SchauderPrimitiveParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem schauder_integrableOn_apply_of_compact {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {K S : Set X} (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K)
    {A : X → E →L[ℝ] E} (hA : ContinuousOn A K) {F : X → E} (hF : IntegrableOn F S μ) :
    IntegrableOn (fun x => A x (F x)) S μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hA.norm
  have hAm : AEStronglyMeasurable A (μ.restrict S) :=
    hA.aestronglyMeasurable_of_subset_isCompact hK hS hSK
  refine (hF.norm.const_mul C).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hAm hF.1) ?_
  filter_upwards [ae_restrict_mem hS (μ := μ)] with x hx
  exact ((A x).le_opNorm (F x)).trans
    (mul_le_mul_of_nonneg_right (hC ⟨x, hSK hx, rfl⟩) (norm_nonneg _))

private theorem schauder_slice_primitive_parts {l b : ℝ} (hlb : l ≤ b)
    {F : ℝ → E} (hF : IntegrableOn F (Ioc l b)) {K K' : ℝ → E →L[ℝ] E}
    (hK' : ContinuousOn K' (Icc l b)) (hD : ∀ u ∈ Icc l b, HasDerivAt K (K' u) u)
    (hKb : K b = 0) (c : E) :
    (∫ u in Ioc l b, K u (F u)) =
      -(K l c) - ∫ u in Ioc l b, K' u ((∫ v in l..u, F v) + c) := by
  -- After swapping the triangle, the inner integral is a kernel increment.
  let H : ℝ × ℝ → E := {p | p.2 ≤ p.1}.indicator (fun p => K' p.1 (F p.2))
  have hH : Integrable H ((volume.restrict (Ioc l b)).prod (volume.restrict (Ioc l b))) := by
    apply Integrable.indicator _ (measurableSet_le measurable_snd measurable_fst)
    rw [Measure.prod_restrict]
    apply schauder_integrableOn_apply_of_compact (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Ioc.prod measurableSet_Ioc) (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    · exact hK'.comp continuous_fst.continuousOn fun _ hp => hp.1
    · rw [IntegrableOn, ← Measure.prod_restrict]
      exact hF.comp_snd (volume.restrict (Ioc l b))
  have hFTC {v : ℝ} (hv : v ∈ Icc l b) : (∫ u in Ioc v b, K' u) = K b - K v := by
    rw [← intervalIntegral.integral_of_le hv.2]
    have hsub : Icc v b ⊆ Icc l b := Icc_subset_Icc_left hv.1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hv.2]
      exact fun u hu => hD u (hsub hu)
    · exact (hK'.mono hsub).intervalIntegrable_of_Icc hv.2
  have hleft (u : ℝ) (hu : u ∈ Ioc l b) :
      (∫ v in Ioc l b, H (u, v)) = K' u (∫ v in l..u, F v) := by
    change (∫ v in Ioc l b, (Iic u).indicator (fun v => K' u (F v)) v) = _
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hu.2,
      intervalIntegral.integral_of_le hu.1.le]
    exact (K' u).integral_comp_comm (hF.mono_set (Ioc_subset_Ioc_right hu.2))
  have hright (v : ℝ) (hv : v ∈ Ioc l b) :
      (∫ u in Ioc l b, H (u, v)) = -(K v (F v)) := by
    have hset : Ioc l b ∩ Ici v = Icc v b := by
      ext u
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hv.1.trans_le h.1, h.2⟩, h.1⟩⟩
    change (∫ u in Ioc l b, (Ici v).indicator (fun u => K' u (F v)) u) = _
    have hInt : IntegrableOn K' (Ioc v b) :=
      (hK'.mono (Icc_subset_Icc_left hv.1.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← ContinuousLinearMap.integral_apply hInt, hFTC (Ioc_subset_Icc_self hv), hKb]
    simp
  have htriangle : (∫ u in Ioc l b, K' u (∫ v in l..u, F v)) =
      -(∫ v in Ioc l b, K v (F v)) := by
    calc
      _ = ∫ u in Ioc l b, ∫ v in Ioc l b, H (u, v) :=
        (setIntegral_congr_fun measurableSet_Ioc hleft).symm
      _ = ∫ v in Ioc l b, ∫ u in Ioc l b, H (u, v) := integral_integral_swap hH
      _ = ∫ v in Ioc l b, -(K v (F v)) := setIntegral_congr_fun measurableSet_Ioc hright
      _ = _ := integral_neg _
  have hInt₁ : IntegrableOn (fun u => K' u (∫ v in l..u, F v)) (Ioc l b) :=
    hH.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioc).mono hleft)
  have hInt₂ : IntegrableOn (fun u => K' u c) (Ioc l b) :=
    (hK'.clm_apply continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconstant : (∫ u in Ioc l b, K' u c) = -(K l c) := by
    have hInt : IntegrableOn K' (Ioc l b) := hK'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ContinuousLinearMap.integral_apply hInt, hFTC ⟨le_rfl, hlb⟩, hKb]
    simp
  simp only [map_add]
  rw [integral_add hInt₁ hInt₂, htriangle, hconstant]
  abel

/-- TeX L8557–8577. On truncated source intervals expand the primitive increment
using intervalIntegral.integral_add_adjacent_intervals. Apply Fubini to the time
triangle, then pass to the lower face using the integrated boundary limit. -/
theorem schauderIntegral_primitive_parts {T t a : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (ha : a ∈ Icc (0 : ℝ) T) {f : ℝ → Torus2 → E}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T))
    (G G' : ℝ → Torus2 → E →L[ℝ] E)
    (hG : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) t ×ˢ univ))
    (hG' : ContinuousOn (Function.uncurry G') (Ioo (0 : ℝ) t ×ˢ univ))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y,
      HasDerivAt (fun u => G u y) (G' s y) s)
    (hupper : ∃ b ∈ Ioo (0 : ℝ) t, ∀ s ∈ Ico b t, ∀ y, G s y = 0)
    (hleft : IntegrableOn (fun s => ∫ y, G s y (f s y)) (Ioo (0 : ℝ) t))
    (hright : IntegrableOn (fun z : ℝ × Torus2 =>
      G' z.1 z.2 (schauderPrimitive f z.1 z.2 - schauderPrimitive f a z.2))
      (Ioo (0 : ℝ) t ×ˢ univ))
    (hboundary : Tendsto (fun s => ∫ y, G s y (schauderPrimitive f s y - schauderPrimitive f a y))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∫ s in Ioo (0 : ℝ) t, ∫ y, G s y (f s y)) =
      -(∫ z in Ioo (0 : ℝ) t ×ˢ univ,
        G' z.1 z.2 (schauderPrimitive f z.1 z.2 - schauderPrimitive f a z.2)) := by
  obtain ⟨b, hb, hzero⟩ := hupper
  let P (s : ℝ) (y : Torus2) := schauderPrimitive f s y - schauderPrimitive f a y
  let W (s : ℝ) (y : Torus2) := G s y (f s y)
  let V (s : ℝ) (y : Torus2) := G' s y (P s y)
  let L (s : ℝ) := ∫ y, W s y
  let R (s : ℝ) := ∫ y, V s y
  let B (s : ℝ) := ∫ y, G s y (P s y)
  have hrestrict (S : Set ℝ) :
      (volume.restrict S).prod (volume : Measure Torus2) = volume.restrict (S ×ˢ univ) := by
    exact Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Torus2)) S
  have hVi : Integrable (Function.uncurry V)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
    rwa [hrestrict]
  have hRi : IntegrableOn R (Ioo (0 : ℝ) t) := hVi.integral_prod_left
  have hPint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
      Integrable (fun y => schauderPrimitive f s y) volume := by
    have hsInt := hf.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) le_rfl)
    simpa only [schauderPrimitive, intervalIntegral.integral_of_le hs.1] using!
      hsInt.integral_prod_right
  -- Apply the time identity on almost every spatial slice, then integrate in space.
  have htruncated (l : ℝ) (hl : l ∈ Ioo 0 b) :
      (∫ s in Ioc l b, L s) = -(B l) - ∫ s in Ioc l b, R s := by
    have hslab : Icc l b ⊆ Ioo 0 t := fun _ hs => ⟨hl.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hWl : Integrable (Function.uncurry W) ((volume.restrict (Ioc l b)).prod volume) := by
      rw [hrestrict]
      apply schauder_integrableOn_apply_of_compact (isCompact_Icc.prod isCompact_univ)
        (measurableSet_Ioc.prod MeasurableSet.univ) (prod_mono Ioc_subset_Icc_self Subset.rfl)
        (hG.mono (prod_mono hslab Subset.rfl))
      rw [IntegrableOn, ← hrestrict]
      exact hf.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc hl.1.le (hb.2.le.trans htT)) le_rfl) le_rfl)
    have hVl : Integrable (Function.uncurry V) ((volume.restrict (Ioc l b)).prod volume) :=
      hVi.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans hslab) le_rfl) le_rfl)
    have hGslice : Continuous (G l) := by
      rw [← continuousOn_univ]
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hy => ⟨hslab ⟨le_rfl, hl.2.le⟩, hy⟩)
    have hPl : l ∈ Icc 0 T := ⟨hl.1.le, hl.2.le.trans (hb.2.le.trans htT)⟩
    have hBl : Integrable (fun y => G l y (P l y)) volume := by
      simpa only [IntegrableOn, Measure.restrict_univ] using!
        schauder_integrableOn_apply_of_compact isCompact_univ MeasurableSet.univ Subset.rfl
          hGslice.continuousOn (F := P l)
          (integrableOn_univ.mpr ((hPint hPl).sub (hPint ha)))
    have hslices : ∀ᵐ y ∂(volume : Measure Torus2),
        (∫ s in Ioc l b, W s y) = -(G l y (P l y)) - ∫ s in Ioc l b, V s y := by
      filter_upwards [hf.prod_left_ae] with y hy
      have hT₀ : 0 ≤ T := ht.le.trans htT
      have hI : IntervalIntegrable (fun s => f s y) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mpr hy
      have hlocal {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
          IntervalIntegrable (fun s => f s y) volume u v := by
        apply hI.mono_set
        rw [uIcc_of_le huv, uIcc_of_le hT₀]
        exact Icc_subset_Icc hu hv
      have hG'local : ContinuousOn (fun s => G' s y) (Icc l b) :=
        hG'.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hs => ⟨hslab hs, mem_univ y⟩)
      have hfSlice := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.2.le).mp
        (hlocal hl.1.le hl.2.le (hb.2.le.trans htT))
      have hFTC := schauder_slice_primitive_parts hl.2.le hfSlice
        hG'local (fun s hs => hderiv s (hslab hs) y) (hzero b ⟨le_rfl, hb.2⟩ y) (P l y)
      convert hFTC using 1
      apply sub_right_inj.mpr
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      change G' s y (P s y) = G' s y ((∫ u in l..s, f u y) + P l y)
      congr 1
      have hI₁ := hlocal le_rfl hl.1.le hPl.2
      have hI₂ := hlocal hl.1.le hs.1.le (hs.2.trans (hb.2.le.trans htT))
      dsimp only [P, schauderPrimitive]
      rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
      abel
    change (∫ s in Ioc l b, ∫ y, W s y) = -(∫ y, G l y (P l y)) -
      ∫ s in Ioc l b, ∫ y, V s y
    rw [integral_integral_swap hWl, integral_integral_swap hVl, integral_congr_ae hslices]
    have hVint : Integrable (fun y => ∫ s in Ioc l b, V s y) volume := hVl.integral_prod_right
    have hBneg : Integrable (fun y => -(G l y (P l y))) volume := hBl.neg
    exact (integral_sub hBneg hVint).trans (by rw [integral_neg])
  -- Both integrands vanish beyond the upper cutoff, and the lower cutoff tends to zero.
  have hs₀ : Ioc 0 b ⊆ Ioo 0 t := fun _ hs => ⟨hs.1, hs.2.trans_lt hb.2⟩
  have hLfull : (∫ s in Ioo 0 t, L s) = ∫ s in Ioc 0 b, L s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs₀
    intro s hs
    have hbs : b < s := lt_of_not_ge fun hle => hs.2 ⟨hs.1.1, hle⟩
    have h : ∀ y, W s y = 0 := fun y => by
      simp [W, hzero s ⟨hbs.le, hs.1.2⟩ y]
    simp [L, h]
  have hRfull : (∫ s in Ioo 0 t, R s) = ∫ s in Ioc 0 b, R s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs₀
    intro s hs
    have hbs : b < s := lt_of_not_ge fun hle => hs.2 ⟨hs.1.1, hle⟩
    have h (y : Torus2) : V s y = 0 := by
      have hnear : ∀ᶠ u in 𝓝 s, u ∈ Ioo b t := Ioo_mem_nhds hbs hs.1.2
      have hz : (fun u => G u y) =ᶠ[𝓝 s] (fun _ => (0 : E →L[ℝ] E)) :=
        hnear.mono fun u hu => hzero u ⟨hu.1.le, hu.2⟩ y
      have hd := (hasDerivAt_const s (0 : E →L[ℝ] E)).congr_of_eventuallyEq hz
      simp [V, (hderiv s hs.1 y).unique hd]
    simp [R, h]
  have hlim {F : ℝ → E} (hF : IntegrableOn F (Ioo 0 t)) :
      Tendsto (fun l => ∫ s in Ioc l b, F s) (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioc 0 b, F s)) := by
    have hcover : AECover (volume.restrict (Ioc 0 b)) (𝓝[>] (0 : ℝ)) (fun l => Ioc l b) :=
      aecover_Ioc_of_Ioc (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    have h := hcover.integral_tendsto_of_countably_generated (hF.mono_set hs₀)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with l hl
    rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hl.le)]
  have hEq : (fun l => ∫ s in Ioc l b, L s) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun l => -(B l) - ∫ s in Ioc l b, R s) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (gt_mem_nhds hb.1).filter_mono nhdsWithin_le_nhds] with l hlo hhi
    exact htruncated l ⟨hlo, hhi⟩
  have hlimB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := hboundary
  have hlimit := tendsto_nhds_unique_of_eventuallyEq (hlim hleft)
    (hlimB.neg.sub (hlim hRi)) hEq
  calc
    (∫ s in Ioo (0 : ℝ) t, L s) = ∫ s in Ioc 0 b, L s := hLfull
    _ = -(∫ s in Ioc 0 b, R s) := by simpa only [neg_zero, zero_sub] using hlimit
    _ = -(∫ s in Ioo (0 : ℝ) t, R s) := congrArg Neg.neg hRfull.symm
    _ = -(∫ z in Ioo (0 : ℝ) t ×ˢ univ, Function.uncurry V z) := by
      rw [← hrestrict]
      exact congrArg Neg.neg (integral_prod _ hVi).symm

end SchauderPrimitiveParts

section WeightedTemporalProduct

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L10254–10261 and L9150–9156. Apply the temporal product estimate
to a weighted low word and the bounded high field. Extend the low field by zero at time zero. -/
theorem timeRegLrENorm_weighted_bilinear_le
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {ϰ a b β η c : ℝ} (ha : a ∈ Icc (-1 : ℝ) (-kappaOf ϰ))
    (ha₀ : a < 0) (hb : 0 < b) (hb₂ : b ≤ 2) (hab : 0 < a + b)
    (hr : 1 ≤ rOf ϰ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 8 →
      ∀ {T M N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {W g : ℝ → Torus2 → Y},
        0 < T → T ≤ 1 → 1 ≤ M → 0 < N →
        (∀ t ∈ Ioc (0 : ℝ) T, t < c / M ^ 2 → W t = 0) →
        solBlockNorm (yAct S) B T β η M W < ⊤ →
        modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g < ⊤ →
        timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
            (schauderWeightedField η fun t x =>
              Q (spaceTimeDerivativeWord (yAct S) B T W w t x) (g t x)) ≤
          ENNReal.ofReal
              (C * M ^ (-β + b + (parabolicOrder w : ℝ)) * N ^ (a + kappaOf ϰ)) *
            modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g *
            solBlockNorm (yAct S) B T β η M W := by
  let r := ENNReal.ofReal (rOf ϰ)
  have hr' : 1 ≤ r := by
    simpa [r] using ENNReal.ofReal_le_ofReal hr
  have haNeg : a / 2 < 0 := by linarith
  have hbPos : 0 < b / 2 := by linarith
  obtain ⟨C₁, hC₁, hProduct⟩ :=
    exists_timeRegLrENorm_bilinear_le_of_bounded Q.toContinuousBilinearMap
      (a := a / 2) (b := b / 2)
      (by linarith [ha.1]) haNeg hbPos (by linarith) (by linarith) hr'
  obtain ⟨C₂, hC₂, hHolder⟩ :=
    exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm (𝔤 := 𝔤) (E := Y)
      (α := β) (η := η) hb.le hb₂ hc
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro w hw T M N B W g hT hT₁ hM hN hSupport hWfin hgfin
  let Z := solBlockNorm (yAct S) B T β η M W
  let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
  let L : ℝ := M ^ (-β + b + (parabolicOrder w : ℝ))
  let H : ℝ := N ^ (a + kappaOf ϰ)
  have hL : 0 ≤ L := Real.rpow_nonneg (zero_le_one.trans hM) _
  have hCut : 0 < c / M ^ 2 := div_pos hc (pow_pos (zero_lt_one.trans_le hM) _)
  -- The Hölder norm includes the slice at zero.
  let W₀ (t : ℝ) : Torus2 → Y := if t = 0 then 0 else W t
  have hExtend : ∀ t ∈ Ioc (0 : ℝ) T, W₀ t = W t :=
    fun _ ht => ite_eq_right ht.1.ne'
  have hSupport₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : t < c / M ^ 2) : W₀ t = 0 := by
    rcases ht.1.eq_or_lt with he | htPos
    · simp [W₀, ← he]
    · exact (hExtend t ⟨htPos, ht.2⟩).trans (hSupport t ⟨htPos, ht.2⟩ h)
  let f := schauderWeightedField η (spaceTimeDerivativeWord (yAct S) B T W₀ w)
  have hWord := spaceTimeDerivativeWord_congr_Ioc (act := yAct S) (B := B) hExtend w
  have hNorm := solBlockNorm_congr_Ioc (act := yAct S) (B := B) β η M hExtend
  have hClass := isParabolicC10On_of_solBlockNorm_ne_top (hNorm.trans_ne hWfin.ne)
  have hWeight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2))
      (Ioc (0 : ℝ) T ×ˢ univ) :=
    continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  have hPositive : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ) :=
    hWeight.smul (hClass w (hw.trans (by decide))).1
  have hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) := by
    intro z hz
    rcases hz.1.1.eq_or_lt with hz₀ | hzPos
    · have hNear : {p : ℝ × Torus2 | p.1 < c / M ^ 2} ∈ 𝓝 z :=
        continuous_fst.continuousAt (Iio_mem_nhds (hz₀ ▸ hCut))
      refine (continuousWithinAt_const (b := (0 : Y))).congr_of_eventuallyEq_of_mem ?_ hz
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear] with p hp hpCut
      have hZero := spaceTimeDerivativeWord_eq_zero_of_forall_Icc
        (act := yAct S) (B := B) hSupport₀ w p.1 hp.1 hpCut
      simp [f, Function.uncurry, schauderWeightedField, hZero]
    · have hNear : {p : ℝ × Torus2 | 0 < p.1} ∈ 𝓝 z :=
        continuous_fst.continuousAt (Ioi_mem_nhds hzPos)
      apply (hPositive z ⟨⟨hzPos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear] with p hp hpPos
      exact ⟨⟨hpPos, hp.1.2⟩, hp.2⟩
  have hLow : timeRegLrENorm T (b / 2) ⊤ f ≤ ENNReal.ofReal (C₂ * L) * Z := by
    have h := hHolder w hw (yAct S) B T M W₀ hM hSupport₀
    rw [hNorm] at h
    rw [timeRegLrENorm, ite_eq_right hbPos.not_gt, ite_eq_right hbPos.ne']
    exact h
  -- The zeroth word supplies the uniform bound required by the product estimate.
  have hBase : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 N g ≤ X := le_self_add
  have hg : ContinuousOn (Function.uncurry g) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (isParabolicC10On_of_solBlockNorm_ne_top (hBase.trans_lt hgfin).ne [] (by decide)).1
  let G := ⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x, ‖g t x‖ₑ
  have hSup : ENNReal.ofReal (N ^ (-kappaOf ϰ)) * G ≤ X := by
    apply le_trans _ hBase
    simpa [G, weightedWordSup, spaceTimeDerivativeWord] using
      (weightedWordSup_le_solBlockNorm (act := yAct S) (B := B) (-kappaOf ϰ) 0 N g 0
        (w := []) ((mem_spaceTimeWords_iff _ _).2 rfl))
  have hG : G ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hN _))] at hSup
    exact hgfin.not_ge hSup
  have hBound : ∃ U : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖g t x‖ ≤ U := by
    refine ⟨G.toReal, fun t ht x => ?_⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hG, ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y => ‖g t y‖ₑ) x))
  have hHigh : timeRegLrENorm T (a / 2) r g ≤ ENNReal.ofReal H * X := by
    simpa [r, H, X, spaceTimeDerivativeWord] using
      (timeRegWord_le_modSolBlockNorm (yAct S) B hN ha g 0 [] ((mem_spaceTimeWords_iff _ _).2 rfl))
  let P (t : ℝ) (x : Torus2) := Q.toContinuousBilinearMap (f t x) (g t x)
  rw [timeRegLrENorm_congr_of_neg r (g := P) haNeg]
  · calc
      _ ≤ ENNReal.ofReal C₁ * timeRegLrENorm T (b / 2) ⊤ f *
          timeRegLrENorm T (a / 2) r g :=
        hProduct hT hT₁ hf hg hBound
          (hHigh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgfin))
          (hLow.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWfin))
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * L) * Z) * (ENNReal.ofReal H * X) :=
        mul_le_mul' (mul_le_mul_right hLow _) hHigh
      _ = ENNReal.ofReal (C₁ * C₂ * L * H) * X * Z := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₁.le hC₂.le) hL),
          ENNReal.ofReal_mul (mul_nonneg hC₁.le hC₂.le),
          ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hC₂.le]
        ac_rfl
  · intro t ht
    funext x
    simp [P, f, schauderWeightedField, hWord t ht, LinearMap.toContinuousBilinearMap_apply,
      map_smul]

end WeightedTemporalProduct

end Proofs

end YangMillsGlobal

end
