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

import Mathlib.Analysis.Calculus.TangentCone.Real
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-! # Shorter horizons and Duhamel support

Internal helpers for issue #105, from `Yang-Mills_Global.tex` rev `54eeb35`,
L7887–7902, L8247–8355, and L10202–10214.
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

/-- B6. Select a horizon comparable to the evaluation time with the original scales admissible.
Proof note: PASS. True with `T = min T (max 1 (1/(32c)) * t)`: if `T = T` use the given floors;
else `T ≥ t ≥ 1/(16K²)` and `T ≥ t/(32c) ≥ 1/(32M²)`, so `(32T)^(-1/2) ≤ 2^j, 2^l ≤ 2^k`
(`csSup_le`, set nonempty as `T ≤ 1/128`). `hMN` follows in e2 from `2^l ≤ (2^k)^(1-θ)`.
Useful only after the e2 endpoint (BLOCKED on weighted Schauder). -/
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

/-- B6. The other initial vanishing case follows from the input support.
Proof note: PASS. `dyadicDuhamel_congr_Ioo` (`HorizonRestriction.lean:322`) with `Ψ` := 0 and
`map_zero`; `s < t ≤ a`, `s ≤ T`. Input shape matches `Frozen/Section8/TrichotomyTwo.lean`
(`Q (W s y) (covD … (g s) y)`, support `t < c/(2^l)^2 → W t = 0`). ~10 lines. -/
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

/-- B6. Preserve the rough initial datum on a shorter positive horizon.
Proof note: PASS. Unfold `IsYMFlowFrom`; restrict with the two-line proofs of
`isYMFlowOn_mono_chart`/`isContNegHolderOn_mono_chart` (`YMFlow/Gauge/ChartUniqueness.lean:40,53`)
or import that module. No duplicate on any ref. -/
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

end YangMillsGlobal

end
