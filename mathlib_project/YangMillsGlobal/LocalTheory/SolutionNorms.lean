/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.LocalTheory.SchauderInterfaces
public import YangMillsGlobal.LocalTheory.WeightedSpaces

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.Real.Lemmas
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Finite norm algebra of the solution norms

Internal helpers for issue #105 (Wave 4, block B), from `Yang-Mills_Global.tex` §7.1
(L8247–8356): closure of the parabolic `C¹⁰` class (A1, ruling 17) under the linear operations,
linearity of the space-time words on the class, subadditivity and homogeneity of the block norms
(ruling 7: values in `ℝ≥0∞`, `⊤` off the class; homogeneity reads `‖c • φ‖ = ‖c‖ₑ ‖φ‖`),
monotonicity in `α` and `η`, blockwise characterisations of the supremum norms, linearity of the
dyadic Duhamel block, and the embeddings `𝔤² ↪ Y`, `V ↪ Y` (L8356). Only finite sums; countable
subadditivity, needed for the paraproduct `tsum`s of ruling 6, is block D.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Words

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

/-! ## Space-time words -/

/-- Internal (L2552–2556): the words of a field at the times `t ∈ (0, T]` depend only on the
field at those times. Induction on `w`: the letter `∂_t` by `derivWithin_congr` (equality on
`Ioc 0 T` from the induction hypothesis, and at `t`); a spatial letter by `congrArg (covD …)`
at the fixed time `t`. No class hypothesis: the statement is about the frozen values. -/
theorem spaceTimeDerivativeWord_congr_Ioc {φ ψ : ℝ → Torus2 → E}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, φ t = ψ t) (w : List (Option (Fin 2))) :
    ∀ t ∈ Ioc (0 : ℝ) T,
      spaceTimeDerivativeWord act B T φ w t = spaceTimeDerivativeWord act B T ψ w t := by
  induction w with
  | nil => exact h
  | cons a w ih =>
      intro t ht
      cases a with
      | none =>
          funext x
          exact derivWithin_congr (fun s hs => congrFun (ih s hs) x) (congrFun (ih t ht) x)
      | some i =>
          simp only [spaceTimeDerivativeWord, ih t ht]

/-- Internal (L2552–2556): every word of the zero field is zero, at every time. Induction on
`w`: `derivWithin_const`; `covD` of `0` is `deriv` of a constant (`deriv_const`) plus
`act _ 0 = 0` (`map_zero`). -/
theorem spaceTimeDerivativeWord_zero (w : List (Option (Fin 2))) :
    spaceTimeDerivativeWord act B T (0 : ℝ → Torus2 → E) w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      funext t x
      cases a <;> simp [spaceTimeDerivativeWord, ih, covD, torusPartial]

/-- Internal (L2552–2556): the words are homogeneous, at every time and for every field (no
class hypothesis: real scalars). Induction on `w`: `derivWithin_const_smul_field` for `∂_t`,
`deriv_const_smul_field` for `torusPartial` and `map_smul` for `act (B t x i)` in `covD`; both
lemmas need no differentiability. -/
theorem spaceTimeDerivativeWord_smul (c : ℝ) (φ : ℝ → Torus2 → E) (w : List (Option (Fin 2))) :
    spaceTimeDerivativeWord act B T (c • φ) w = c • spaceTimeDerivativeWord act B T φ w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      funext t x
      cases a with
      | none =>
          simp only [spaceTimeDerivativeWord, ih, Pi.smul_apply,
            derivWithin_fun_const_smul_field]
      | some i =>
          simp only [spaceTimeDerivativeWord, ih, covD, torusPartial, Pi.smul_apply,
            deriv_fun_const_smul_field, map_smul, smul_add]

/-- Internal (L2552–2556): `spaceTimeDerivativeWord_smul` with `c = -1` (`neg_one_smul`). -/
theorem spaceTimeDerivativeWord_neg (φ : ℝ → Torus2 → E) (w : List (Option (Fin 2))) :
    spaceTimeDerivativeWord act B T (-φ) w = -spaceTimeDerivativeWord act B T φ w := by
  simpa only [neg_one_smul] using spaceTimeDerivativeWord_smul (act := act) (B := B)
    (T := T) (-1) φ w

/-- Internal (L2552–2556, A1): on the parabolic `C¹⁰` class the words of order `≤ 10` are
additive at the times `t ∈ (0, T]`. Induction on `w` (for all `t ∈ Ioc 0 T` at once): for
`none :: w` (so `order w ≤ 8`) rewrite the inner word on `Ioc 0 T` (`derivWithin_congr`) and use
`derivWithin_add` with the second conjunct of the class for `φ` and `ψ`; for `some i :: w`
(`order w ≤ 9`) use `deriv_add` in `torusPartial` with the third conjunct and `map_add` for
`act`. The class is needed: for `φ = f + λ s`, `ψ = -f` with `f` nowhere differentiable in `s`,
`∂_t` of each is the `derivWithin` junk `0` but `∂_t (φ + ψ) = λ`; and off `(0, T]` (notably at
the non-member endpoint `t = 0`) the identity fails even on the class. -/
theorem spaceTimeDerivativeWord_add {φ ψ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) (hψ : IsParabolicC10On act B T ψ)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    ∀ t ∈ Ioc (0 : ℝ) T, spaceTimeDerivativeWord act B T (φ + ψ) w t =
      spaceTimeDerivativeWord act B T φ w t + spaceTimeDerivativeWord act B T ψ w t := by
  induction w with
  | nil => intro t ht; rfl
  | cons a w ih =>
      intro t ht
      cases a with
      | none =>
          have h8 : parabolicOrder w ≤ 8 := by
            simp only [parabolicOrder_cons, Option.elim_none] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          funext x
          have hEq : EqOn (fun s => spaceTimeDerivativeWord act B T (φ + ψ) w s x)
              (fun s => spaceTimeDerivativeWord act B T φ w s x +
                spaceTimeDerivativeWord act B T ψ w s x) (Ioc 0 T) :=
            fun s hs => congrFun (ih h10 s hs) x
          simp only [spaceTimeDerivativeWord, Pi.add_apply]
          rw [derivWithin_congr hEq (hEq ht)]
          exact derivWithin_fun_add ((hφ w h10).2.1 h8 t ht x) ((hψ w h10).2.1 h8 t ht x)
      | some i =>
          have h9 : parabolicOrder w ≤ 9 := by
            simp only [parabolicOrder_cons, Option.elim_some] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          funext x
          simp only [spaceTimeDerivativeWord, ih h10 t ht, covD, torusPartial, Pi.add_apply,
            map_add, deriv_fun_add ((hφ w h10).2.2 h9 t ht x i) ((hψ w h10).2.2 h9 t ht x i)]
          abel

private theorem parabolicClass_smul {φ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) (c : ℝ) : IsParabolicC10On act B T (c • φ) := by
  intro w hw
  rw [spaceTimeDerivativeWord_smul]
  obtain ⟨hc, ht, hx⟩ := hφ w hw
  exact ⟨hc.const_smul c, fun h8 t ht' x => (ht h8 t ht' x).const_smul c,
    fun h9 t ht' x i => (hx h9 t ht' x i).const_smul c⟩

/-- Internal (L2552–2556): the difference version, from `spaceTimeDerivativeWord_add` applied to
`φ` and `-ψ` (`IsParabolicC10On.neg`, `spaceTimeDerivativeWord_neg`, `sub_eq_add_neg`). -/
theorem spaceTimeDerivativeWord_sub {φ ψ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) (hψ : IsParabolicC10On act B T ψ)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    ∀ t ∈ Ioc (0 : ℝ) T, spaceTimeDerivativeWord act B T (φ - ψ) w t =
      spaceTimeDerivativeWord act B T φ w t - spaceTimeDerivativeWord act B T ψ w t := by
  intro t ht
  have hneg : IsParabolicC10On act B T (-ψ) := by
    simpa only [neg_one_smul] using parabolicClass_smul hψ (-1)
  simpa only [sub_eq_add_neg, spaceTimeDerivativeWord_neg, Pi.neg_apply] using
    spaceTimeDerivativeWord_add hφ hneg hw t ht

/-! ## The parabolic `C¹⁰` class -/

/-- Internal (A1, ruling 17): the class depends only on the field at the times `t ∈ (0, T]`.
By `spaceTimeDerivativeWord_congr_Ioc`: `ContinuousOn.congr` on `Ioc 0 T ×ˢ univ`,
`DifferentiableWithinAt.congr` (equality on `Ioc 0 T` and at `t`), and for the spatial
conjunct the two functions of `τ` are equal at the fixed `t ∈ Ioc 0 T`. -/
theorem isParabolicC10On_congr_Ioc {φ ψ : ℝ → Torus2 → E}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, φ t = ψ t) :
    IsParabolicC10On act B T φ ↔ IsParabolicC10On act B T ψ := by
  have transfer {u v : ℝ → Torus2 → E} (huv : ∀ t ∈ Ioc (0 : ℝ) T, u t = v t)
      (hu : IsParabolicC10On act B T u) : IsParabolicC10On act B T v := by
    intro w hw
    have hWord := spaceTimeDerivativeWord_congr_Ioc (act := act) (B := B) huv w
    obtain ⟨hc, ht, hx⟩ := hu w hw
    refine ⟨hc.congr (fun z hz => congrFun (hWord z.1 hz.1).symm z.2), ?_, ?_⟩
    · intro h8 t ht' x
      exact (ht h8 t ht' x).congr
        (fun s hs => congrFun (hWord s hs).symm x) (congrFun (hWord t ht').symm x)
    · intro h9 t ht' x i
      rw [← hWord t ht']
      exact hx h9 t ht' x i
  exact ⟨transfer h, transfer (fun t ht => (h t ht).symm)⟩

/-- Internal (A1): the zero field is in the class (`spaceTimeDerivativeWord_zero`: every word is
the constant `0`, `continuousOn_const`, `differentiableWithinAt_const`,
`differentiableAt_const`). -/
theorem isParabolicC10On_zero : IsParabolicC10On act B T (0 : ℝ → Torus2 → E) := by
  intro w hw
  rw [spaceTimeDerivativeWord_zero]
  exact ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _,
    fun _ _ _ _ _ => differentiableAt_const _⟩

/-- Internal (A1): the class is closed under real scalar multiples. By
`spaceTimeDerivativeWord_smul` the words of `c • φ` are `c •` those of `φ`; then
`ContinuousOn.const_smul`, `DifferentiableWithinAt.const_smul`, `DifferentiableAt.const_smul`. -/
theorem IsParabolicC10On.smul {φ : ℝ → Torus2 → E} (hφ : IsParabolicC10On act B T φ) (c : ℝ) :
    IsParabolicC10On act B T (c • φ) := by
  exact parabolicClass_smul hφ c

/-- Internal (A1): `IsParabolicC10On.smul` with `c = -1` (`neg_one_smul`). -/
theorem IsParabolicC10On.neg {φ : ℝ → Torus2 → E} (hφ : IsParabolicC10On act B T φ) :
    IsParabolicC10On act B T (-φ) := by
  simpa only [neg_one_smul] using hφ.smul (-1)

/-- Internal (A1): the class is closed under addition. For a word of order `≤ 10`, the words of
`φ + ψ` agree on `(0, T]` with the sums (`spaceTimeDerivativeWord_add`), so each conjunct follows
from the sum of the conjuncts for `φ` and `ψ` (`ContinuousOn.add`, `DifferentiableWithinAt.add`,
`DifferentiableAt.add`) by `ContinuousOn.congr` / `DifferentiableWithinAt.congr` (equality on
`Ioc 0 T` and at `t ∈ Ioc 0 T`) / pointwise equality at the fixed `t`. -/
theorem IsParabolicC10On.add {φ ψ : ℝ → Torus2 → E} (hφ : IsParabolicC10On act B T φ)
    (hψ : IsParabolicC10On act B T ψ) : IsParabolicC10On act B T (φ + ψ) := by
  intro w hw
  have hWord := spaceTimeDerivativeWord_add hφ hψ hw
  obtain ⟨hcφ, htφ, hxφ⟩ := hφ w hw
  obtain ⟨hcψ, htψ, hxψ⟩ := hψ w hw
  refine ⟨(hcφ.add hcψ).congr (fun z hz => congrFun (hWord z.1 hz.1) z.2), ?_, ?_⟩
  · intro h8 t ht x
    exact ((htφ h8 t ht x).add (htψ h8 t ht x)).congr
      (fun s hs => congrFun (hWord s hs) x) (congrFun (hWord t ht) x)
  · intro h9 t ht x i
    rw [hWord t ht]
    exact (hxφ h9 t ht x i).add (hxψ h9 t ht x i)

/-- Internal (A1): `IsParabolicC10On.add` with `IsParabolicC10On.neg` (`sub_eq_add_neg`). -/
theorem IsParabolicC10On.sub {φ ψ : ℝ → Torus2 → E} (hφ : IsParabolicC10On act B T φ)
    (hψ : IsParabolicC10On act B T ψ) : IsParabolicC10On act B T (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Internal (A1; finite sums for block D and the paraproduct partial sums): the class is closed
under finite sums. `Finset.induction_on` with `isParabolicC10On_zero` and
`IsParabolicC10On.add` (`Finset.sum_insert`). -/
theorem IsParabolicC10On.finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → Torus2 → E}
    (hφ : ∀ i ∈ s, IsParabolicC10On act B T (φ i)) :
    IsParabolicC10On act B T (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (isParabolicC10On_zero (act := act) (B := B)
      (T := T))
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hφ i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hφ j (Finset.mem_insert_of_mem hj))

/-- Internal (L2552–2556; finite sums): on the class the words of order `≤ 10` of a finite sum are
the sums of the words at the times `t ∈ (0, T]`. `Finset.induction_on` with
`spaceTimeDerivativeWord_zero` (`Pi.zero_apply`), `spaceTimeDerivativeWord_add` (the partial sum
is in the class by `IsParabolicC10On.finset_sum`) and `Finset.sum_insert`; the hypotheses are
those of `spaceTimeDerivativeWord_add`, for every member. -/
theorem spaceTimeDerivativeWord_finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → Torus2 → E}
    (hφ : ∀ i ∈ s, IsParabolicC10On act B T (φ i)) {w : List (Option (Fin 2))}
    (hw : parabolicOrder w ≤ 10) :
    ∀ t ∈ Ioc (0 : ℝ) T, spaceTimeDerivativeWord act B T (∑ i ∈ s, φ i) w t =
      ∑ i ∈ s, spaceTimeDerivativeWord act B T (φ i) w t := by
  classical
  intro t ht
  induction s using Finset.induction_on with
  | empty => simp [spaceTimeDerivativeWord_zero]
  | insert i s hi ih =>
      have hs : ∀ j ∈ s, IsParabolicC10On act B T (φ j) :=
        fun j hj => hφ j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        spaceTimeDerivativeWord_add (hφ i (Finset.mem_insert_self i s))
          (IsParabolicC10On.finset_sum s hs) hw t ht, ih hs]

/-! ## One weighted word -/

/-- Internal (L8247–8253): `‖t^{−η/2} ∇^w (c φ)‖_∞ = |c| ‖t^{−η/2} ∇^w φ‖_∞` in `ℝ≥0∞`, for every
field and word (`spaceTimeDerivativeWord_smul`, `enorm_smul`, `mul_left_comm`,
`ENNReal.mul_iSup`). -/
theorem weightedWordSup_smul (η c : ℝ) (φ : ℝ → Torus2 → E) (w : List (Option (Fin 2))) :
    weightedWordSup act B T η (c • φ) w = ‖c‖ₑ * weightedWordSup act B T η φ w := by
  simp only [weightedWordSup, spaceTimeDerivativeWord_smul, Pi.smul_apply, enorm_smul,
    ENNReal.mul_iSup]
  simp only [mul_left_comm]

/-- Internal (L8247–8253): subadditivity of one weighted word on the class. For `t ∈ (0, T]` the
word of `φ + ψ` is the sum (`spaceTimeDerivativeWord_add`); then `enorm_add_le`, `mul_add` and
`iSup` of a sum `≤` sum of `iSup`s (`iSup₂_le`, `add_le_add`, `le_iSup₂`). The class and
`order w ≤ 10` are needed: `weightedWordSup` has no class guard, and without them the word of
`φ + ψ` is not the sum (see `spaceTimeDerivativeWord_add`). -/
theorem weightedWordSup_add_le (η : ℝ) {φ ψ : ℝ → Torus2 → E}
    (hφ : IsParabolicC10On act B T φ) (hψ : IsParabolicC10On act B T ψ)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    weightedWordSup act B T η (φ + ψ) w ≤
      weightedWordSup act B T η φ w + weightedWordSup act B T η ψ w := by
  unfold weightedWordSup
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [spaceTimeDerivativeWord_add hφ hψ hw t ht, Pi.add_apply]
  calc
    _ ≤ ENNReal.ofReal (t ^ (-η / 2)) *
        (‖spaceTimeDerivativeWord act B T φ w t x‖ₑ +
          ‖spaceTimeDerivativeWord act B T ψ w t x‖ₑ) :=
      mul_le_mul_right (enorm_add_le _ _) _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))
        (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))

/-! ## The block norm `S_M^{α,η}` -/

/-- Internal (L8247–8253): the block norm depends only on the field at the times `t ∈ (0, T]`
(`isParabolicC10On_congr_Ioc`, and `spaceTimeDerivativeWord_congr_Ioc` inside the suprema over
`t ∈ Ioc 0 T`). -/
theorem solBlockNorm_congr_Ioc (α η M : ℝ) {φ ψ : ℝ → Torus2 → E}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, φ t = ψ t) :
    solBlockNorm act B T α η M φ = solBlockNorm act B T α η M ψ := by
  have hClass := isParabolicC10On_congr_Ioc (act := act) (B := B) h
  have hWord : weightedWordSup act B T η φ = weightedWordSup act B T η ψ := by
    funext w
    unfold weightedWordSup
    exact iSup_congr fun t => iSup_congr fun ht => iSup_congr fun x => by
      rw [spaceTimeDerivativeWord_congr_Ioc h w t ht]
  by_cases hc : IsParabolicC10On act B T φ
  · simp only [solBlockNorm, ite_eq_left hc, ite_eq_left (hClass.mp hc),
      weightedSpaceTimeSup, hWord]
  · simp only [solBlockNorm, ite_eq_right hc, ite_eq_right (mt hClass.mpr hc)]

/-- Internal (L8247–8253, ruling 7): a finite block norm certifies the class (`by_contra`; off the
class `solBlockNorm` is `⊤` by `if_neg`). -/
theorem isParabolicC10On_of_solBlockNorm_ne_top {α η M : ℝ} {φ : ℝ → Torus2 → E}
    (h : solBlockNorm act B T α η M φ ≠ ⊤) : IsParabolicC10On act B T φ := by
  by_contra hc
  exact h (by simp [solBlockNorm, hc])

/-- Internal (L8247–8253): each weighted word of order `m ≤ 10`, with its weight `M^{α−m}`, is
bounded by the block norm, for every field. Off the class the right side is `⊤`; on it,
`List.single_le_sum` in `ℝ≥0∞` (`List.mem_map`), `mul_le_mul_left'` and `le_iSup` at `m`. -/
theorem weightedWordSup_le_solBlockNorm (α η M : ℝ) (φ : ℝ → Torus2 → E) (m : Fin 11)
    {w : List (Option (Fin 2))} (hw : w ∈ spaceTimeWords m) :
    ENNReal.ofReal (M ^ (α - (m : ℕ))) * weightedWordSup act B T η φ w ≤
      solBlockNorm act B T α η M φ := by
  by_cases hc : IsParabolicC10On act B T φ
  · rw [solBlockNorm, ite_eq_left hc]
    refine le_trans (mul_le_mul_right ?_ _) (le_iSup_of_le m le_rfl)
    unfold weightedSpaceTimeSup
    exact List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  · simp [solBlockNorm, hc]

/-- Internal (L8247–8253): on the class the block norm is bounded by any bound of its eleven
weighted terms (`if_pos`, `iSup_le`). The class is needed: off it the norm is `⊤`. -/
theorem solBlockNorm_le_of_forall {α η M : ℝ} {φ : ℝ → Torus2 → E} {C : ℝ≥0∞}
    (h : IsParabolicC10On act B T φ)
    (hC : ∀ m : Fin 11,
      ENNReal.ofReal (M ^ (α - (m : ℕ))) * weightedSpaceTimeSup act B T η φ m ≤ C) :
    solBlockNorm act B T α η M φ ≤ C := by
  rw [solBlockNorm, ite_eq_left h]
  exact iSup_le hC

/-- Internal (L8247–8253, ruling 7): positive homogeneity in `ℝ≥0∞`, for every field. For
`c = 0`: `0 • φ = 0` is in the class (`isParabolicC10On_zero`) with all words `0`, so both sides
are `0` (`zero_mul`, also when the right norm is `⊤`). For `c ≠ 0`: the class of `c • φ` is that
of `φ` (`IsParabolicC10On.smul` both ways, `inv_smul_smul₀`); off the class `⊤ = ‖c‖ₑ * ⊤`
(`ENNReal.mul_top`, `enorm_ne_zero`); on it, `weightedWordSup_smul`, `List.sum_map_mul_left`,
`mul_left_comm` and `ENNReal.mul_iSup`. -/
theorem solBlockNorm_smul (α η M c : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (c • φ) = ‖c‖ₑ * solBlockNorm act B T α η M φ := by
  by_cases hc : c = 0
  · subst c
    have hZero : weightedWordSup act B T η (0 : ℝ → Torus2 → E) = fun _ => 0 := by
      funext w
      simp [weightedWordSup, spaceTimeDerivativeWord_zero]
    simp [solBlockNorm, isParabolicC10On_zero, weightedSpaceTimeSup, hZero]
  have hClass : IsParabolicC10On act B T (c • φ) ↔ IsParabolicC10On act B T φ :=
    ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul c⁻¹, fun h => h.smul c⟩
  by_cases hφ : IsParabolicC10On act B T φ
  · have hWord : weightedWordSup act B T η (c • φ) =
        fun w => ‖c‖ₑ * weightedWordSup act B T η φ w := by
      funext w
      exact weightedWordSup_smul η c φ w
    simp only [solBlockNorm, ite_eq_left hφ, ite_eq_left (hClass.mpr hφ), weightedSpaceTimeSup,
      hWord, List.sum_map_mul_left, ENNReal.mul_iSup, mul_left_comm]
  · rw [solBlockNorm, ite_eq_right (mt hClass.mp hφ), solBlockNorm, ite_eq_right hφ,
      ENNReal.mul_top (enorm_ne_zero.mpr hc)]

/-- Internal (L8247–8253): the triangle inequality, for every pair of fields. If `φ` or `ψ` is
off the class the right side is `⊤`. Otherwise `φ + ψ` is in the class
(`IsParabolicC10On.add`); for each `m ≤ 10` and each word of order `m`
(`mem_spaceTimeWords_iff`), `weightedWordSup_add_le`; then `List.sum_le_sum`,
`List.sum_map_add`, `mul_add` and `iSup` of a sum `≤` sum of `iSup`s. -/
theorem solBlockNorm_add_le (α η M : ℝ) (φ ψ : ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (φ + ψ) ≤
      solBlockNorm act B T α η M φ + solBlockNorm act B T α η M ψ := by
  by_cases hφ : IsParabolicC10On act B T φ
  · by_cases hψ : IsParabolicC10On act B T ψ
    · simp only [solBlockNorm, ite_eq_left hφ, ite_eq_left hψ, ite_eq_left (hφ.add hψ)]
      refine iSup_le fun m => ?_
      have hSum : weightedSpaceTimeSup act B T η (φ + ψ) m ≤
          weightedSpaceTimeSup act B T η φ m + weightedSpaceTimeSup act B T η ψ m := by
        simp only [weightedSpaceTimeSup, ← List.sum_map_add]
        refine List.sum_le_sum fun w hw => weightedWordSup_add_le η hφ hψ ?_
        rw [(mem_spaceTimeWords_iff _ _).mp hw]
        exact Nat.le_of_lt_succ m.isLt
      refine (mul_le_mul_right hSum _).trans ?_
      rw [mul_add]
      exact add_le_add (le_iSup_of_le m le_rfl) (le_iSup_of_le m le_rfl)
    · simp [solBlockNorm, hψ]
  · simp [solBlockNorm, hφ]

/-- Internal (L8247–8253): the zero field has block norm `0` (`solBlockNorm_smul` with `c = 0`,
`zero_smul`, `enorm_zero`, `zero_mul`). -/
theorem solBlockNorm_zero (α η M : ℝ) :
    solBlockNorm act B T α η M (0 : ℝ → Torus2 → E) = 0 := by
  simpa using solBlockNorm_smul (act := act) (B := B) (T := T) α η M 0
    (0 : ℝ → Torus2 → E)

/-- Internal (L8247–8253): `solBlockNorm_smul` with `c = -1` (`neg_one_smul`, `enorm_neg`,
`enorm_one`, `one_mul`). -/
theorem solBlockNorm_neg (α η M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (-φ) = solBlockNorm act B T α η M φ := by
  simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
    solBlockNorm_smul (act := act) (B := B) (T := T) α η M (-1) φ

/-- Internal (L8247–8253): the triangle inequality for differences (`sub_eq_add_neg`,
`solBlockNorm_add_le`, `solBlockNorm_neg`), for every pair of fields. -/
theorem solBlockNorm_sub_le (α η M : ℝ) (φ ψ : ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (φ - ψ) ≤
      solBlockNorm act B T α η M φ + solBlockNorm act B T α η M ψ := by
  simpa only [sub_eq_add_neg, solBlockNorm_neg] using
    solBlockNorm_add_le (act := act) (B := B) (T := T) α η M φ (-ψ)

/-- Internal (L8247–8253; finite case of the subadditivity needed for the `tsum`s of ruling 6):
subadditivity over a finite family.
`Finset.le_sum_of_subadditive` with `solBlockNorm_add_le` and `solBlockNorm_zero`. -/
theorem solBlockNorm_sum_le (α η M : ℝ) {ι : Type*} (s : Finset ι)
    (φ : ι → ℝ → Torus2 → E) :
    solBlockNorm act B T α η M (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, solBlockNorm act B T α η M (φ i) := by
  exact Finset.le_sum_of_subadditive (solBlockNorm act B T α η M)
    (solBlockNorm_zero α η M).le (solBlockNorm_add_le α η M) s φ

/-- Internal (L8247–8253): monotonicity in `α` for `M ≥ 1`. Same branch on both sides; on the
class, `M^{α₁−m} ≤ M^{α₂−m}` (`Real.rpow_le_rpow_of_exponent_le`, `ENNReal.ofReal_le_ofReal`) and
`iSup_mono`. `M ≥ 1` is needed: for `0 < M < 1` the weights decrease in `α`. -/
theorem solBlockNorm_mono_alpha {α₁ α₂ : ℝ} (η M : ℝ) (φ : ℝ → Torus2 → E) (hα : α₁ ≤ α₂)
    (hM : 1 ≤ M) :
    solBlockNorm act B T α₁ η M φ ≤ solBlockNorm act B T α₂ η M φ := by
  by_cases hc : IsParabolicC10On act B T φ
  · simp only [solBlockNorm, ite_eq_left hc]
    refine iSup_mono fun m => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact Real.rpow_le_rpow_of_exponent_le hM (sub_le_sub_right hα _)
  · simp [solBlockNorm, hc]

/-- Internal (L8247–8253): monotonicity in `η` for `T ≤ 1`. Same branch on both sides; for
`t ∈ (0, T] ⊆ (0, 1]`, `t^{−η₁/2} ≤ t^{−η₂/2}` (`Real.rpow_le_rpow_of_exponent_ge`), then
`iSup_mono`, `List.sum_le_sum`, `mul_le_mul_left'`. `T ≤ 1` is needed: for `t > 1` the weight
`t^{−η/2}` decreases in `η`. -/
theorem solBlockNorm_mono_eta {η₁ η₂ : ℝ} (α M : ℝ) (φ : ℝ → Torus2 → E) (hη : η₁ ≤ η₂)
    (hT : T ≤ 1) :
    solBlockNorm act B T α η₁ M φ ≤ solBlockNorm act B T α η₂ M φ := by
  by_cases hc : IsParabolicC10On act B T φ
  · simp only [solBlockNorm, ite_eq_left hc]
    refine iSup_mono fun m => mul_le_mul_right (List.sum_le_sum fun w _ => ?_) _
    unfold weightedWordSup
    refine iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT) (by linarith)
  · simp [solBlockNorm, hc]

/-! ## The sequence norm `S^{α,η}` -/

/-- Internal (L8254–8259; Q4): `‖φ_⋆‖_{S^{α,η}} ≤ C` iff every admissible block is `≤ C`
(`iSup₂_le_iff`). -/
theorem solNorm_le_iff (α η : ℝ) (φ : ℕ → ℝ → Torus2 → E) {C : ℝ≥0∞} :
    solNorm act B T α η φ ≤ C ↔ ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      solBlockNorm act B T α η ((2 : ℝ) ^ j) (φ j) ≤ C := by
  exact iSup₂_le_iff

/-- Internal (L8254–8259): the triangle inequality for families, blockwise from
`solBlockNorm_add_le` (`Pi.add_apply`, `solNorm_le_iff`, `le_iSup₂`). -/
theorem solNorm_add_le (α η : ℝ) (φ ψ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (φ + ψ) ≤ solNorm act B T α η φ + solNorm act B T α η ψ := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j) (φ j) (ψ j)).trans (add_le_add ?_ ?_)
  · exact (solNorm_le_iff α η φ).1 le_rfl j hj
  · exact (solNorm_le_iff α η ψ).1 le_rfl j hj

end Words

/-! ## The temporal norm `C_t^a L_x^r` -/

section TimeReg

/-- Internal (L2509, L8281): the integrability exponent `r = ϰ^{−128}` is `≥ 1` for `0 < ϰ ≤ 1`,
the side condition of `timeRegLrENorm_add_le` and `modSolBlockNorm_add_le` (`zpow_neg`,
`one_le_inv₀`, `pow_le_one₀`). -/
theorem one_le_rOf {ϰ : ℝ} (h0 : 0 < ϰ) (h1 : ϰ ≤ 1) : 1 ≤ rOf ϰ := by
  rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
  change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
  rw [one_le_inv₀ (pow_pos h0 128)]
  exact pow_le_one₀ h0.le h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem timeHolderLrENorm_congr_time_ae {T γ : ℝ} {r : ℝ≥0∞}
    {f g : ℝ → Torus2 → E} (h : ∀ t ∈ Icc (0 : ℝ) T, f t =ᵐ[volume] g t) :
    timeHolderLrENorm T γ r f = timeHolderLrENorm T γ r g := by
  unfold timeHolderLrENorm
  congr 1
  · exact iSup_congr fun t => iSup_congr fun ht => eLpNorm_congr_ae (h t ht)
  · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t => iSup_congr fun ht => ?_
    rw [eLpNorm_congr_ae ((h t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (h s hs))]

/-- Internal (L3567–3581): for `a < 0` the temporal norm depends only on `f` at the times
`t ∈ (0, T]`. The guard: `uncurry f = uncurry g` off `(Ioc 0 T)ᶜ ×ˢ univ`, which is null for
`(volume.restrict (Ioc 0 T)).prod volume` (`AEStronglyMeasurable.congr`), and
`integrableOn_congr_fun` on `Ioc 0 T`. The primitives agree at every `t ∈ [0, T]`
(`intervalIntegral.integral_congr_ae`/`setIntegral_congr_fun` on `Ioc 0 t ⊆ Ioc 0 T`), and
`timeHolderLrENorm` reads them only at `t ∈ [0, T]`. For `a ≥ 0` the norm reads `f 0` (the
supremum and the Hölder quotients run over `[0, T]`), so the hypothesis would have to include
`t = 0`. -/
theorem timeRegLrENorm_congr_of_neg {T a : ℝ} (r : ℝ≥0∞) {f g : ℝ → Torus2 → E} (ha : a < 0)
    (h : ∀ t ∈ Ioc (0 : ℝ) T, f t = g t) :
    timeRegLrENorm T a r f = timeRegLrENorm T a r g := by
  have hAE : Function.uncurry f =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
      Function.uncurry g := by
    have hs : MeasurableSet (Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have he := (ae_restrict_mem
      (μ := (volume : Measure ℝ).prod (volume : Measure Torus2)) hs).mono
      (fun z hz => congrFun (h z.1 hz.1) z.2)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at he
    exact he
  have hMeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ↔
      AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Ioc 0 T)).prod volume) :=
    ⟨fun hf => hf.congr hAE, fun hg => hg.congr hAE.symm⟩
  have hInt : (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)) ↔
      (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T)) := by
    have hFiber (x : Torus2) := integrableOn_congr_fun
      (fun s hs => congrFun (h s hs) x) measurableSet_Ioc (μ := volume)
    exact ⟨fun hf => hf.mono fun x hx => (hFiber x).mp hx,
      fun hg => hg.mono fun x hx => (hFiber x).mpr hx⟩
  rw [timeRegLrENorm, timeRegLrENorm, ite_eq_left ha, ite_eq_left ha]
  by_cases hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · rw [ite_eq_left hf, ite_eq_left ((and_congr hMeas hInt).mp hf)]
    refine timeHolderLrENorm_congr_time_ae fun t ht => Filter.Eventually.of_forall fun x => ?_
    change (∫ s in (0 : ℝ)..t, f s x) = ∫ s in (0 : ℝ)..t, g s x
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      congrFun (h s ⟨hs.1, hs.2.trans ht.2⟩) x
  · rw [ite_eq_right hf, ite_eq_right (mt (and_congr hMeas hInt).mpr hf)]

private theorem timeHolderLrENorm_const_smul (T γ : ℝ) (r : ℝ≥0∞) (c : ℝ) (g : ℝ → Torus2 → E) :
    timeHolderLrENorm T γ r (c • g) = ‖c‖ₑ * timeHolderLrENorm T γ r g := by
  simp only [timeHolderLrENorm, Pi.smul_apply, ← smul_sub, eLpNorm_const_smul,
    div_eq_mul_inv, mul_assoc, mul_add, ENNReal.mul_iSup]

/-- Internal (L3567–3581, ruling 7): homogeneity of the temporal norm in `ℝ≥0∞`, every branch
and every `f`. `c = 0`: `0 • f = 0` passes the guard and every term is `0` (`eLpNorm_zero`,
`ENNReal.zero_div`). `c ≠ 0`: the guard of `c • f` is that of `f`
(`AEStronglyMeasurable.const_smul` both ways, `integrable_smul_iff`); the primitive of `c • f` is
`c •` the primitive (`intervalIntegral.integral_smul`); then `eLpNorm_const_smul` (no measurability
needed), `smul_sub`, `mul_div_assoc`, `ENNReal.mul_iSup`, `mul_add`. -/
theorem timeRegLrENorm_smul (T a : ℝ) (r : ℝ≥0∞) (c : ℝ) (f : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (c • f) = ‖c‖ₑ * timeRegLrENorm T a r f := by
  by_cases hc : c = 0
  · subst c
    have hZero : Function.uncurry (0 : ℝ → Torus2 → E) = 0 := rfl
    have hMeas : AEStronglyMeasurable (0 : ℝ × Torus2 → E)
        ((volume.restrict (Ioc 0 T)).prod volume) := aestronglyMeasurable_const
    simp [timeRegLrENorm, timeHolderLrENorm, hZero, hMeas]
  have hMeas : AEStronglyMeasurable (Function.uncurry (c • f))
      ((volume.restrict (Ioc 0 T)).prod volume) ↔
      AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Ioc 0 T)).prod volume) :=
    aestronglyMeasurable_const_smul_iff₀ hc
  have hInt : (∀ᵐ x ∂(volume : Measure Torus2),
        IntegrableOn (fun s => (c • f) s x) (Ioc 0 T)) ↔
      (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)) := by
    exact ⟨fun h => h.mono fun x hx => (integrable_fun_smul_iff hc (fun s => f s x)).mp hx,
      fun h => h.mono fun x hx => (integrable_fun_smul_iff hc (fun s => f s x)).mpr hx⟩
  by_cases ha : a < 0
  · simp only [timeRegLrENorm, ite_eq_left ha]
    by_cases hf : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
    · rw [ite_eq_left ((and_congr hMeas hInt).mpr hf), ite_eq_left hf]
      have hPrimitive : (fun t x => ∫ s in (0 : ℝ)..t, (c • f) s x) =
          c • (fun t x => ∫ s in (0 : ℝ)..t, f s x) := by
        funext t x
        exact intervalIntegral.integral_smul c (fun s => f s x)
      rw [hPrimitive, timeHolderLrENorm_const_smul]
    · rw [ite_eq_right (mt (and_congr hMeas hInt).mp hf), ite_eq_right hf,
        ENNReal.mul_top (enorm_ne_zero.mpr hc)]
  · by_cases ha0 : a = 0
    · simp only [timeRegLrENorm, ite_eq_right ha, ite_eq_left ha0, Pi.smul_apply,
        eLpNorm_const_smul, ENNReal.mul_iSup]
    · simp only [timeRegLrENorm, ite_eq_right ha, ite_eq_right ha0, timeHolderLrENorm_const_smul]

/-- Internal (L3567–3581): the triangle inequality of the temporal norm for `r ≥ 1`, every branch
and every pair `f, g`. `eLpNorm_add_le` needs no measurability (`eLpNorm` is `⊤` off
`AEStronglyMeasurable`, `eLpNorm_of_not_aestronglyMeasurable`). Branch `a < 0`: if a guard fails
the right side is `⊤`; otherwise the guard of `f + g` holds (`AEStronglyMeasurable.add`,
`IntegrableOn.add` a.e.), and for `t ∈ [0, T]` and a.e. `x` the primitive of `f + g` is the sum
(`intervalIntegral.integral_add`, interval integrability from `IntegrableOn.mono_set` on
`Ioc 0 t ⊆ Ioc 0 T`), so `eLpNorm_congr_ae` and `eLpNorm_add_le`; the Hölder quotients by
`ENNReal.add_div` and `gcongr`. Branches `a ≥ 0`: pointwise, the same.
`r ≥ 1` is needed: for `r < 1`, `L^r` is only a quasi-norm. -/
theorem timeRegLrENorm_add_le (T a : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) (f g : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (f + g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  have hSup (u v : ℝ → Torus2 → E) :
      (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm ((u + v) t) r volume) ≤
        (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (u t) r volume) +
          (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) r volume) := by
    refine iSup₂_le fun t ht => (eLpNorm_add_le hr).trans ?_
    exact add_le_add (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have hHolder (γ : ℝ) (u v : ℝ → Torus2 → E) :
      timeHolderLrENorm T γ r (u + v) ≤ timeHolderLrENorm T γ r u + timeHolderLrENorm T γ r v := by
    let osc (g : ℝ → Torus2 → E) : ℝ≥0∞ :=
      ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        eLpNorm (g t - g s) r volume / ENNReal.ofReal ((t - s) ^ γ)
    have hOsc : osc (u + v) ≤ osc u + osc v := by
      unfold osc
      refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
      simp only [Pi.add_apply, add_sub_add_comm, div_eq_mul_inv]
      refine (mul_le_mul_left (eLpNorm_add_le hr) _).trans ?_
      rw [add_mul]
      exact add_le_add
        (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))
        (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))
    unfold timeHolderLrENorm
    exact (add_le_add (hSup u v) hOsc).trans_eq (add_add_add_comm _ _ _ _)
  by_cases ha : a < 0
  · simp only [timeRegLrENorm, ite_eq_left ha]
    by_cases hf : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
    · by_cases hg : AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioc 0 T)).prod volume) ∧
          ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T)
      · have hfg : AEStronglyMeasurable (Function.uncurry (f + g))
            ((volume.restrict (Ioc 0 T)).prod volume) ∧
            ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => (f + g) s x) (Ioc 0 T) :=
          ⟨hf.1.add hg.1, (hf.2.and hg.2).mono fun x hx => hx.1.add hx.2⟩
        rw [ite_eq_left hfg, ite_eq_left hf, ite_eq_left hg]
        let F (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
        let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, g s x
        refine (timeHolderLrENorm_congr_time_ae (g := F + G) ?_).le.trans (hHolder _ F G)
        intro t ht
        filter_upwards [hf.2, hg.2] with x hfx hgx
        have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
        exact intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hfx.mono_set hsub))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hgx.mono_set hsub))
      · simp [hg]
    · simp [hf]
  · by_cases ha0 : a = 0
    · simp only [timeRegLrENorm, ite_eq_right ha, ite_eq_left ha0]
      exact hSup f g
    · simp only [timeRegLrENorm, ite_eq_right ha, ite_eq_right ha0]
      exact hHolder a f g

end TimeReg

/-! ## The modified norms `S̃_M^α` and `S̃^α` -/

section ModSol

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

/-- Internal (L8271–8281, ruling 7): homogeneity of the modified block norm, every `α` and every
field: `solBlockNorm_smul`, `spaceTimeDerivativeWord_smul` (an identity at every time, so also at
`t = 0`), `timeRegLrENorm_smul`, `List.sum_map_mul_left`, `ENNReal.mul_iSup`, `mul_add`. -/
theorem modSolBlockNorm_smul (ϰ α M c : ℝ) (φ : ℝ → Torus2 → E) :
    modSolBlockNorm act B ϰ T α M (c • φ) = ‖c‖ₑ * modSolBlockNorm act B ϰ T α M φ := by
  have hWord (a : ℝ) :
      (fun w => timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B T (c • φ) w)) =
      (fun w => ‖c‖ₑ * timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B T φ w)) := by
    funext w
    rw [spaceTimeDerivativeWord_smul, timeRegLrENorm_smul]
  simp only [modSolBlockNorm, solBlockNorm_smul, hWord, List.sum_map_mul_left, mul_add,
    ENNReal.mul_iSup, mul_left_comm]

/-- Internal (L8271–8281): the zero field has modified block norm `0`, every `α`
(`modSolBlockNorm_smul` with `c = 0`, `zero_smul`, `enorm_zero`, `zero_mul`). -/
theorem modSolBlockNorm_zero (ϰ α M : ℝ) :
    modSolBlockNorm act B ϰ T α M (0 : ℝ → Torus2 → E) = 0 := by
  simpa using modSolBlockNorm_smul (act := act) (B := B) (T := T) ϰ α M 0
    (0 : ℝ → Torus2 → E)

/-- Internal (L8271–8281): the triangle inequality of the modified block norm for `α < 0` (the
source has `α ∈ (−1, 0)`) and `r = rOf ϰ ≥ 1` (true for `0 < ϰ ≤ 1`). If `φ` or `ψ` is off the
class the first summand on the right is `⊤`. On the class, `solBlockNorm_add_le`, and for each
`a ∈ [−1, α]` (so `a < 0`) and each word of order `m ≤ 10`: the word of `φ + ψ` agrees on `(0, T]`
with the sum (`spaceTimeDerivativeWord_add`), so `timeRegLrENorm_congr_of_neg` and
`timeRegLrENorm_add_le`; then `List.sum_le_sum`, `mul_add`, `iSup` of a sum.
`α < 0` cannot be relaxed to `α ≤ 0`: for `a = 0` the frozen temporal norm reads the words at
`t = 0`, where they are not additive. Counterexample at `α = 0`, `B = 0`: `φ = 0` on `(0, T]`
with `φ 0 = f`, and `ψ = 0` on `(0, T]` with `ψ 0 = λ g₀ e − f`, `f` nowhere differentiable in
each direction and `g₀ x = sin (k x 0)`, `k ∈ ℕ`; every word of order `≥ 1` of `φ` and `ψ`
vanishes at `t = 0` (`deriv` junk), so the right side is `≤ 2‖f‖_r + λ‖g₀ e‖_r`, while the word
`[some 0]` of `φ + ψ` at `t = 0` is `λ k cos (k x 0) e`, so the left side is
`≥ M⁻¹ λ k ‖g₀ e‖_r`; take `k > 2M` and `λ` large. For `α > 0` this example has `⊤` on the right
(the Hölder branch sees the jump at `0`); that range is not analysed. -/
theorem modSolBlockNorm_add_le {ϰ α : ℝ} (M : ℝ) (φ ψ : ℝ → Torus2 → E) (hα : α < 0)
    (hr : 1 ≤ rOf ϰ) :
    modSolBlockNorm act B ϰ T α M (φ + ψ) ≤
      modSolBlockNorm act B ϰ T α M φ + modSolBlockNorm act B ϰ T α M ψ := by
  by_cases hφ : IsParabolicC10On act B T φ
  · by_cases hψ : IsParabolicC10On act B T ψ
    · let term (a : ℝ) (u : ℝ → Torus2 → E) (w : List (Option (Fin 2))) : ℝ≥0∞ :=
        timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
          (spaceTimeDerivativeWord act B T u w)
      let temporal (u : ℝ → Torus2 → E) : ℝ≥0∞ :=
        ⨆ a ∈ Icc (-1 : ℝ) α, ⨆ m : Fin 11,
          ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) * ((spaceTimeWords m).map (term a u)).sum
      have hTemporal : temporal (φ + ψ) ≤ temporal φ + temporal ψ := by
        unfold temporal
        refine iSup₂_le fun a ha => iSup_le fun m => ?_
        have hSum : ((spaceTimeWords m).map (term a (φ + ψ))).sum ≤
            ((spaceTimeWords m).map (term a φ)).sum + ((spaceTimeWords m).map (term a ψ)).sum := by
          rw [← List.sum_map_add]
          refine List.sum_le_sum fun w hw => ?_
          have hOrder : parabolicOrder w ≤ 10 :=
            ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ m.isLt)
          have haNeg : a / 2 < 0 := by linarith [ha.2]
          unfold term
          rw [timeRegLrENorm_congr_of_neg _ haNeg (spaceTimeDerivativeWord_add hφ hψ hOrder)]
          exact timeRegLrENorm_add_le T _ (ENNReal.one_le_ofReal.mpr hr) _ _
        refine (mul_le_mul_right hSum _).trans ?_
        rw [mul_add]
        exact add_le_add (le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le m le_rfl)))
          (le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le m le_rfl)))
      unfold modSolBlockNorm
      exact (add_le_add (solBlockNorm_add_le α 0 M φ ψ) hTemporal).trans_eq
        (add_add_add_comm _ _ _ _)
    · simp [modSolBlockNorm, solBlockNorm, hψ]
  · simp [modSolBlockNorm, solBlockNorm, hφ]

/-- Internal (L8283–8287; Q4): `‖φ_⋆‖_{S̃^α} ≤ C` iff every admissible block is `≤ C`
(`iSup₂_le_iff`). -/
theorem modSolNorm_le_iff (ϰ α : ℝ) (φ : ℕ → ℝ → Torus2 → E) {C : ℝ≥0∞} :
    modSolNorm act B ϰ T α φ ≤ C ↔ ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      modSolBlockNorm act B ϰ T α ((2 : ℝ) ^ j) (φ j) ≤ C := by
  exact iSup₂_le_iff

/-- Internal (L8283–8287): the triangle inequality for families, blockwise from
`modSolBlockNorm_add_le` (same side conditions). -/
theorem modSolNorm_add_le {ϰ α : ℝ} (φ ψ : ℕ → ℝ → Torus2 → E) (hα : α < 0)
    (hr : 1 ≤ rOf ϰ) :
    modSolNorm act B ϰ T α (φ + ψ) ≤ modSolNorm act B ϰ T α φ + modSolNorm act B ϰ T α ψ := by
  refine (modSolNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (modSolBlockNorm_add_le ((2 : ℝ) ^ j) (φ j) (ψ j) hα hr).trans (add_le_add ?_ ?_)
  · exact (modSolNorm_le_iff ϰ α φ).1 le_rfl j hj
  · exact (modSolNorm_le_iff ϰ α ψ).1 le_rfl j hj

end ModSol

/-! ## The dyadic Duhamel block and the norms `𝒩_M^{α,ν}`, `𝒩^{α,ν}` -/

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Internal (L7879–7892, L8235–8241): the Duhamel block is homogeneous, everywhere and without
integrability (`map_smul` of the kernel value, `integral_smul`). -/
theorem dyadicDuhamel_smul (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (N c : ℝ)
    (Ψ : ℝ → Torus2 → E) :
    dyadicDuhamel K χ N (c • Ψ) = c • dyadicDuhamel K χ N Ψ := by
  funext t x
  simp only [dyadicDuhamel, Pi.smul_apply, map_smul, integral_smul]

omit [CompleteSpace E] in
/-- Internal (L7879–7892, L8235–8241): the Duhamel block is additive at `(t, x)` when both
integrands are integrable there (`map_add`, `integral_add`). The guards are needed: the Bochner
integral of a non-integrable function is the junk `0`. -/
theorem dyadicDuhamel_add (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (N : ℝ)
    {Ψ₁ Ψ₂ : ℝ → Torus2 → E} {t : ℝ} {x : Torus2}
    (h₁ : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (Ψ₁ z.1 z.2))
      (Ioo 0 t ×ˢ univ))
    (h₂ : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (Ψ₂ z.1 z.2))
      (Ioo 0 t ×ˢ univ)) :
    dyadicDuhamel K χ N (Ψ₁ + Ψ₂) t x =
      dyadicDuhamel K χ N Ψ₁ t x + dyadicDuhamel K χ N Ψ₂ t x := by
  simp only [dyadicDuhamel, Pi.add_apply, map_add]
  exact integral_add h₁ h₂

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}

omit [CompleteSpace E] in
/-- Internal (L8344–8351): under its integrability guard, `𝒩_M^{α,ν}` is the `S_M^{α+2,ν}`-norm of
the Duhamel block (`if_pos`). -/
theorem nlBlockNorm_eq_of_integrableOn (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ)
    (α ν M : ℝ) {φ : ℝ → Torus2 → E}
    (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ)) :
    nlBlockNorm act B K χ T α ν M φ =
      solBlockNorm act B T (α + 2) ν M (dyadicDuhamel K χ M φ) := by
  rw [nlBlockNorm, ite_eq_left h]

omit [CompleteSpace E] in
/-- Internal (L8344–8351, ruling 7): a finite `𝒩_M^{α,ν}`-norm certifies the integrability guard
(`by_contra`; off the guard the norm is `⊤` by `if_neg`). -/
theorem integrableOn_of_nlBlockNorm_ne_top {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    {χ : ℝ → ℝ} {α ν M : ℝ} {φ : ℝ → Torus2 → E} (h : nlBlockNorm act B K χ T α ν M φ ≠ ⊤) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
        (Ioo 0 t ×ˢ univ) := by
  by_contra hn
  exact h (by rw [nlBlockNorm, ite_eq_right hn])

omit [CompleteSpace E] in
/-- Internal (L8344–8351, ruling 7): homogeneity of `𝒩_M^{α,ν}` in `ℝ≥0∞`, every input. For
`c = 0` both sides are `0` (the zero integrand passes the guard, `dyadicDuhamel_smul`,
`solBlockNorm_smul` with `c = 0`). For `c ≠ 0` the guard of `c • φ` is that of `φ`
(`map_smul`, `integrable_smul_iff`), off it `⊤ = ‖c‖ₑ * ⊤`, on it `dyadicDuhamel_smul` and
`solBlockNorm_smul`. -/
theorem nlBlockNorm_smul (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν M c : ℝ)
    (φ : ℝ → Torus2 → E) :
    nlBlockNorm act B K χ T α ν M (c • φ) = ‖c‖ₑ * nlBlockNorm act B K χ T α ν M φ := by
  by_cases hc : c = 0
  · subst c
    have hZero : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2
          ((0 : ℝ → Torus2 → E) z.1 z.2)) (Ioo 0 t ×ˢ univ) := by
      intro t ht x
      simp
    have hDuhamel : dyadicDuhamel K χ M (0 : ℝ → Torus2 → E) = 0 := by
      simpa only [zero_smul] using dyadicDuhamel_smul K χ M 0 φ
    simp only [zero_smul, nlBlockNorm_eq_of_integrableOn K χ α ν M hZero, hDuhamel,
      solBlockNorm_zero, enorm_zero, zero_mul]
  let good (u : ℝ → Torus2 → E) : Prop :=
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (u z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  have hGood : good (c • φ) ↔ good φ := by
    unfold good
    simp only [Pi.smul_apply, map_smul]
    exact forall_congr' fun t => forall_congr' fun _ => forall_congr' fun x =>
      integrable_fun_smul_iff hc
        (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2))
  by_cases hφ : good φ
  · rw [nlBlockNorm_eq_of_integrableOn K χ α ν M (hGood.mpr hφ),
        nlBlockNorm_eq_of_integrableOn K χ α ν M hφ, dyadicDuhamel_smul, solBlockNorm_smul]
  · rw [nlBlockNorm, ite_eq_right (mt hGood.mp hφ), nlBlockNorm, ite_eq_right hφ,
        ENNReal.mul_top (enorm_ne_zero.mpr hc)]

omit [CompleteSpace E] in
/-- Internal (L8344–8351): the zero input has `𝒩_M^{α,ν}`-norm `0` (`nlBlockNorm_smul` with
`c = 0`, `zero_smul`, `enorm_zero`, `zero_mul`). -/
theorem nlBlockNorm_zero (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν M : ℝ) :
    nlBlockNorm act B K χ T α ν M (0 : ℝ → Torus2 → E) = 0 := by
  simpa using nlBlockNorm_smul (act := act) (B := B) (T := T) K χ α ν M 0
    (0 : ℝ → Torus2 → E)

omit [CompleteSpace E] in
/-- Internal (L8344–8351): the triangle inequality of `𝒩_M^{α,ν}`, every pair of inputs. If a guard
fails the right side is `⊤`. Otherwise the guard of `φ + ψ` holds (`map_add`, `Integrable.add`),
the Duhamel block of `φ + ψ` is the sum at every `(t, x) ∈ (0, T] × 𝕋²` (`dyadicDuhamel_add`),
hence `solBlockNorm_congr_Ioc` and `solBlockNorm_add_le`. -/
theorem nlBlockNorm_add_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν M : ℝ)
    (φ ψ : ℝ → Torus2 → E) :
    nlBlockNorm act B K χ T α ν M (φ + ψ) ≤
      nlBlockNorm act B K χ T α ν M φ + nlBlockNorm act B K χ T α ν M ψ := by
  let good (u : ℝ → Torus2 → E) : Prop :=
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ M t x z.1 z.2 (u z.1 z.2))
        (Ioo 0 t ×ˢ univ)
  by_cases hφ : good φ
  · by_cases hψ : good ψ
    · have hSum : good (φ + ψ) := by
        intro t ht x
        simpa only [Pi.add_def, map_add] using (hφ t ht x).add (hψ t ht x)
      rw [nlBlockNorm_eq_of_integrableOn K χ α ν M hSum,
        nlBlockNorm_eq_of_integrableOn K χ α ν M hφ, nlBlockNorm_eq_of_integrableOn K χ α ν M hψ]
      have hEq : ∀ t ∈ Ioc (0 : ℝ) T, dyadicDuhamel K χ M (φ + ψ) t =
          (dyadicDuhamel K χ M φ + dyadicDuhamel K χ M ψ) t := by
        intro t ht
        funext x
        exact dyadicDuhamel_add K χ M (hφ t ht x) (hψ t ht x)
      rw [solBlockNorm_congr_Ioc (α + 2) ν M hEq]
      exact solBlockNorm_add_le (α + 2) ν M _ _
    · have hTop : nlBlockNorm act B K χ T α ν M ψ = ⊤ := by
        rw [nlBlockNorm, ite_eq_right hψ]
      simp [hTop]
  · have hTop : nlBlockNorm act B K χ T α ν M φ = ⊤ := by
      rw [nlBlockNorm, ite_eq_right hφ]
    simp [hTop]

omit [CompleteSpace E] in
/-- Internal (L8344–8351; finite case of the subadditivity needed for the `tsum`s of ruling 6,
used for the paraproduct partial sums in block D): `Finset.le_sum_of_subadditive` with
`nlBlockNorm_add_le` and `nlBlockNorm_zero`. -/
theorem nlBlockNorm_sum_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν M : ℝ)
    {ι : Type*} (s : Finset ι) (φ : ι → ℝ → Torus2 → E) :
    nlBlockNorm act B K χ T α ν M (∑ i ∈ s, φ i) ≤
      ∑ i ∈ s, nlBlockNorm act B K χ T α ν M (φ i) := by
  exact Finset.le_sum_of_subadditive (nlBlockNorm act B K χ T α ν M)
    (nlBlockNorm_zero K χ α ν M).le (nlBlockNorm_add_le K χ α ν M) s φ

omit [CompleteSpace E] in
/-- Internal (L8353–8355; Q4): `‖φ‖_{𝒩^{α,ν}} ≤ C` iff every admissible block is `≤ C`
(`iSup₂_le_iff`). -/
theorem nlNorm_le_iff (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν : ℝ)
    (φ : ℝ → Torus2 → E) {C : ℝ≥0∞} :
    nlNorm act B K χ T α ν φ ≤ C ↔ ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      nlBlockNorm act B K χ T α ν ((2 : ℝ) ^ j) φ ≤ C := by
  exact iSup₂_le_iff

omit [CompleteSpace E] in
/-- Internal (L8353–8355): the triangle inequality of `𝒩^{α,ν}`, blockwise from
`nlBlockNorm_add_le`. -/
theorem nlNorm_add_le (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (α ν : ℝ)
    (φ ψ : ℝ → Torus2 → E) :
    nlNorm act B K χ T α ν (φ + ψ) ≤ nlNorm act B K χ T α ν φ + nlNorm act B K χ T α ν ψ := by
  refine (nlNorm_le_iff _ _ _ _ _).2 fun j hj => ?_
  refine (nlBlockNorm_add_le K χ α ν ((2 : ℝ) ^ j) φ ψ).trans (add_le_add ?_ ?_)
  · exact (nlNorm_le_iff K χ α ν φ).1 le_rfl j hj
  · exact (nlNorm_le_iff K χ α ν ψ).1 le_rfl j hj

end Duhamel

/-! ## The embeddings `𝔤² ↪ Y` and `V ↪ Y` (L8356) -/

section Embeddings

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem differentiableWithinAt_clm_comp_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} {R : F →L[ℝ] E} (hLeft : Function.LeftInverse R L)
    {f : ℝ → E} {s : Set ℝ} {t : ℝ} :
    DifferentiableWithinAt ℝ (fun u => L (f u)) s t ↔ DifferentiableWithinAt ℝ f s t := by
  refine ⟨fun h => ?_, fun h => L.differentiableAt.comp_differentiableWithinAt t h⟩
  have hBack := R.differentiableAt.comp_differentiableWithinAt t h
  change DifferentiableWithinAt ℝ (fun u => R (L (f u))) s t at hBack
  have hCancel (v : E) : R (L v) = v := hLeft v
  simpa only [hCancel] using hBack

private theorem derivWithin_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} {R : F →L[ℝ] E} (hLeft : Function.LeftInverse R L)
    (f : ℝ → E) (s : Set ℝ) (t : ℝ) :
    derivWithin (fun u => L (f u)) s t = L (derivWithin f s t) := by
  by_cases hs : AccPt t (Filter.principal s)
  · by_cases hf : DifferentiableWithinAt ℝ f s t
    · exact (L.hasFDerivAt.comp_hasDerivWithinAt t hf.hasDerivWithinAt).derivWithin
        hs.uniqueDiffWithinAt
    · rw [derivWithin_zero_of_not_differentiableWithinAt hf,
        derivWithin_zero_of_not_differentiableWithinAt
          (mt (differentiableWithinAt_clm_comp_iff hLeft).mp hf), map_zero]
  · rw [derivWithin_zero_of_not_accPt hs, derivWithin_zero_of_not_accPt hs, map_zero]

omit [FiniteDimensional ℝ 𝔤] in
private theorem solBlockNorm_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} {R : F →L[ℝ] E} (hLeft : Function.LeftInverse R L)
    (hNorm : ∀ v : E, ‖L v‖ₑ = ‖v‖ₑ)
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {act' : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F}
    (hAct : ∀ (X : 𝔤) (v : E), act' X (L v) = L (act X v))
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act' B T α η M (fun t x => L (φ t x)) = solBlockNorm act B T α η M φ := by
  have hWord (w : List (Option (Fin 2))) :
      spaceTimeDerivativeWord act' B T (fun t x => L (φ t x)) w =
        fun t x => L (spaceTimeDerivativeWord act B T φ w t x) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        funext t x
        cases a with
        | none =>
            simp only [spaceTimeDerivativeWord, ih, derivWithin_clm_comp hLeft]
        | some i =>
            simp only [spaceTimeDerivativeWord, ih, covD, torusPartial, ← derivWithin_univ,
              derivWithin_clm_comp hLeft, hAct, map_add]
  have hContinuous (g : ℝ × Torus2 → E) :
      ContinuousOn (fun z => L (g z)) (Ioc 0 T ×ˢ univ) ↔
        ContinuousOn g (Ioc 0 T ×ˢ univ) := by
    refine ⟨fun h => ?_, fun h => L.continuous.comp_continuousOn h⟩
    have hBack := R.continuous.comp_continuousOn h
    change ContinuousOn (fun z => R (L (g z))) (Ioc 0 T ×ˢ univ) at hBack
    have hCancel (v : E) : R (L v) = v := hLeft v
    simpa only [hCancel] using hBack
  have hClass : IsParabolicC10On act' B T (fun t x => L (φ t x)) ↔
      IsParabolicC10On act B T φ := by
    unfold IsParabolicC10On
    refine forall_congr' fun w => forall_congr' fun _ => ?_
    rw [hWord w]
    refine and_congr (hContinuous _) (and_congr ?_ ?_)
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => differentiableWithinAt_clm_comp_iff hLeft
    · refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => ?_
      simp only [← differentiableWithinAt_univ, differentiableWithinAt_clm_comp_iff hLeft]
  have hWeighted : weightedWordSup act' B T η (fun t x => L (φ t x)) =
      weightedWordSup act B T η φ := by
    funext w
    simp only [weightedWordSup, hWord, hNorm]
  by_cases hφ : IsParabolicC10On act B T φ
  · simp only [solBlockNorm, ite_eq_left hφ, ite_eq_left (hClass.mpr hφ),
      weightedSpaceTimeSup, hWeighted]
  · simp only [solBlockNorm, ite_eq_right hφ, ite_eq_right (mt hClass.mp hφ)]

/-- Internal (L8213–8216, L8247–8261): the S-norm of a `𝔤²`-valued field lifted by `yInl` is its
S-norm for the componentwise action `oneFormAct S.bracket` (the `Y^{(a)}` norms of L8261). Every
word of the lift is the lift of the word, at every time (induction; `yAct S X (yInl v) =
yInl (oneFormAct S.bracket X v)` by `WithLp`/`PiLp` ext and `map_zero` of `S.ρStar X`; `deriv` and
`derivWithin` commute with `yInl` with no differentiability, because `yInl` has the continuous
linear left inverse `fst ∘ prodContinuousLinearEquiv`, so `yInl ∘ f` is differentiable iff `f` is,
and both junk values are `0`; in `ℝ` a point is either an accumulation point of `Ioc 0 T`,
where the derivative is unique (`uniqueDiffWithinAt_iff_accPt`), or `derivWithin` is `0` there
(`derivWithin_zero_of_not_accPt`)). Hence the classes agree (continuity and differentiability
transfer the same way) and `‖yInl v‖ₑ = ‖v‖ₑ` (`WithLp.prod_norm_sq_eq_of_L2`, `norm_zero`). -/
theorem solBlockNorm_yInl (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → OneFormVal 𝔤) :
    solBlockNorm (yAct S) B T α η M (fun t x => yInl (V := V) (φ t x)) =
      solBlockNorm (oneFormAct S.bracket) B T α η M φ := by
  let R : NoiseSpace 𝔤 V →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).toContinuousLinearMap
  have hLeft : Function.LeftInverse R (yInl (V := V)) := fun _ => rfl
  refine solBlockNorm_clm_comp (act := oneFormAct S.bracket) (act' := yAct S)
    hLeft ?_ ?_ B T α η M φ
  · intro v
    change ‖WithLp.toLp 2 (v, (0 : V))‖ₑ = ‖v‖ₑ
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inl]
  · intro X v
    change WithLp.toLp 2 (WithLp.toLp 2 (fun j => S.bracket X (v j)), S.ρStar X 0) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun j => S.bracket X (v j)), (0 : V))
    rw [map_zero]

/-- Internal (L8213–8216, L8247–8261): the same for a `V`-valued field lifted by `yInr`, with the
action `ρ_*` (`yAct S X (yInr v) = yInr (S.ρStar X v)`, `map_zero` of `S.bracket X`). -/
theorem solBlockNorm_yInr (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → V) :
    solBlockNorm (yAct S) B T α η M (fun t x => yInr (𝔤 := 𝔤) (φ t x)) =
      solBlockNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B T α η M φ := by
  let R : NoiseSpace 𝔤 V →L[ℝ] V :=
    ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).toContinuousLinearMap
  have hLeft : Function.LeftInverse R (yInr (𝔤 := 𝔤)) := fun _ => rfl
  refine solBlockNorm_clm_comp (act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
    (act' := yAct S) hLeft ?_ ?_ B T α η M φ
  · intro v
    change ‖WithLp.toLp 2 ((0 : OneFormVal 𝔤), v)‖ₑ = ‖v‖ₑ
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inr]
  · intro X v
    change WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 2 => S.bracket X (0 : 𝔤)), S.ρStar X v) =
      WithLp.toLp 2 ((0 : OneFormVal 𝔤), S.ρStar X v)
    simp only [map_zero]
    rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem nlBlockNorm_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} {R : F →L[ℝ] E} (hLeft : Function.LeftInverse R L)
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {act' : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T α ν M : ℝ}
    (hSol : ∀ u : ℝ → Torus2 → E,
      solBlockNorm act' B T (α + 2) ν M (fun t x => L (u t x)) =
        solBlockNorm act B T (α + 2) ν M u)
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    {K' : ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F}
    (hKernel : ∀ s y t x v, K' s y t x (L v) = L (K s y t x v))
    (χ : ℝ → ℝ) (φ : ℝ → Torus2 → E) :
    nlBlockNorm act' B K' χ T α ν M (fun t x => L (φ t x)) =
      nlBlockNorm act B K χ T α ν M φ := by
  let integrand (t : ℝ) (x : Torus2) (z : ℝ × Torus2) :=
    dyadicKernel K χ M t x z.1 z.2 (φ z.1 z.2)
  have hLift (t : ℝ) (x : Torus2) :
      (fun z : ℝ × Torus2 => dyadicKernel K' χ M t x z.1 z.2 (L (φ z.1 z.2))) =
        fun z => L (integrand t x z) := by
    funext z
    simp only [dyadicKernel, smul_apply, hKernel, map_smul, integrand]
  have hCancel (v : E) : R (L v) = v := hLeft v
  have hGuard :
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K' χ M t x z.1 z.2 (L (φ z.1 z.2)))
          (Ioo 0 t ×ˢ univ)) ↔
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, IntegrableOn (integrand t x) (Ioo 0 t ×ˢ univ)) := by
    refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun x => ?_
    rw [hLift t x]
    refine ⟨fun h => ?_, fun h => L.integrable_comp h⟩
    change Integrable (integrand t x) ((volume : Measure (ℝ × Torus2)).restrict _)
    simpa only [hCancel] using R.integrable_comp h
  simp only [nlBlockNorm]
  by_cases hInt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (integrand t x) (Ioo 0 t ×ˢ univ)
  · rw [ite_eq_left (hGuard.mpr hInt), ite_eq_left hInt]
    refine (solBlockNorm_congr_Ioc (α + 2) ν M ?_).trans (hSol (dyadicDuhamel K χ M φ))
    intro t ht
    funext x
    unfold dyadicDuhamel
    rw [hLift t x]
    exact L.integral_comp_comm (hInt t ht x)
  · rw [ite_eq_right (mt hGuard.mp hInt), ite_eq_right hInt]

/-- Internal (L8344–8356, "first using the canonical embedding 𝔤² ↪ Y"): for the Y-kernel
`yKernel q p` the `𝒩_M^{α,ν}`-norm of a lifted `𝔤²`-valued input is the norm of the input for the
kernel `q` and the action `oneFormAct S.bracket`. The kernel acts diagonally:
`yKernel q p s y t x (yInl v) = yInl (q s y t x v)` (`yEndSum`, `prodMap`), so the integrand is the
lift of the `q`-integrand; integrability transfers both ways (`yInl` is an isometry with a
continuous left inverse), the integral commutes with the lift (`LinearIsometry.integral_comp_comm`,
no integrability needed), and then `solBlockNorm_yInl`. -/
theorem nlBlockNorm_yInl (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (χ : ℝ → ℝ) (T α ν M : ℝ)
    (φ : ℝ → Torus2 → OneFormVal 𝔤) :
    nlBlockNorm (yAct S) B (yKernel q p) χ T α ν M (fun t x => yInl (φ t x)) =
      nlBlockNorm (oneFormAct S.bracket) B q χ T α ν M φ := by
  let R : NoiseSpace 𝔤 V →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).toContinuousLinearMap
  have hLeft : Function.LeftInverse R (yInl (V := V)) := fun _ => rfl
  refine nlBlockNorm_clm_comp hLeft (solBlockNorm_yInl S B T (α + 2) ν M)
    (K := q) (K' := yKernel q p) ?_ χ φ
  intro s y t x v
  change WithLp.toLp 2 (q s y t x v, p s y t x 0) = WithLp.toLp 2 (q s y t x v, (0 : V))
  rw [map_zero]

/-- Internal (L8344–8356, "V ↪ Y"): the same for a lifted `V`-valued input, with the kernel `p` and
the action `ρ_*` (`yKernel q p s y t x (yInr v) = yInr (p s y t x v)`, `solBlockNorm_yInr`). -/
theorem nlBlockNorm_yInr (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (χ : ℝ → ℝ) (T α ν M : ℝ)
    (φ : ℝ → Torus2 → V) :
    nlBlockNorm (yAct S) B (yKernel q p) χ T α ν M (fun t x => yInr (φ t x)) =
      nlBlockNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B p χ T α ν M φ := by
  let R : NoiseSpace 𝔤 V →L[ℝ] V :=
    ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).toContinuousLinearMap
  have hLeft : Function.LeftInverse R (yInr (𝔤 := 𝔤)) := fun _ => rfl
  refine nlBlockNorm_clm_comp hLeft (solBlockNorm_yInr S B T (α + 2) ν M)
    (K := p) (K' := yKernel q p) ?_ χ φ
  intro s y t x v
  change WithLp.toLp 2 (q s y t x 0, p s y t x v) =
    WithLp.toLp 2 ((0 : OneFormVal 𝔤), p s y t x v)
  rw [map_zero]

end Embeddings

section Norms

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal: the negative-regularity term of a single word is bounded by `modSolBlockNorm`.

The word is one summand of the `(a, m)` term of `modSolBlockNorm`. The proof uses
`List.single_le_sum`, `le_iSup`, `le_add_left` and
`ofReal (M^(a-α+m)) * ofReal (M^(-a+α-m)) = 1` for `0 < M`. -/
theorem timeRegWord_le_modSolBlockNorm
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {ϰ T α a M : ℝ} (hM : 0 < M) (ha : a ∈ Icc (-1 : ℝ) α)
    (φ : ℝ → Torus2 → E) (m : Fin 11) (w : List (Option (Fin 2)))
    (hw : w ∈ spaceTimeWords m) :
    timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B T φ w) ≤
      ENNReal.ofReal (M ^ (a - α + (m : ℕ))) * modSolBlockNorm act B ϰ T α M φ := by
  let wordNorm (v : List (Option (Fin 2))) : ℝ≥0∞ :=
    timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ)) (spaceTimeDerivativeWord act B T φ v)
  have hSum : wordNorm w ≤ ((spaceTimeWords m).map wordNorm).sum :=
    List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hWeighted : ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) * wordNorm w ≤
      modSolBlockNorm act B ϰ T α M φ := by
    unfold modSolBlockNorm
    refine (mul_le_mul_right hSum _).trans ?_
    apply le_add_left
    exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le m le_rfl))
  have hCancel : ENNReal.ofReal (M ^ (a - α + (m : ℕ))) *
      ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _), ← Real.rpow_add hM,
      show a - α + (m : ℕ) + (-a + α - (m : ℕ)) = (0 : ℝ) by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hCancel, one_mul] using
    mul_le_mul_right hWeighted (ENNReal.ofReal (M ^ (a - α + (m : ℕ))))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal: lowering the modified regularity from `β` to `α` gains the dyadic factor
`M^(α-β)`. This is the analogue of `solBlockNorm_mono_alpha` with an explicit gain.

Both sides have the same `IsParabolicC10On` guard; in the `⊤` case use `ENNReal.mul_top`, the
factor being positive by `hM`. Otherwise split `M^(α-m) = M^(α-β) M^(β-m)` and use
`ENNReal.mul_iSup`, `Icc (-1) α ⊆ Icc (-1) β` and `mul_add`. The hypothesis `hM` is needed:
for `M = 0` the factor is `0`. -/
theorem modSolBlockNorm_le_rpow_mul_modSolBlockNorm_of_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {ϰ T α β M : ℝ} (hM : 0 < M) (hαβ : α ≤ β) (φ : ℝ → Torus2 → E) :
    modSolBlockNorm act B ϰ T α M φ ≤
      ENNReal.ofReal (M ^ (α - β)) * modSolBlockNorm act B ϰ T β M φ := by
  have hWeight (x y : ℝ) (hxy : x = α - β + y) :
      ENNReal.ofReal (M ^ x) = ENNReal.ofReal (M ^ (α - β)) * ENNReal.ofReal (M ^ y) := by
    rw [hxy, Real.rpow_add hM, ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  unfold modSolBlockNorm
  rw [mul_add]
  apply add_le_add
  · by_cases hc : IsParabolicC10On act B T φ
    · simp only [solBlockNorm, ite_eq_left hc, ENNReal.mul_iSup]
      refine iSup_mono fun m => ?_
      rw [← mul_assoc, ← hWeight (α - (m : ℕ)) (β - (m : ℕ)) (by ring)]
    · have hFactor : ENNReal.ofReal (M ^ (α - β)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hM _)
      simp only [solBlockNorm, ite_eq_right hc, ENNReal.mul_top hFactor, le_rfl]
  · simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun a ha => iSup_le fun m => ?_
    have haβ : a ∈ Icc (-1 : ℝ) β := Icc_subset_Icc_right hαβ ha
    refine le_iSup_of_le a (le_iSup_of_le haβ (le_iSup_of_le m ?_))
    rw [← mul_assoc, ← hWeight (-a + α - (m : ℕ)) (-a + β - (m : ℕ)) (by ring)]

end Norms

namespace Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- TeX L8535–8555. Apply Fubini to the essential supremum bound on the
cylinder and recover the spatial L-infinity bound for almost every time. -/
theorem schauderAeSliceSup_le_jointSup {T : ℝ} (f : ℝ → Torus2 → E)
    (hf : schauderJointSup T f < ⊤) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), eLpNorm (f t) ⊤ volume ≤ schauderJointSup T f := by
  have hm : AEStronglyMeasurable (Function.uncurry f) (schauderCylinder T) :=
    aestronglyMeasurable_of_eLpNorm_ne_top hf.ne
  have hbound : ∀ᵐ z ∂schauderCylinder T, ‖Function.uncurry f z‖ₑ ≤ schauderJointSup T f :=
    ae_le_eLpNormEssSup.mono fun _ hz => hz.trans eLpNormEssSup_le_eLpNorm_top
  filter_upwards [hm.prodMk_left, Measure.ae_ae_of_ae_prod hbound] with t ht htbound
  change AEStronglyMeasurable (f t) volume at ht
  rw [eLpNorm_exponent_top ht]
  exact eLpNormEssSup_le_of_ae_enorm_bound htbound

omit [CompleteSpace E] in
/-- TeX L8398–8399 and L8535–8555. Integrability gives almost everywhere measurable
slices. Apply Fubini to the pointwise time supremum of their spatial norms. -/
theorem schauderJointSup_le_timeReg_zero {T : ℝ} (f : ℝ → Torus2 → E)
    (hf : Integrable (Function.uncurry f) (schauderCylinder T)) :
    schauderJointSup T f ≤ timeRegLrENorm T 0 ⊤ f := by
  let C := timeRegLrENorm T 0 ⊤ f
  let g := hf.aestronglyMeasurable.mk (Function.uncurry f)
  have hfg : Function.uncurry f =ᵐ[schauderCylinder T] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hbound : MeasurableSet {z | ‖g z‖ₑ ≤ C} :=
    measurableSet_le hg.enorm measurable_const
  have hjoint : ∀ᵐ z ∂schauderCylinder T, ‖g z‖ₑ ≤ C := by
    refine (Measure.ae_prod_iff_ae_ae hbound).2 ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
      measurableSet_Ioc, Measure.ae_ae_of_ae_prod hfg] with t ht heq
    have hslice : eLpNorm (f t) ⊤ volume ≤ C := by
      simp only [C, timeRegLrENorm, lt_self_iff_false, ite_false, ite_true]
      exact le_iSup_of_le t (le_iSup_of_le (Ioc_subset_Icc_self ht) le_rfl)
    filter_upwards [ae_le_eLpNormEssSup (f := f t) (μ := volume), heq] with x hx hfx
    change f t x = g (t, x) at hfx
    rw [← hfx]
    exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hslice)
  change eLpNorm (Function.uncurry f) ⊤ (schauderCylinder T) ≤ C
  rw [eLpNorm_congr_ae hfg, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound hjoint

/-- TeX L3567–3576 and L8557–8577. A zero temporal norm forces zero slices
at order zero. At negative order use the primitive at a countable dense
set of times, continuity of almost every time primitive, and uniqueness of its density. -/
theorem schauderAeZero_of_timeReg_eq_zero {T a : ℝ} {r : ℝ≥0∞} (hT : 0 < T)
    (ha : -1 < a) (ha' : a ≤ 0) (hr : 1 ≤ r) {f : ℝ → Torus2 → E}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T))
    (hzero : timeRegLrENorm T a r f = 0) :
    Function.uncurry f =ᵐ[schauderCylinder T] 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let g := hf.aestronglyMeasurable.mk (Function.uncurry f)
  have hfg : Function.uncurry f =ᵐ[μ.prod volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hgzero : MeasurableSet {z | g z = 0} := by
    simpa only [preimage, mem_singleton_iff, enorm_eq_zero] using
      hg.enorm (measurableSet_singleton 0)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  refine hfg.trans ((Measure.ae_prod_iff_ae_ae hgzero).2 ?_)
  by_cases hneg : a ∈ Ioo (-1 : ℝ) 0
  · have hint : ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) :=
      hf.prod_left_ae
    let P (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
    rw [timeRegLrENorm, ite_eq_left hneg.2, ite_eq_left ⟨hf.aestronglyMeasurable, hint⟩] at hzero
    have hsup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (P t) r volume) = 0 := by
      change timeHolderLrENorm T (1 + a) r P = 0 at hzero
      exact (add_eq_zero.mp hzero).1
    have hrat : ∀ᵐ x ∂(volume : Measure Torus2),
        ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → P q x = 0 := by
      refine eventually_countable_forall.2 fun q => ?_
      by_cases hq : (q : ℝ) ∈ Icc 0 T
      · have hle : eLpNorm (P q) r volume ≤ ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (P t) r volume :=
          le_iSup_of_le (q : ℝ) (le_iSup_of_le hq le_rfl)
        have hnorm : eLpNorm (P q) r volume = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hsup)
        exact ((eLpNorm_eq_zero_iff hr0).1 hnorm).mono fun _ hx _ => hx
      · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
    have hIcc : (Icc (0 : ℝ) T).Nontrivial :=
      ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
    have hdense : closure (Icc (0 : ℝ) T ∩ range Rat.cast) = Icc 0 T :=
      (closure_ordConnected_inter_rat ordConnected_Icc hIcc).trans isClosed_Icc.closure_eq
    have hswap : ∀ᵐ z ∂(volume : Measure Torus2).prod μ,
        f z.2 z.1 = g (z.2, z.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
    apply (Measure.ae_ae_comm (p := fun t x => g (t, x) = 0) hgzero).2
    filter_upwards [hint, hrat, Measure.ae_ae_of_ae_prod hswap] with x hxint hxrat hxeq
    have hxinterval : IntervalIntegrable (fun s => f s x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hxint
    have hleft : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hcont : ContinuousOn (fun t => P t x) (Icc 0 T) := by
      rw [← uIcc_of_le hT.le] at hleft ⊢
      exact intervalIntegral.continuousOn_primitive_interval' hxinterval hleft
    have hclosed : IsClosed {t ∈ Icc (0 : ℝ) T | P t x = 0} :=
      isClosed_Icc.isClosed_eq hcont continuousOn_const
    have hxzero : ∀ t ∈ Icc (0 : ℝ) T, P t x = 0 := by
      intro t ht
      have hsub : Icc (0 : ℝ) T ∩ range Rat.cast ⊆ {v ∈ Icc (0 : ℝ) T | P v x = 0} := by
        rintro _ ⟨hq, q, rfl⟩
        exact ⟨hq, hxrat q hq⟩
      exact (closure_minimal hsub hclosed (hdense.symm ▸ ht)).2
    -- The primitive is locally zero at interior times, so its derivative vanishes.
    have hderiv := ae_restrict_of_ae (s := Ioc 0 T) hxinterval.ae_hasDerivAt_integral
    have hne : ∀ᵐ t ∂μ, t ≠ T :=
      ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T)
    filter_upwards [hderiv, hne, ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
      measurableSet_Ioc, hxeq] with t htderiv htne ht htx
    have hloc : (fun v => P v x) =ᶠ[𝓝 t] fun _ => (0 : E) := by
      filter_upwards [Ioo_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htne)] with v hv
      exact hxzero v (Ioo_subset_Icc_self hv)
    rw [uIcc_of_le hT.le] at htderiv
    have hd := htderiv (Ioc_subset_Icc_self ht) 0 hleft
    exact htx.symm.trans (hd.unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hloc))
  · have ha0 : a = 0 := le_antisymm ha' (le_of_not_gt fun h => hneg ⟨ha, h⟩)
    rw [ha0, timeRegLrENorm, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl] at hzero
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
      measurableSet_Ioc, Measure.ae_ae_of_ae_prod hfg] with t ht heq
    have hle : eLpNorm (f t) r volume ≤ ⨆ s ∈ Icc (0 : ℝ) T, eLpNorm (f s) r volume :=
      le_iSup_of_le t (le_iSup_of_le (Ioc_subset_Icc_self ht) le_rfl)
    have hnorm : eLpNorm (f t) r volume = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
    filter_upwards [heq, (eLpNorm_eq_zero_iff hr0).1 hnorm] with x hfx hx
    exact hfx.symm.trans hx

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

omit [CompleteSpace E] in
/-- TeX L8541–8546, L8570–8577 and L8392–8394. Fubini gives almost everywhere
zero spatial slices. Spatial continuity and full support give pointwise
zero on those slices, so the chosen covariant derivative is zero there. -/
theorem schauderAeZero_spatialInput (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : schauderSliceC1 T f) (hzero : Function.uncurry f =ᵐ[schauderCylinder T] 0) (i : Fin 2) :
    Function.uncurry (schauderSpatialInput act B i f) =ᵐ[schauderCylinder T] 0 := by
  have htimes : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), f t = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
      measurableSet_Ioc, Measure.ae_ae_eq_curry_of_prod hzero] with t ht hslice
    exact Measure.eq_of_ae_eq hslice
      (continuous_of_continuous_comp_torusProj (hf t ht).continuous) continuous_zero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae htimes] with z hz
  change covD act (B z.1) i (f z.1) z.2 = 0
  simp [hz, covD, torusPartial]

section Trichotomy

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L10162–10167, L10196–10200 and L10224–10228. Select a word in the
block supremum. Outside the parabolic class the right side is top. -/
theorem weightedWordSup_le_scaled_solBlockNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α η M : ℝ} (hM : 0 < M) (f : ℝ → Torus2 → E)
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
    weightedWordSup act B T η f w ≤ ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) *
      solBlockNorm act B T α η M f := by
  -- Retain the reviewed finite-dimensionality instance in the declaration.
  have _reviewedInstance : FiniteDimensional ℝ 𝔤 := inferInstance
  let m : Fin 11 := ⟨parabolicOrder w, Nat.lt_succ_of_le hw⟩
  have hmem : w ∈ spaceTimeWords m := (mem_spaceTimeWords_iff m w).2 rfl
  have hword := weightedWordSup_le_solBlockNorm (act := act) (B := B) (T := T) α η M f m hmem
  have hcancel : ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) *
      ENNReal.ofReal (M ^ (α - (m : ℕ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _), ← Real.rpow_add hM]
    change ENNReal.ofReal (M ^ ((-α + (parabolicOrder w : ℝ)) +
      (α - (parabolicOrder w : ℝ)))) = 1
    rw [add_comm (-α), ← sub_eq_add_neg, ← neg_sub α, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul] using
    mul_le_mul_right hword (ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))))

/-- Internal, TeX L10162–10167 and L10224–10228. Pass from the guarded nonlinear norm
to the Duhamel output and retain only the desired word. -/
theorem weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (P : OperatorKernel Y) (χ : ℝ → ℝ) {T α η K : ℝ}
    (hK : 0 < K) (f : ℝ → Torus2 → Y) (w : List (Option (Fin 2)))
    (hw : parabolicOrder w ≤ 10) :
    weightedWordSup (yAct S) B T η (dyadicDuhamel P χ K f) w ≤
      ENNReal.ofReal (K ^ (-(α + 2) + (parabolicOrder w : ℝ))) *
        nlBlockNorm (yAct S) B P χ T α η K f := by
  by_cases htop : nlBlockNorm (yAct S) B P χ T α η K f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hK _))]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn P χ α η K (integrableOn_of_nlBlockNorm_ne_top htop)]
    exact weightedWordSup_le_scaled_solBlockNorm (yAct S) B hK (dyadicDuhamel P χ K f) w hw

/-- Internal, TeX L10162–10167 and L10226–10236. A positive-scale zero block norm
forces the value and first covariant derivative to vanish on the positive cylinder. -/
theorem eq_zero_on_Ioc_of_solBlockNorm_eq_zero
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η M : ℝ}
    (hM : 0 < M) (f : ℝ → Torus2 → Y) (hf : solBlockNorm (yAct S) B T α η M f = 0) :
    ∀ t ∈ Ioc (0 : ℝ) T, f t = 0 ∧ ∀ i : Fin 2, covD (yAct S) (B t) i (f t) = 0 := by
  intro t ht
  have hweight : ENNReal.ofReal (t ^ (-η / 2)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos ht.1 _)
  have hword (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (x : Torus2) :
      spaceTimeDerivativeWord (yAct S) B T f w t x = 0 := by
    have hbound :=
      weightedWordSup_le_scaled_solBlockNorm (yAct S) B (T := T) (α := α) (η := η) hM f w hw
    rw [hf, mul_zero] at hbound
    have hpoint : ENNReal.ofReal (t ^ (-η / 2)) *
        ‖spaceTimeDerivativeWord (yAct S) B T f w t x‖ₑ ≤
          weightedWordSup (yAct S) B T η f w :=
      le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl))
    have hzero := nonpos_iff_eq_zero.mp (hpoint.trans hbound)
    exact enorm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hweight)
  refine ⟨funext (hword [] (by decide)), fun i => funext (hword [some i] ?_)⟩
  change 1 ≤ 10
  decide

end Trichotomy

end Proofs

end YangMillsGlobal

