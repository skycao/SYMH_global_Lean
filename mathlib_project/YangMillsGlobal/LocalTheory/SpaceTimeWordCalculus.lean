module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.BackwardKernelEquation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Space-time words and cutoff rules

Internal helpers for issue #105 from `Yang-Mills_Global.tex` rev `54eeb35`,
L2488–2489, L2550–2556 and L8704–8706.

The section `DyadicMixedRows` shows that mixed kernel rows of the dyadic kernel vanish off the
closed lag window (L8459, L8543–8551).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## GB1–GB2: smooth blocks and the time cutoff (finite norm algebra) -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hasDerivWithinAt_spaceTimeSlice {T : ℝ} {u : ℝ → Torus2 → E}
    (hu : DifferentiableOn ℝ (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) (y : Fin 2 → ℝ) :
    HasDerivWithinAt (fun s => u s (torusProj y))
      (fderivWithin ℝ (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
        (Ioc 0 T ×ˢ univ) (t, y) (1, 0)) (Ioc 0 T) t := by
  have hline : HasDerivAt (fun s => (s, y)) (1, 0) t := by
    simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
  have hmaps : MapsTo (fun s => (s, y)) (Ioc 0 T) (Ioc 0 T ×ˢ univ) :=
    fun s hs => ⟨hs, mem_univ y⟩
  exact (hu (t, y) ⟨ht, mem_univ y⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
    hline.hasDerivWithinAt hmaps

/-- Internal (GB1a, L2550–2556 and A1): if `B` and `φ` are `C^∞` on `(0, T] × 𝕋²` (through the
covering map), every space-time word of `φ` is `C^∞` there. Induction on the word: a spatial
letter is `covD` (smooth in `(t, ξ)` by `contDiffOn_covariantDerivativeWord`-type arguments,
`torusPartial_torusProj`), the letter `∂_t` is `derivWithin` over `Ioc 0 T`, which equals the
partial `t`-derivative of the lift on `Ioc 0 T ×ˢ univ` (`UniqueDiffOn` of `Ioc 0 T`; at `t = T`
the one-sided derivative). About 120 lines.

Proof note: true as stated (vacuous only if `T ≤ 0`). `contDiffOn_covariantDerivativeWord`
(`Heat/IteratedCovariantKernelGradients.lean:122`) is stated on closed slabs `Icc a b`; cover
`Ioc 0 T` by the relatively open pieces `Ioi a ∩ Ioc 0 T` (`contDiffOn_of_locally_contDiffOn`).
The time letter is `fderivWithin (Ioc 0 T ×ˢ univ) · (1, 0)` of the lift
(`ContDiffOn.fderivWithin` with `(uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ`). -/
theorem contDiffOn_spaceTimeDerivativeWord (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {φ : ℝ → Torus2 → E}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => spaceTimeDerivativeWord act B T φ w p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
  induction w with
  | nil => exact hφ
  | cons a w ih =>
      let u := spaceTimeDerivativeWord act B T φ w
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
        (Ioc 0 T ×ˢ univ) at ih
      cases a with
      | none =>
          have hD := ih.fderivWithin (m := (⊤ : ℕ∞))
            ((uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ) (by simp)
          apply ((ContinuousLinearMap.apply ℝ E (1, 0)).contDiff.comp_contDiffOn hD).congr
          rintro ⟨t, y⟩ hty
          exact (hasDerivWithinAt_spaceTimeSlice (ih.differentiableOn (by simp))
            hty.1 y).derivWithin (uniqueDiffOn_Ioc 0 T t hty.1)
      | some i =>
          have hpart : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : ℝ × (Fin 2 → ℝ) => torusPartial i (u p.1) (torusProj p.2))
              (Ioc 0 T ×ˢ univ) := by
            apply contDiffOn_of_locally_contDiffOn
            intro p hp
            have ht : 0 < p.1 := hp.1.1
            let a := p.1 / 2
            have ha : 0 < a := half_pos ht
            have hat : a < p.1 := half_lt_self ht
            have haT : a < T := hat.trans_le hp.1.2
            refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hat, mem_univ _⟩, ?_⟩
            have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
              fun q hq => ⟨⟨ha.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
            have hslab := contDiffOn_torusPartial haT
              (m := (⊤ : ℕ∞)) (f := u) (by simpa using ih.mono hsub) i
            exact hslab.mono fun q hq => ⟨⟨hq.2.1.le, hq.1.1.2⟩, hq.1.2⟩
          have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
          exact hpart.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi).clm_apply ih)

private theorem continuousOn_of_spaceTimeLift {F : Type*} [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ × Torus2 → F}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f (q.1, torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn f (I ×ˢ univ) := by
  let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hπ.restrictPreimage (I ×ˢ univ)).continuous_comp_iff.mp
  exact continuousOn_iff_continuous_domRestrict.mp hf

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_spaceTimeSlice {T : ℝ} {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) (i : Fin 2) :
    DifferentiableAt ℝ (fun τ : ℝ => u t (x + Pi.single i (τ : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hline (s : ℝ) : torusProj (y + s • Pi.single i 1) =
      torusProj y + Pi.single i (s : AddCircle (2 * Real.pi)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [torusProj]
    · simp [torusProj, hj]
  have hdiff := (contDiff_torus_slice hu ht).differentiable (by simp)
  have hcurve : Differentiable ℝ (fun s : ℝ => y + s • Pi.single i (1 : ℝ)) := by
    fun_prop
  have h : DifferentiableAt ℝ (fun s : ℝ => u t (torusProj (y + s • Pi.single i 1))) 0 :=
    (hdiff.comp hcurve) 0
  simpa only [hline] using h

/-- Internal (GB1b, A1): a field that is `C^∞` on `(0, T] × 𝕋²` is in the parabolic `C¹⁰` class,
so its `solBlockNorm` is the supremum expression (not the guard value `⊤`). From
`contDiffOn_spaceTimeDerivativeWord` (continuity of the uncurried word through
`continuous_of_continuous_comp_torusProj`-type descent; differentiability within `Ioc 0 T` and
along the coordinate lines). About 60 lines.

Proof note: true. `continuous_of_continuous_comp_torusProj` is for `Torus2` only; the
needed descent on `ℝ × Torus2` is the 9-line *private* `continuousOn_of_torusLift`
(`YMFlow/FlatHeat/Duhamel.lean:120`, via `IsOpenQuotientMap.id.prodMap
torusProj_isOpenQuotientMap` and `restrictPreimage`); copy that pattern. The `∂_i` clause: compose
the lift with `τ ↦ (t, ξ + τ • Pi.single i 1)` (`torusProj` of it is `x + Pi.single i ↑τ`). -/
theorem isParabolicC10On_of_contDiffOn (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {φ : ℝ → Torus2 → E}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) :
    IsParabolicC10On act B T φ := by
  intro w _
  let u := spaceTimeDerivativeWord act B T φ w
  have hu := contDiffOn_spaceTimeDerivativeWord act hB hφ w
  refine ⟨continuousOn_of_spaceTimeLift hu.continuousOn, ?_, ?_⟩
  · intro _ t ht x
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    exact (hasDerivWithinAt_spaceTimeSlice (hu.differentiableOn (by simp))
      ht y).differentiableWithinAt
  · intro _ t ht x i
    exact differentiableAt_spaceTimeSlice (u := u) hu ht x i

private theorem sum_spaceTimeTerms_eq_finset {α M : Type*} [AddCommMonoid M]
    (terms : List α) (f : α → M) :
    (terms.map f).sum = ∑ k : Fin terms.length, f terms[k] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covD_spaceTime_finsetSum (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) {ι : Type*} (s : Finset ι)
    (f : ι → Torus2 → E)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun r : ℝ =>
      f k (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) :
    covD act A i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, covD act A i (f k) x := by
  simp only [covD, torusPartial, deriv_fun_sum hf, map_sum, Finset.sum_add_distrib]

private theorem spaceTimeWord_smul_expansion (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {φ : ℝ → Torus2 → E}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (w : List (Option (Fin 2))) :
    ∃ terms : List (ℕ × List (Option (Fin 2))), terms.length ≤ 2 ^ w.length ∧
      (∀ p ∈ terms, 2 * p.1 + parabolicOrder p.2 = parabolicOrder w) ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        spaceTimeDerivativeWord act B T (fun s y => g s • φ s y) w t x =
          (terms.map fun p => iteratedDeriv p.1 g t •
            spaceTimeDerivativeWord act B T φ p.2 t x).sum := by
  let W := spaceTimeDerivativeWord act B T φ
  have hW (u : List (Option (Fin 2))) := contDiffOn_spaceTimeDerivativeWord act hB hφ u
  induction w with
  | nil =>
      refine ⟨[(0, [])], by simp, ?_, ?_⟩
      · simp
      · simp [spaceTimeDerivativeWord, iteratedDeriv_zero]
  | cons a w ih =>
      obtain ⟨terms, hlen, horder, hexp⟩ := ih
      let keep := terms.map fun p => (p.1, a :: p.2)
      cases a with
      | some i =>
          refine ⟨keep, ?_, ?_, ?_⟩
          · simpa [keep, pow_succ] using hlen.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
          · intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            have := horder q hq
            simp only [parabolicOrder_cons, Option.elim_some]
            omega
          · intro t ht x
            have hEq : spaceTimeDerivativeWord act B T (fun s y => g s • φ s y) w t =
                fun y => ∑ k : Fin terms.length,
                  iteratedDeriv terms[k].1 g t • W terms[k].2 t y :=
              funext fun y => (hexp t ht y).trans (sum_spaceTimeTerms_eq_finset terms _)
            have hdiff (k : Fin terms.length) (_ : k ∈ Finset.univ) :
                DifferentiableAt ℝ (fun r : ℝ => iteratedDeriv terms[k].1 g t •
                  W terms[k].2 t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0 :=
              (differentiableAt_spaceTimeSlice (hW terms[k].2) ht x i).const_smul _
            simp only [spaceTimeDerivativeWord, hEq, keep, List.map_map, Function.comp_apply,
              sum_spaceTimeTerms_eq_finset]
            rw [covD_spaceTime_finsetSum act (B t) i x Finset.univ _ hdiff]
            apply Finset.sum_congr rfl
            intro k _
            have hsmul : (fun y => iteratedDeriv terms[k].1 g t • W terms[k].2 t y) =
                iteratedDeriv terms[k].1 g t • W terms[k].2 t := rfl
            rw [hsmul]
            have h := spaceTimeDerivativeWord_smul (act := act) (B := B) (T := T)
              (iteratedDeriv terms[k].1 g t) (W terms[k].2) [some i]
            simpa only [spaceTimeDerivativeWord, Pi.smul_apply, W] using congrFun (congrFun h t) x
      | none =>
          let drop := terms.map fun p => (p.1 + 1, p.2)
          refine ⟨keep ++ drop, ?_, ?_, ?_⟩
          · simp only [keep, drop, List.length_append, List.length_map, List.length_cons, pow_succ]
            omega
          · intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              have := horder q hq
              simp only [parabolicOrder_cons, Option.elim_none]
              omega
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              have := horder q hq
              simp only [parabolicOrder_cons, Option.elim_none]
              omega
          · intro t ht x
            have hunique := uniqueDiffOn_Ioc 0 T t ht
            have hEq : EqOn
                (fun s => spaceTimeDerivativeWord act B T (fun s y => g s • φ s y) w s x)
                (fun s => ∑ k : Fin terms.length, iteratedDeriv terms[k].1 g s • W terms[k].2 s x)
                (Ioc 0 T) :=
              fun s hs => (hexp s hs x).trans (sum_spaceTimeTerms_eq_finset terms _)
            obtain ⟨y, rfl⟩ := torusProj_surjective x
            have hterm (p : ℕ × List (Option (Fin 2))) :
                HasDerivWithinAt (fun s => iteratedDeriv p.1 g s • W p.2 s (torusProj y))
                  (iteratedDeriv p.1 g t • W (none :: p.2) t (torusProj y) +
                    iteratedDeriv (p.1 + 1) g t • W p.2 t (torusProj y)) (Ioc 0 T) t := by
              have hj : (p.1 : ℕ∞ω) < (⊤ : ℕ∞) := by exact_mod_cast ENat.natCast_lt_top p.1
              have hg' := (hg.differentiable_iteratedDeriv p.1 hj t).hasDerivAt
              have hW' := (hasDerivWithinAt_spaceTimeSlice ((hW p.2).differentiableOn (by simp))
                ht y).differentiableWithinAt.hasDerivWithinAt
              simpa only [iteratedDeriv_succ, W, spaceTimeDerivativeWord] using
                hg'.hasDerivWithinAt.fun_smul hW'
            have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
              (fun (k : Fin terms.length) (_ : k ∈ Finset.univ) => hterm terms[k])
            simp only [spaceTimeDerivativeWord, keep, drop, List.map_append, List.sum_append,
              List.map_map, Function.comp_apply, sum_spaceTimeTerms_eq_finset]
            rw [derivWithin_congr hEq (hEq ht), hsum.derivWithin hunique, Finset.sum_add_distrib]
            rfl

/-- Internal (GB2a, Leibniz rule in time for a scalar time factor, L8704–8706): for `g` smooth on
`ℝ` and `φ` smooth on `(0, T] × 𝕋²`, a space-time word of `g(t) φ(t, x)` of parabolic order `m`
is a sum over the subsets of its time letters; removing `j` of them leaves a word of order
`m − 2j` (in `spaceTimeWords (m − 2j)`, each at most `2^{|w|}` times), times `g^{(j)}(t)`.
Spatial letters commute with the scalar factor (`covD` is linear). About 150 lines.

Proof note: true. Expansion `∇^w(gφ) = Σ_{S ⊆ time letters} g^{(|S|)} ∇^{w∖S} φ`, valid on all of
`Ioc 0 T` (needed, since the outer `derivWithin` sees a neighbourhood);
`2^{#time letters} ≤ 2^{|w|}` bounds the multiplicity of each `w'`
(and `w∖S ∈ spaceTimeWords (m − 2|S|)` by `mem_spaceTimeWords_iff`,
`LocalTheory/WeightedSpaces.lean:281`). Additivity of `covD` after a time
letter needs differentiability of both summands in `x` (from GB1a). Existing building blocks:
`spaceTimeDerivativeWord_smul/_add` (`LocalTheory/SolutionNorms.lean:73,101`); the block of the
frozen anchors matches `fun s y => g s • φ s y` with `g = dyadicCutoffN χ (2 ^ j)`
(checked below). -/
theorem norm_spaceTimeDerivativeWord_smul_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {φ : ℝ → Torus2 → E}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (w : List (Option (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖spaceTimeDerivativeWord act B T (fun s y => g s • φ s y) w t x‖ ≤
      2 ^ w.length * ∑ j ∈ Finset.range (parabolicOrder w / 2 + 1),
        |iteratedDeriv j g t| *
          ((spaceTimeWords (parabolicOrder w - 2 * j)).map fun w' =>
            ‖spaceTimeDerivativeWord act B T φ w' t x‖).sum := by
  obtain ⟨terms, hlen, horder, hEq⟩ := spaceTimeWord_smul_expansion act hB hφ hg w
  let d (u : List (Option (Fin 2))) := ‖spaceTimeDerivativeWord act B T φ u t x‖
  let m := parabolicOrder w
  let F (j : ℕ) := |iteratedDeriv j g t| * ((spaceTimeWords (m - 2 * j)).map d).sum
  let S := ∑ j ∈ Finset.range (m / 2 + 1), F j
  have hd (k : ℕ) : ∀ a ∈ (spaceTimeWords k).map d, 0 ≤ a := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg _
  have hF (j : ℕ) : 0 ≤ F j :=
    mul_nonneg (abs_nonneg _) (List.sum_nonneg (hd _))
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hF j
  have hterm (p : ℕ × List (Option (Fin 2))) (hp : p ∈ terms) :
      ‖iteratedDeriv p.1 g t • spaceTimeDerivativeWord act B T φ p.2 t x‖ ≤ S := by
    have ho : 2 * p.1 + parabolicOrder p.2 = m := horder p hp
    have hu : p.2 ∈ spaceTimeWords (m - 2 * p.1) :=
      (mem_spaceTimeWords_iff _ _).2 (by omega)
    have hj : p.1 ∈ Finset.range (m / 2 + 1) := Finset.mem_range.mpr (by omega)
    calc
      _ = |iteratedDeriv p.1 g t| * d p.2 := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ F p.1 := mul_le_mul_of_nonneg_left
        (List.single_le_sum (hd _) _ (List.mem_map_of_mem hu)) (abs_nonneg _)
      _ ≤ S := Finset.single_le_sum (fun j _ => hF j) hj
  rw [hEq t ht x, sum_spaceTimeTerms_eq_finset]
  change _ ≤ 2 ^ w.length * S
  calc
    _ ≤ ∑ k : Fin terms.length,
          ‖iteratedDeriv terms[k].1 g t • spaceTimeDerivativeWord act B T φ terms[k].2 t x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : Fin terms.length, S :=
      Finset.sum_le_sum fun k _ => hterm terms[k] (List.getElem_mem _)
    _ = (terms.length : ℝ) * S := by simp [nsmul_eq_mul]
    _ ≤ 2 ^ w.length * S := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hS

end Smooth

/-- Internal (GB2b, L2488–2489): `|∂_t^j χ_N(t)| ≤ C_j N^{2j}`; `χ_N = χ(N² ·)`
(`iteratedDeriv_comp_const_mul`-type chain rule) and `χ^{(j)}` is continuous with compact
support (`HasCompactSupport.iteratedDeriv`, `Continuous.bounded_above_of_compact_support`).
About 30 lines.

Proof note: true for all real `N`, `t` (`N = 0`: `χ(0) = 0` by the support). The cited
`HasCompactSupport.iteratedDeriv` does not exist in this Mathlib; use
`HasCompactSupport.iteratedFDeriv` (`ContDiff/FTaylorSeries.lean:872`) with
`norm_iteratedFDeriv_eq_norm_iteratedDeriv`, and `ContDiff.continuous_iteratedDeriv`. -/
theorem exists_abs_iteratedDeriv_dyadicCutoffN_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N t : ℝ, |iteratedDeriv j (dyadicCutoffN χ N) t| ≤ C * (N ^ 2) ^ j := by
  have hs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    hχ.2.2.1
  obtain ⟨C, hC, hbound⟩ := hs.exists_bound_iteratedFDeriv hχ.1 j
  have hbound' (s : ℝ) : |iteratedDeriv j χ s| ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      using hbound j le_rfl s
  refine ⟨C, hC, fun N t => ?_⟩
  change |iteratedDeriv j (fun s => χ (N ^ 2 * s)) t| ≤ _
  rw [iteratedDeriv_comp_const_mul (hχ.1.of_le (by simp)), abs_mul,
    abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound' _) (by positivity)

/-- Internal: time derivatives of the regulator on the lag window.

`iteratedDeriv_comp_const_mul` gives `ε^(-2d) ρ^(d)(ε^(-2) τ)`. For `d ≥ 1`, `ρ^(d)` vanishes on
`[0,1] ∪ [2,∞)` (local constancy and continuity at the endpoints), so a nonzero value forces
`ε^(-2) < 2/τ ≤ 128 N²`. The constant comes from the class bound for `d ≤ 20`, and from the
compact support of `ρ₀^(d)` on `[0,∞)` otherwise. The case `d = 0` is the range clause. The
guard `d ≤ 20 ∨ ρ = ρ₀` matches the anchor guard `k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀`, which allows at
most 6 time letters. The intended consumer is `lemma:qB-mixed-all-derivatives`. -/
theorem exists_iteratedDeriv_rhoEps_le_on_lag_window (d : ℕ)
    (ρ₀ : ℝ → ℝ) (hρ₀ : ρ₀ ∈ mollifierClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ mollifierClass, (d ≤ 20 ∨ ρ = ρ₀) →
      ∀ {ε N τ : ℝ}, 0 < ε → 0 < N → 1 / (64 * N ^ 2) ≤ τ →
        |iteratedDeriv d (rhoEps ρ ε) τ| ≤ C * (N ^ 2) ^ d := by
  cases d with
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro ρ hρ _ ε N τ hε hN hτ
      have hτpos : 0 < τ := (show 0 < 1 / (64 * N ^ 2) by positivity).trans_le hτ
      have hρrange := hρ.2.1 (ε ^ (-2 : ℤ) * τ) (mul_nonneg (zpow_pos hε _).le hτpos.le)
      simpa only [iteratedDeriv_zero, rhoEps, pow_zero, mul_one, abs_of_nonneg hρrange.1]
        using hρrange.2
  | succ d =>
      have hbound : ∃ M : ℝ, 0 < M ∧ ∀ ρ ∈ mollifierClass, (d + 1 ≤ 20 ∨ ρ = ρ₀) →
          ∀ s ∈ Icc (1 : ℝ) 2, |iteratedDeriv (d + 1) ρ s| ≤ M := by
        by_cases hd : d + 1 ≤ 20
        · refine ⟨Nat.factorial 1000, by exact_mod_cast Nat.factorial_pos 1000, ?_⟩
          intro ρ hρ _ s hs
          exact hρ.2.2.2.2.2 _ hd s (zero_le_one.trans hs.1)
        · have hcont := hρ₀.1.continuous_iteratedDeriv (d + 1) (by simp)
          obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
            hcont.continuousOn
          refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
          intro ρ _ hguard s hs
          rw [hguard.resolve_left hd, ← Real.norm_eq_abs]
          exact (hM s hs).trans (le_max_right _ _)
      obtain ⟨M, hM, hbound⟩ := hbound
      refine ⟨M * 128 ^ (d + 1), by positivity, ?_⟩
      intro ρ hρ hguard ε N τ hε hN hτ
      have hρd : ContDiff ℝ (d + 1 : ℕ) ρ := hρ.1.of_le (by simp)
      have hvanishes {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {b : ℝ}
          (hb : EqOn ρ (fun _ => b) s) :
          EqOn (iteratedDeriv (d + 1) ρ) (fun _ => 0) s := by
        intro t ht
        rw [← iteratedDerivWithin_eq_iteratedDeriv hs hρd.contDiffAt ht,
          iteratedDerivWithin_congr hb ht]
        simp [iteratedDerivWithin_const]
      let a := ε ^ (-2 : ℤ)
      have ha : 0 < a := zpow_pos hε _
      have hden : 0 < 64 * N ^ 2 := by positivity
      have hτpos : 0 < τ := (one_div_pos.mpr hden).trans_le hτ
      change |iteratedDeriv (d + 1) (fun s => ρ (a * s)) τ| ≤ _
      rw [iteratedDeriv_comp_const_mul hρd]
      change |a ^ (d + 1) * iteratedDeriv (d + 1) ρ (a * τ)| ≤ _
      by_cases hsmall : a * τ ≤ 1
      · rw [hvanishes (uniqueDiffOn_Icc zero_lt_one) hρ.2.2.1
          ⟨(mul_pos ha hτpos).le, hsmall⟩]
        simp only [mul_zero, abs_zero]
        positivity
      by_cases hlarge : 2 ≤ a * τ
      · rw [hvanishes (uniqueDiffOn_Ici 2) hρ.2.2.2.2.1 hlarge]
        simp only [mul_zero, abs_zero]
        positivity
      have hs : a * τ ∈ Icc (1 : ℝ) 2 := ⟨le_of_not_ge hsmall, le_of_not_ge hlarge⟩
      have hlag : 1 ≤ τ * (64 * N ^ 2) := (div_le_iff₀ hden).mp hτ
      have haN : a ≤ 128 * N ^ 2 := by
        have hmul : a * τ ≤ (128 * N ^ 2) * τ := hs.2.trans (by nlinarith only [hlag])
        exact le_of_mul_le_mul_right hmul hτpos
      rw [abs_mul, abs_of_nonneg (pow_nonneg ha.le _)]
      calc
        _ ≤ (128 * N ^ 2) ^ (d + 1) * M :=
          mul_le_mul (pow_le_pow_left₀ ha.le haN _) (hbound ρ hρ hguard _ hs)
            (abs_nonneg _) (by positivity)
        _ = (M * 128 ^ (d + 1)) * (N ^ 2) ^ (d + 1) := by rw [mul_pow]; ring

namespace Proofs

section DyadicMixedRows

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
private theorem spaceTimeDerivativeWord_congr_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    {U : Set ℝ} {W : Set Torus2} (hU : IsOpen U) (hW : IsOpen W)
    {φ ψ : ℝ → Torus2 → F}
    (h : ∀ r ∈ U, r ∈ Ioc 0 T → ∀ z ∈ W, φ r z = ψ r z)
    (w : List (Option (Fin 2))) :
    ∀ r ∈ U, r ∈ Ioc 0 T → ∀ z ∈ W,
      spaceTimeDerivativeWord act B T φ w r z = spaceTimeDerivativeWord act B T ψ w r z := by
  induction w with
  | nil => exact h
  | cons letter w ih =>
      intro r hr hrT z hz
      cases letter with
      | none =>
          have htime :
              (fun a => spaceTimeDerivativeWord act B T φ w a z) =ᶠ[𝓝[Ioc 0 T] r]
                (fun a => spaceTimeDerivativeWord act B T ψ w a z) := by
            filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hr),
              eventually_mem_nhdsWithin] with a ha haT
            exact ih a ha haT z hz
          exact htime.derivWithin_eq_of_mem hrT
      | some j =>
          have hspace : spaceTimeDerivativeWord act B T φ w r =ᶠ[𝓝 z]
              spaceTimeDerivativeWord act B T ψ w r := by
            filter_upwards [hW.mem_nhds hz] with b hb
            exact ih r hr hrT b hb
          simp only [spaceTimeDerivativeWord, covD, torusPartial_congr_of_eventuallyEq hspace j,
            hspace.eq_of_nhds]

omit [FiniteDimensional ℝ 𝔤] in
private theorem mixedKernelRow_congr_open_rectangle (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {K L : OperatorKernel E} {T s t : ℝ} {y x : Torus2}
    {Us Ut : Set ℝ} {Wy Wx : Set Torus2}
    (hUs : IsOpen Us) (hUt : IsOpen Ut) (hWy : IsOpen Wy) (hWx : IsOpen Wx)
    (hK : ∀ a ∈ Us, ∀ b ∈ Wy, ∀ r ∈ Ut, ∀ z ∈ Wx, K a b r z = L a b r z)
    (hsU : s ∈ Us) (htU : t ∈ Ut) (hy : y ∈ Wy) (hx : x ∈ Wx)
    (hsT : s ∈ Ioc 0 T) (htT : t ∈ Ioc 0 T)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ) :
    mixedKernelRow act B K T w v d s y t x = mixedKernelRow act B L T w v d s y t x := by
  have hterminal (a : ℝ) (ha : a ∈ Us) (b : Torus2) (hb : b ∈ Wy) :
      spaceTimeDerivativeWord (kernelTerminalAction act) B T (K a b) w t x =
        spaceTimeDerivativeWord (kernelTerminalAction act) B T (L a b) w t x :=
    spaceTimeDerivativeWord_congr_open (kernelTerminalAction act) hUt hWx
      (fun r hr _ z hz => hK a ha b hb r hr z hz) w t htU htT x hx
  exact spaceTimeDerivativeWord_congr_open (kernelSourceAction act) hUs hWy
    (fun a ha _ b hb => hterminal a ha b hb) _ s hsU hsT y hy

omit [FiniteDimensional ℝ 𝔤] in
/-- TeX L8459 and L8543–8551. Off the closed lag window, the multiplier vanishes
on a neighborhood and every stage of the mixed word is zero there. -/
theorem mixedKernelRow_dyadicKernel_eq_zero_of_lag_not_mem (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {K : OperatorKernel E} {T s t N : ℝ}
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hN : 0 < N)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hgap : t - s ∉ Icc ((64 : ℝ)⁻¹ * (N ^ 2)⁻¹) (64 * (N ^ 2)⁻¹))
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ) (y x : Torus2) :
    mixedKernelRow act B ((fun a b r z => dyadicKernel K χ N r z a b)) T w v d s y t x = 0 := by
  let window : Set ℝ := Icc ((64 : ℝ)⁻¹ * (N ^ 2)⁻¹) (64 * (N ^ 2)⁻¹)
  have hN2 : 0 < N ^ 2 := pow_pos hN 2
  have hsupport {u : ℝ} (hu : χ (N ^ 2 * u) ≠ 0) : u ∈ window := by
    have hm := hχ.2.2.1 (show N ^ 2 * u ∈ Function.support χ from hu)
    refine ⟨?_, ?_⟩
    · apply le_trans (mul_le_mul_of_nonneg_right
        (show (64 : ℝ)⁻¹ ≤ 1 / 16 by norm_num) (inv_nonneg.mpr hN2.le))
      rw [← div_eq_mul_inv, div_le_iff₀ hN2, mul_comm]
      exact hm.1
    · rw [← div_eq_mul_inv, le_div_iff₀ hN2, mul_comm]
      exact hm.2.trans (by norm_num)
  let offWindow := (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' windowᶜ
  have hopen : IsOpen offWindow :=
    isClosed_Icc.isOpen_compl.preimage (continuous_snd.sub continuous_fst)
  obtain ⟨Us, Ut, hUs, hUt, hsU, htU, hrect⟩ := isOpen_prod_iff.mp hopen s t hgap
  have hkernel : ∀ a ∈ Us, ∀ b ∈ (univ : Set Torus2), ∀ r ∈ Ut, ∀ z ∈ (univ : Set Torus2),
      dyadicKernel K χ N r z a b = (0 : OperatorKernel E) a b r z := by
    intro a ha b _ r hr z _
    have hlag : r - a ∉ window := hrect (show (a, r) ∈ Us ×ˢ Ut from ⟨ha, hr⟩)
    have hcut : χ (N ^ 2 * (r - a)) = 0 := by
      by_contra hne
      exact hlag (hsupport hne)
    simp only [dyadicKernel, dyadicCutoffN, hcut, zero_smul, Pi.zero_apply]
  calc
    _ = mixedKernelRow act B 0 T w v d s y t x :=
      mixedKernelRow_congr_open_rectangle act hUs hUt isOpen_univ isOpen_univ hkernel
        hsU htU (mem_univ _) (mem_univ _) ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst, ht⟩ w v d
    _ = 0 := by
      have hzero : (fun a b => spaceTimeDerivativeWord (kernelTerminalAction act) B T
          ((0 : OperatorKernel E) a b) w t x) = 0 := by
        funext a b
        change spaceTimeDerivativeWord (kernelTerminalAction act) B T 0 w t x = 0
        rw [spaceTimeDerivativeWord_zero]
        rfl
      rw [mixedKernelRow, hzero, spaceTimeDerivativeWord_zero]
      rfl

end DyadicMixedRows

end Proofs

end YangMillsGlobal

end
