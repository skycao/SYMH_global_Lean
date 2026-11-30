/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantKernelGradients
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.TimeLetterElimination
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Space-time words and cutoff rules

Internal helpers for issue #105 from `Yang-Mills_Global.tex` rev `54eeb35`,
L2488–2489, L2550–2556 and L8704–8706.

The section `DyadicMixedRows` shows that mixed kernel rows of the dyadic kernel vanish off the
closed lag window (L8459, L8543–8551).

The section `TerminalSpaceTimeGaussian` proves terminal space-time-word Gaussian estimates for
the scalar covariant heat kernel (TeX L3072–3098, L8462–8498).

The section `LocalizedMixedRows` localizes bare mixed rows by the dyadic lag cutoff and the
mollifier multipliers, with the same loss and scale (TeX L8459, L8513).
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

section TerminalSpaceTimeGaussian

open scoped ENNReal

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a positive slab, evaluation on a fixed vector commutes with each terminal letter,
including the within-derivative at the right endpoint. -/
private theorem terminalTime_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {P : ℝ → Torus2 → E →L[ℝ] E} {a T : ℝ}
    (ha : 0 < a)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ)) (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      spaceTimeDerivativeWord (kernelTerminalAction act) B T P w p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ) ∧
    ∀ r ∈ Ioc a T, ∀ z : Torus2, ∀ u : E,
      spaceTimeDerivativeWord (kernelTerminalAction act) B T P w r z u =
        spaceTimeDerivativeWord act B T (fun q x => P q x u) w r z := by
  induction w with
  | nil => exact ⟨hP, fun _ _ _ _ => rfl⟩
  | cons l w ih =>
    let U := spaceTimeDerivativeWord (kernelTerminalAction act) B T P w
    rcases ih with ⟨hU, hEval⟩
    cases l with
    | some i =>
      constructor
      · have hpart : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
            torusPartial i (U p.1) (torusProj p.2)) (Ioc a T ×ˢ univ) := by
          apply contDiffOn_of_locally_contDiffOn
          intro p hp
          obtain ⟨b, hab, hbp⟩ := exists_between hp.1.1
          have hsub : Icc b T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc a T ×ˢ univ :=
            fun q hq => ⟨⟨hab.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
          refine ⟨Ioi b ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hbp, mem_univ _⟩, ?_⟩
          exact (contDiffOn_torusPartial (hbp.trans_le hp.1.2) (f := U)
            (by simpa using hU.mono hsub) i).mono
            (fun q hq => ⟨⟨hq.2.1.le, hq.1.1.2⟩, hq.1.2⟩)
        have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
        have hAi := act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi
        exact hpart.add (hAi.clm_comp hU)
      · intro r hr z u
        have he : (fun x => U r x u) = spaceTimeDerivativeWord act B T (fun q x => P q x u) w r :=
          funext fun x => hEval r hr x u
        have hslice := contDiff_torus_slice (f := U) hU hr
        obtain ⟨ξ, rfl⟩ := torusProj_surjective z
        let L := ContinuousLinearMap.apply ℝ E u
        have hdu := (hslice.differentiable (by simp) ξ).hasFDerivAt
        have hd := L.hasFDerivAt.comp ξ hdu
        change HasFDerivAt ((fun x => U r x u) ∘ torusProj) _ ξ at hd
        change (covD (kernelTerminalAction act) (B r) i (U r) (torusProj ξ)) u =
          covD act (B r) i _ (torusProj ξ)
        rw [← he]
        change torusPartial i (U r) (torusProj ξ) u + _ =
          torusPartial i (fun x => U r x u) (torusProj ξ) + _
        rw [torusPartial_torusProj hdu.differentiableAt, torusPartial_torusProj hd.differentiableAt,
          hd.fderiv]
        rfl
    | none =>
      let D := Ioc a T ×ˢ (univ : Set (Fin 2 → ℝ))
      let f (p : ℝ × (Fin 2 → ℝ)) := U p.1 (torusProj p.2)
      have hset (r : ℝ) (hr : r ∈ Ioc a T) : Ioc a T =ᶠ[𝓝 r] Ioc 0 T := by
        filter_upwards [Ioi_mem_nhds hr.1] with q hq
        exact propext ⟨fun h => ⟨ha.trans h.1, h.2⟩, fun h => ⟨hq, h.2⟩⟩
      have hI (r : ℝ) (hr : r ∈ Ioc a T) : r ∈ Ioc (0 : ℝ) T := ⟨ha.trans hr.1, hr.2⟩
      have hderiv (r : ℝ) (hr : r ∈ Ioc a T) (ξ : Fin 2 → ℝ) :
          HasDerivWithinAt (fun q => U q (torusProj ξ))
            (fderivWithin ℝ f D (r, ξ) (1, 0)) (Ioc a T) r := by
        have hline : HasDerivAt (fun q => (q, ξ)) (1, 0) r := by
          simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) r ξ).hasDerivAt
        have hd := (hU.differentiableOn (by simp) (r, ξ) ⟨hr, mem_univ ξ⟩).hasFDerivWithinAt
        have hmaps : MapsTo (fun q => (q, ξ)) (Ioc a T) D := fun q hq => ⟨hq, mem_univ ξ⟩
        exact hd.comp_hasDerivWithinAt r hline.hasDerivWithinAt hmaps
      constructor
      · have hD := hU.fderivWithin (m := (⊤ : ℕ∞))
          ((uniqueDiffOn_Ioc a T).prod uniqueDiffOn_univ) (by simp)
        apply ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (1, 0)).contDiff.comp_contDiffOn hD).congr
        rintro ⟨r, ξ⟩ hr
        exact ((hderiv r hr.1 ξ).congr_set (hset r hr.1)).derivWithin
          (uniqueDiffOn_Ioc 0 T r (hI r hr.1))
      · intro r hr z u
        obtain ⟨ξ, rfl⟩ := torusProj_surjective z
        have hd := hderiv r hr ξ
        have hu := (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivWithinAt r hd
        have he := hu.congr (fun q hq => (hEval q hq (torusProj ξ) u).symm)
          (hEval r hr (torusProj ξ) u).symm
        simp only [spaceTimeDerivativeWord]
        rw [((hd.congr_set (hset r hr)).derivWithin (uniqueDiffOn_Ioc 0 T r (hI r hr)))]
        exact ((he.congr_set (hset r hr)).derivWithin (uniqueDiffOn_Ioc 0 T r (hI r hr))).symm

/-- Curvature words at time `t` are bounded at any positive scale `δ ≤ t`. -/
private theorem terminalTime_curvature (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t δ F : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → t ≤ T → 0 < δ → δ ≤ t → 0 ≤ F →
      curvNorm S B (fun r => curvature S (B r)) 0 T k ≤ ENNReal.ofReal F →
      ∀ x : Torus2,
      ((covariantDerivativeWords k).map fun w =>
        ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖).sum ≤
        C * ((1 + F) * (Real.sqrt δ)⁻¹) ^ (k + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_norm_covariantDerivativeWord_curvature01_le
    (n := n) (𝔤 := 𝔤) (V := V) k
  let D := max 1 (4 * ‖S.bracket.toContinuousBilinearMap‖)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * D ^ k * Real.sqrt 2 ^ (k + 2), by positivity, ?_⟩
  intro T t δ F B hB htT hd hdt hF hnorm x
  let a := t / 2
  let G r := curvature S (B r)
  let N := scalarTerminalWordCurvatureControl S S.bracket B a t k
  have ht := hd.trans_le hdt
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  have hnorm' (l : ℕ) (hl : l ≤ k) : curvNorm S B G 0 T l ≤ ENNReal.ofReal F :=
    (curvNorm_mono_k S B G 0 T hl).trans hnorm
  have hM (z : Torus2) : ‖G a z 0 1‖ ≤ F * a⁻¹ := by
    have hz := (le_iSup (fun z => ENNReal.ofReal (twoFormNorm (G a z))) z).trans
      (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB ⟨ha, hat.le.trans htT⟩)
    rw [twoFormNorm_curvature_eq_norm] at hz
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hF (inv_nonneg.mpr ha.le))).mp
    rw [ENNReal.ofReal_mul hF, mul_comm]
    exact hz.trans (mul_le_mul_of_nonneg_left (hnorm' 0 (Nat.zero_le _)) zero_le)
  have hN : N ≤ D * F := by
    have h := (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
      S S.bracket hB ha hat htT k).trans
      (mul_le_mul_of_nonneg_left ((curvNorm_mono_interval S B G ha.le htT (k - 1)).trans
        (hnorm' _ (Nat.sub_le _ _))) zero_le)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD.le hF)).mp
    rw [ENNReal.ofReal_mul hD.le]
    exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
  have hN₀ : 0 ≤ N := (exists_terminal_window_scalarWordCurvatureRate_le
    S S.bracket hB ha hat htT k).1
  have hGain : 1 + N ≤ D * (1 + F) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) hN
  have haInv : a⁻¹ = ((Real.sqrt a)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hRate : (Real.sqrt a)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt δ)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hd),
      one_mul]
    exact (Real.sqrt_le_sqrt hdt).trans_eq (by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * a = t by dsimp [a]; ring])
  refine (hbound S hB ht htT hM x).trans ?_
  change C * (1 + N) ^ k * (F * a⁻¹) / Real.sqrt a ^ k ≤ _
  rw [div_eq_mul_inv, ← inv_pow, haInv]
  calc
    _ = C * (1 + N) ^ k * F * ((Real.sqrt a)⁻¹) ^ (k + 2) := by
      rw [pow_add]
      ring
    _ ≤ C * (D * (1 + F)) ^ k * (1 + F) ^ 2 *
        (Real.sqrt 2 * (Real.sqrt δ)⁻¹) ^ (k + 2) := by
      have hF₂ : F ≤ (1 + F) ^ 2 := by nlinarith
      gcongr
    _ = _ := by rw [pow_add ((1 + F) * _), mul_pow, mul_pow, mul_pow]; ring

/-- TeX L3072–3098 and L8462–8498. Eliminate terminal time letters with the local rate
inflated by one curvature factor, and evaluate the heat equation on a positive closed slab. -/
theorem exists_isCovHeatKernel_terminalSpaceTimeWord_gaussian (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernel act T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Option (Fin 2))), parabolicOrder w = j → ∀ y x : Torus2,
        ‖mixedKernelRow act B K T w [] 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t j 0 y x := by
  classical
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  refine ⟨hC₀, 1 / 16, by norm_num, ?_⟩
  intro j
  obtain ⟨Ce, hCe, helim⟩ := exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled_at S act hLie j
  choose Cs hCs hsp using fun k =>
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act k
  choose Cf hCf hcurv using terminalTime_curvature S
  let Kf := ∑ k ∈ Finset.range (j + 1), Cf k
  let A (k : ℕ) := ((covariantDerivativeWords k).length : ℝ) * (2 * Cs k)
  let D := 1 + ∑ k ∈ Finset.range (j + 1), A k
  have hKf : 0 ≤ Kf := Finset.sum_nonneg fun k _ => (hCf k).le
  have hA (k : ℕ) : 0 ≤ A k := by
    have := hCs k
    dsimp [A]
    positivity
  have hD : 0 < D := by
    have h := Finset.sum_nonneg (s := Finset.range (j + 1)) fun k _ => hA k
    dsimp only [D]
    linarith
  let C := 2 * Cs 0 + Ce * (1 + Kf) ^ j * D
  have hCs₀ := hCs 0
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  let G r := curvature S (B r)
  let M := curvNorm S B G 0 T j
  let L := (Real.sqrt (t - s))⁻¹
  let g := Real.exp (-((1 / 16 : ℝ) * dist x y ^ 2 / (t - s)))
  have hδ := sub_pos.mpr hst
  have hL : 0 < L := inv_pos.mpr (Real.sqrt_pos.2 hδ)
  have hg : 0 < g := Real.exp_pos _
  have hpow (k : ℕ) : L ^ (k + 2) = (t - s) ^ (-((k : ℝ) + 2) / 2) := by
    dsimp only [L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le, ← Real.rpow_mul_natCast hδ.le]
    congr 1
    push_cast
    ring
  have hgauss (k : ℕ) :
      Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / Real.sqrt (t - s) ^ (k + 2) =
        L ^ (k + 2) * g := by
    rw [div_eq_mul_inv, ← inv_pow, mul_comm]
    congr 1
    dsimp only [g]
    congr 1
    field_simp [hδ.ne']
  have hspatial (k : ℕ) (hk : k ≤ j) (v : List (Fin 2)) (hv : v.length = k) :
      ENNReal.ofReal ‖covariantDerivativeKernelWord act (B t) (K s y t) v x‖ ≤
        ENNReal.ofReal (2 * Cs k) * (1 + M) ^ k * ENNReal.ofReal (L ^ (k + 2) * g) := by
    have hnorm : curvNorm S B G s t (k - 1) ≤ M :=
      (curvNorm_mono_interval S B G hs.le ht _).trans (curvNorm_mono_k S B G 0 T (by omega))
    have hgain : 1 + curvNorm S B G s t (k - 1) ^ k ≤ 2 * (1 + M) ^ k := by
      rw [two_mul]
      exact add_le_add (one_le_pow₀ le_self_add)
        (pow_le_pow_left' (hnorm.trans le_add_self) k)
    have h := hsp k hLie hskew hB hK hs hst ht hlag y x v hv
    rw [hgauss] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    calc
      _ ≤ ENNReal.ofReal (Cs k) * (2 * (1 + M) ^ k) * ENNReal.ofReal (L ^ (k + 2) * g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain zero_le) zero_le
      _ = _ := by
        rw [mul_comm (2 : ℝ≥0∞) (ENNReal.ofReal (Cs k)), mul_assoc (ENNReal.ofReal (Cs k)) 2]
  change ‖spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) w t x‖ₑ ≤ _
  simp only [mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
    zero_div, Real.rpow_zero, one_mul, ← hpow j]
  have hGr := one_le_gronwallFactor hC₀ G s t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right zero_le hGr) zero_le) zero_le)
  change _ ≤ ENNReal.ofReal C * (1 + M) ^ j * ENNReal.ofReal (L ^ (j + 2) * g)
  -- The zero-order bound is finite even when the curvature norm is infinite.
  by_cases hj : j = 0
  · have hw' : w = [] := (parabolicOrder_eq_zero_iff w).mp (hw.trans hj)
    subst w
    simp only [← ofReal_norm, hj, pow_zero, mul_one]
    have hC' : 2 * Cs 0 ≤ C := le_add_of_nonneg_right (by positivity)
    simpa only [spaceTimeDerivativeWord, covariantDerivativeKernelWord, pow_zero, mul_one] using
      (hspatial 0 (Nat.zero_le j) [] rfl).trans (by
        simp only [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC') zero_le)
  by_cases hM : M = ⊤
  · rw [hM, add_top, ENNReal.top_pow hj, ENNReal.mul_top (by positivity),
      ENNReal.top_mul (by positivity)]
    exact le_top
  let F := M.toReal
  let R := (1 + F) * L
  let W := D * (L ^ 2 * g)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hF' : ENNReal.ofReal F = M := ENNReal.ofReal_toReal hM
  have hOF : ENNReal.ofReal (1 + F) = 1 + M := by
    rw [ENNReal.ofReal_add zero_le_one hF, ENNReal.ofReal_one, hF']
  have hR : 0 < R := by dsimp [R]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hFwords (k : ℕ) (hk : k ≤ j) :=
    (hcurv k hB ht hδ (by linarith) hF (by rw [hF']; exact curvNorm_mono_k S B G 0 T hk) x).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => (hCf l).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (pow_nonneg hR.le (k + 2)))
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have ha := hs.trans hsa
  have haT := hat.trans_le ht
  have hBslab := hB.1.mono (prod_mono_left
    (show Icc a T ⊆ Ioc 0 T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩))
  have hBs := contDiff_torus_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc a T ×ˢ univ) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.prodMk contDiff_snd))).contDiffOn
      (fun _ hr => ⟨hs, hsa.trans hr.1.1, hr.1.2⟩)
  have hPs := contDiff_torus_slice (f := K s y) hP ⟨hat, ht⟩
  have hnorm : ‖spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) w t x‖ ≤
      Ce * (1 + Kf) ^ j * W * R ^ j := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [(terminalTime_apply act ha
      (hBslab.mono (prod_mono_left Ioc_subset_Icc_self)) hP w).2 t ⟨hat, ht⟩ x u]
    let v r z := K s y r z u
    have hv := isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa haT le_rfl hBslab hK y u
    have hV (k : ℕ) (hk : k ≤ j) :
        ((covariantDerivativeWords k).map fun q =>
          ‖covariantDerivativeWord act (B t) (v t) q x‖).sum ≤ W * ‖u‖ * R ^ k := by
      have hterm (q : List (Fin 2)) (hq : q ∈ covariantDerivativeWords k) :
          ‖covariantDerivativeWord act (B t) (v t) q x‖ ≤
            (2 * Cs k * (L ^ 2 * g) * R ^ k) * ‖u‖ := by
        rw [← covariantDerivativeKernelWord_apply_of_contDiff act hBs hPs q x u]
        refine ((covariantDerivativeKernelWord act (B t) (K s y t) q x).le_opNorm u).trans ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hCsₖ := hCs k
        have h := hspatial k hk q (mem_covariantDerivativeWords_iff.mp hq)
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        refine h.trans_eq ?_
        rw [← hOF, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [R]
        rw [mul_pow, pow_add L]
        ring
      calc
        _ ≤ ((covariantDerivativeWords k).map fun _ =>
            (2 * Cs k * (L ^ 2 * g) * R ^ k) * ‖u‖).sum := List.sum_le_sum hterm
        _ = A k * (L ^ 2 * g) * ‖u‖ * R ^ k := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
          dsimp only [A]
          ring
        _ ≤ W * ‖u‖ * R ^ k := by
          have hAD : A k ≤ D :=
            (Finset.single_le_sum (fun l _ => hA l)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
              (le_add_of_nonneg_left zero_le_one)
          dsimp only [W]
          gcongr
    have hl := helim hB ha haT hv ⟨hat, ht⟩ x hKf (mul_nonneg hW (norm_nonneg u))
      hR hFwords hV
    let f (q : List (Option (Fin 2))) := ‖spaceTimeDerivativeWord act B T v q t x‖
    have hsingle : f w ≤ ((spaceTimeWords j).map f).sum := by
      refine List.single_le_sum (fun r hr => ?_) _
        (List.mem_map_of_mem ((mem_spaceTimeWords_iff j w).2 hw))
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hr
      exact norm_nonneg _
    exact hsingle.trans (hl.trans_eq (by ring))
  rw [← ofReal_norm, ← hOF, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine hnorm.trans ?_
  calc
    _ = (Ce * (1 + Kf) ^ j * D) * (1 + F) ^ j * (L ^ (j + 2) * g) := by
      dsimp only [W, R]
      rw [mul_pow, pow_add L]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
      (by positivity)

end TerminalSpaceTimeGaussian

section LocalizedMixedRows

open scoped ENNReal

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Clamp near `u` while leaving the identity on an open neighborhood of `u`. -/
private theorem exists_local_time_clamp (u R : ℝ) (hR : 0 < R) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ r, |f r - u| ≤ R) ∧
      (∀ r b, u ≤ b → r ≤ b → f r ≤ b) ∧ EqOn f id (Metric.ball u (R / 2)) := by
  let bump : ContDiffBump u := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  refine ⟨fun r => u + bump r * (r - u),
    contDiff_const.add (bump.contDiff.mul (contDiff_id.sub contDiff_const)), ?_, ?_, ?_⟩
  · intro r
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg bump.nonneg]
    by_cases hr : dist r u < R
    · exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans (Real.dist_eq r u ▸ hr.le)
    · rw [bump.zero_of_le_dist (le_of_not_gt hr), zero_mul]
      exact hR.le
  · intro r b hu hr
    have h₁ := mul_nonneg (bump.nonneg (x := r)) (sub_nonneg.mpr hr)
    have h₂ := mul_nonneg (sub_nonneg.mpr (bump.le_one (x := r))) (sub_nonneg.mpr hu)
    linarith
  · intro r hr
    change u + bump r * (r - u) = r
    rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hr), one_mul]
    simp

/-- Take terminal words on a lifted cylinder, with a smooth parameter held fixed. -/
private theorem contDiffOn_terminal_parameter_word
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    {φ : P → ℝ → Torus2 → F}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : P × ℝ × (Fin 2 → ℝ) =>
      φ q.1 q.2.1 (torusProj q.2.2)) (univ ×ˢ (Ioc 0 T ×ˢ univ)))
    (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : P × ℝ × (Fin 2 → ℝ) =>
      spaceTimeDerivativeWord act B T (φ q.1) w q.2.1 (torusProj q.2.2))
      (univ ×ˢ (Ioc 0 T ×ˢ univ)) := by
  let D : Set (P × ℝ × (Fin 2 → ℝ)) := univ ×ˢ (Ioc 0 T ×ˢ univ)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ)
  induction w with
  | nil => exact hφ
  | cons a w ih =>
    let U (q : P × ℝ × (Fin 2 → ℝ)) :=
      spaceTimeDerivativeWord act B T (φ q.1) w q.2.1 (torusProj q.2.2)
    have hU : ContDiffOn ℝ (⊤ : ℕ∞) U D := ih
    have hder := hU.fderivWithin (m := (⊤ : ℕ∞)) hD (by simp)
    cases a with
    | none =>
      apply ((ContinuousLinearMap.apply ℝ F (0, 1, 0)).contDiff.comp_contDiffOn hder).congr
      rintro ⟨p, r, z⟩ hq
      have hl : HasDerivAt (fun u : ℝ => (p, u, z)) (0, 1, 0) r := by
        simpa using (hasDerivAt_const r p).prodMk
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
      have hline := (hU.differentiableOn (by simp) _ hq).hasFDerivWithinAt.comp_hasDerivWithinAt r
        hl.hasDerivWithinAt (fun u hu => show (p, u, z) ∈ D from ⟨mem_univ _, hu, mem_univ _⟩)
      exact hline.derivWithin (uniqueDiffOn_Ioc 0 T r hq.2.1)
    | some j =>
      have hpartial : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : P × ℝ × (Fin 2 → ℝ) => torusPartial j
            (spaceTimeDerivativeWord act B T (φ q.1) w q.2.1) (torusProj q.2.2)) D := by
        apply ((ContinuousLinearMap.apply ℝ F (0, 0, Pi.single j 1)).contDiff.comp_contDiffOn
          hder).congr
        rintro ⟨p, r, z⟩ hq
        have hline := (hU.differentiableOn (by simp) _ hq).hasFDerivWithinAt.comp_hasFDerivAt z
          ((hasFDerivAt_const p z).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z))
          (Eventually.of_forall fun v => show (p, r, v) ∈ D from ⟨mem_univ _, hq.2.1, mem_univ _⟩)
        change HasFDerivAt (spaceTimeDerivativeWord act B T (φ p) w r ∘ torusProj) _ z at hline
        rw [torusPartial_torusProj hline.differentiableAt, hline.fderiv]
        rfl
      have hmaps : MapsTo (Prod.snd : P × ℝ × (Fin 2 → ℝ) → _) D (Ioc 0 T ×ˢ univ) :=
        fun _ hq => hq.2
      have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
        (hB.comp contDiff_snd.contDiffOn hmaps)
      exact hpartial.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi).clm_apply hU)

omit [FiniteDimensional ℝ 𝔤] in
private theorem parabolicOrder_length_le (w : List (Option (Fin 2))) :
    w.length ≤ parabolicOrder w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [List.length_cons, parabolicOrder_cons, Option.elim_none,
      Option.elim_some] <;> omega

private theorem spaceTimeWord_finset_sum {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (A : Finset ι) (φ : ι → ℝ → Torus2 → F)
    (hφ : ∀ i ∈ A, ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      φ i q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ)) (v : List (Option (Fin 2))) :
    ∀ s ∈ Ioc 0 T, ∀ y, spaceTimeDerivativeWord act B T (fun a b => ∑ i ∈ A, φ i a b) v s y =
      ∑ i ∈ A, spaceTimeDerivativeWord act B T (φ i) v s y := by
  induction v with
  | nil => intros; rfl
  | cons l v ih =>
    intro s hs y
    let W (i : ι) := spaceTimeDerivativeWord act B T (φ i) v
    have hW (i : ι) (hi : i ∈ A) := contDiffOn_spaceTimeDerivativeWord act hB (hφ i hi) v
    cases l with
    | none =>
      obtain ⟨z, rfl⟩ := torusProj_surjective y
      have hEq : EqOn (fun a => spaceTimeDerivativeWord act B T
          (fun a b => ∑ i ∈ A, φ i a b) v a (torusProj z))
          (fun a => ∑ i ∈ A, W i a (torusProj z)) (Ioc 0 T) := fun a ha => ih a ha _
      have hder := HasDerivWithinAt.fun_sum fun i hi =>
        (hasDerivWithinAt_spaceTimeSlice ((hW i hi).differentiableOn (by simp))
          hs z).differentiableWithinAt.hasDerivWithinAt
      simp only [spaceTimeDerivativeWord]
      rw [derivWithin_congr hEq (hEq hs), hder.derivWithin (uniqueDiffOn_Ioc 0 T s hs)]
    | some j =>
      change covD act (B s) j _ y = ∑ i ∈ A, covD act (B s) j (W i s) y
      rw [show spaceTimeDerivativeWord act B T (fun a b => ∑ i ∈ A, φ i a b) v s =
          (fun b => ∑ i ∈ A, W i s b) from funext (ih s hs)]
      exact covD_spaceTime_finsetSum act (B s) j y A (fun i => W i s)
        (fun i hi => differentiableAt_spaceTimeSlice (hW i hi) hs y j)

omit [FiniteDimensional ℝ 𝔤] in
private theorem spatial_spaceTimeWord_time_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
    (φ : ℝ → Torus2 → F) (g : ℝ → ℝ) (v : List (Fin 2)) (s : ℝ) :
    spaceTimeDerivativeWord act B T (fun a b => g a • φ a b) (v.map some) s =
      g s • spaceTimeDerivativeWord act B T φ (v.map some) s := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    funext y
    simp only [List.map_cons, spaceTimeDerivativeWord, ih, covD, torusPartial, Pi.smul_apply,
      deriv_fun_const_smul_field, map_smul, smul_add]

omit [FiniteDimensional ℝ 𝔤] in
private theorem timeLetter_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} {φ : ℝ → Torus2 → F} {T r g' : ℝ} (hr : r ∈ Ioc 0 T) (x : Torus2)
    (hg : HasDerivAt g g' r)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => φ q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    derivWithin (fun a => g a • φ a x) (Ioc 0 T) r =
      g r • derivWithin (fun a => φ a x) (Ioc 0 T) r + g' • φ r x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hd := (hasDerivWithinAt_spaceTimeSlice (hφ.differentiableOn (by simp))
    hr ξ).differentiableWithinAt.hasDerivWithinAt
  exact (hg.hasDerivWithinAt.fun_smul hd).derivWithin (uniqueDiffOn_Ioc 0 T r hr)

private theorem contDiff_iteratedDeriv_lag {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j g) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ContDiff.deriv' (n := (⊤ : ℕ∞)) (by simpa using ih)

private theorem terminal_word_lag_expansion (act : 𝔤 →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] E →L[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} {L : OperatorKernel E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hL : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => L a b q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (w : List (Option (Fin 2))) :
    ∃ terms : List (ℕ × List (Option (Fin 2))), terms.length ≤ 2 ^ w.length ∧
      (∀ p ∈ terms, 2 * p.1 + parabolicOrder p.2 = parabolicOrder w) ∧
      ∀ a b r, r ∈ Ioc 0 T → ∀ x,
        spaceTimeDerivativeWord act B T (fun u z => g (u - a) • L a b u z) w r x =
          (terms.map fun p => iteratedDeriv p.1 g (r - a) •
            spaceTimeDerivativeWord act B T (L a b) p.2 r x).sum := by
  induction w with
  | nil => exact ⟨[(0, [])], by simp, by simp, by simp [spaceTimeDerivativeWord]⟩
  | cons l w ih =>
    obtain ⟨terms, hlen, horder, hexp⟩ := ih
    let keep := terms.map (fun p => (p.1, l :: p.2))
    let drop := terms.map (fun p => (p.1 + 1, p.2))
    let extra := if l = none then drop else []
    refine ⟨keep ++ extra, ?_, ?_, ?_⟩
    · cases l <;> simp [keep, extra, drop, pow_succ] <;> omega
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have := horder q hq
        cases l <;> simp only [parabolicOrder_cons, Option.elim_some, Option.elim_none] <;> omega
      · cases l with
        | some j => simp [extra] at hp
        | none =>
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (show p ∈ drop from by simpa [extra] using hp)
          have := horder q hq
          simp only [parabolicOrder_cons, Option.elim_none]
          omega
    · intro a b r hr x
      let W := spaceTimeDerivativeWord act B T (L a b)
      let G (j : ℕ) (u : ℝ) := iteratedDeriv j g (u - a)
      have hG (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (G j) :=
        (contDiff_iteratedDeriv_lag hg j).comp (contDiff_id.sub contDiff_const)
      have hW (p : ℕ × List (Option (Fin 2))) :=
        contDiffOn_spaceTimeDerivativeWord act hB (hL a b) p.2
      let φ (i : Fin terms.length) (u : ℝ) (z : Torus2) := G terms[i].1 u • W terms[i].2 u z
      have hφ (i : Fin terms.length) (_ : i ∈ Finset.univ) : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × (Fin 2 → ℝ) => φ i q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
        ((hG _).comp contDiff_fst).contDiffOn.smul (hW terms[i])
      have hEq : ∀ u ∈ Ioc 0 T, ∀ z,
          spaceTimeDerivativeWord act B T (fun u z => g (u - a) • L a b u z) w u z =
            ∑ i : Fin terms.length, φ i u z := fun u hu z =>
        (hexp a b u hu z).trans (sum_spaceTimeTerms_eq_finset terms _)
      rw [show spaceTimeDerivativeWord act B T (fun u z => g (u - a) • L a b u z) (l :: w) r x =
        spaceTimeDerivativeWord act B T
          (spaceTimeDerivativeWord act B T (fun u z => g (u - a) • L a b u z) w) [l] r x by
          cases l <;> rfl,
        congrFun (spaceTimeDerivativeWord_congr_Ioc (act := act) (B := B)
        (fun u hu => funext (hEq u hu)) [l] r hr) x,
        spaceTimeWord_finset_sum act hB Finset.univ φ hφ [l] r hr x]
      cases l with
      | some j =>
        simp only [extra, reduceCtorEq, ↓reduceIte, List.append_nil, keep, List.map_map,
          Function.comp_apply, sum_spaceTimeTerms_eq_finset]
        exact Finset.sum_congr rfl fun i _ =>
          congrFun (spatial_spaceTimeWord_time_smul act B T (W terms[i].2) (G terms[i].1) [j] r) x
      | none =>
        simp only [extra, ↓reduceIte, List.map_append, List.sum_append, keep, drop,
          List.map_map, Function.comp_apply,
          sum_spaceTimeTerms_eq_finset, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hd : HasDerivAt (G terms[i].1) (G (terms[i].1 + 1) r) r := by
          have hdg := ((contDiff_iteratedDeriv_lag hg terms[i].1).differentiable
            (by simp) (r - a)).hasDerivAt
          simpa only [G, Function.comp_def, id_eq, iteratedDeriv_succ, mul_one] using
            hdg.comp r ((hasDerivAt_id r).sub_const a)
        exact timeLetter_smul hr x hd (hW terms[i])

private theorem mixed_row_smul_expansion (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ} {K : OperatorKernel E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hK : IsPositiveGapSmooth K T) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ) (hd : d ≤ 1) (y x : Torus2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ terms : List (ℕ × List (Option (Fin 2))), terms.length ≤ 2 ^ w.length ∧
      (∀ p ∈ terms, 2 * p.1 + parabolicOrder p.2 = parabolicOrder w) ∧
      mixedKernelRow act B (fun a b r z => g (r - a) • K a b r z) T w v d s y t x =
        ∑ i : Fin terms.length, (iteratedDeriv terms[i].1 g (t - s) •
          mixedKernelRow act B K T terms[i].2 v d s y t x +
          if d = 0 then 0 else (-iteratedDeriv (terms[i].1 + 1) g (t - s)) •
            mixedKernelRow act B K T terms[i].2 v 0 s y t x) := by
  let R := min s (t - s) / 4
  have hR : 0 < R := div_pos (lt_min hs (sub_pos.mpr hst)) (by norm_num)
  obtain ⟨f, hf, hfr, _, hfid⟩ := exists_local_time_clamp s R hR
  obtain ⟨l, hl, hlr, hlle, hlid⟩ := exists_local_time_clamp t R hR
  let L : OperatorKernel E := fun a b r z => K (f a) b (l r) z
  have hsT : s ∈ Ioc 0 T := ⟨hs, hst.le.trans ht⟩
  have htT : t ∈ Ioc 0 T := ⟨hs.trans hst, ht⟩
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (Fin 2 → ℝ)) × ℝ × (Fin 2 → ℝ) =>
      L q.1.1 (torusProj q.1.2) q.2.1 (torusProj q.2.2))
      (univ ×ˢ (Ioc 0 T ×ˢ univ)) := by
    let F (q : (ℝ × (Fin 2 → ℝ)) × ℝ × (Fin 2 → ℝ)) :
        ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (f q.1.1, q.1.2, l q.2.1, q.2.2)
    have hF : ContDiff ℝ (⊤ : ℕ∞) F := (hf.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk
        ((hl.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))
    refine hK.comp hF.contDiffOn (fun q hq => ?_)
    obtain ⟨hfa, hfb⟩ := abs_le.mp (hfr q.1.1)
    obtain ⟨hla, _⟩ := abs_le.mp (hlr q.2.1)
    have hRs : R ≤ s / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hRt : R ≤ (t - s) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by change 0 < f q.1.1; linarith, by change f q.1.1 < l q.2.1; linarith,
      hlle _ _ ht hq.2.1.2⟩
  have hrow (g : ℝ → ℝ) (u : List (Option (Fin 2))) (e : ℕ) :
      mixedKernelRow act B (fun a b r z => g (r - a) • K a b r z) T u v e s y t x =
        mixedKernelRow act B (fun a b r z => g (r - a) • L a b r z) T u v e s y t x :=
    mixedKernelRow_congr_open_rectangle act Metric.isOpen_ball Metric.isOpen_ball
      isOpen_univ isOpen_univ (fun a ha b _ r hr z _ => by simp only [L, hfid ha, hlid hr, id_eq])
      (Metric.mem_ball_self (half_pos hR)) (Metric.mem_ball_self (half_pos hR))
      (mem_univ _) (mem_univ _) hsT htT u v e
  have hbare (u : List (Option (Fin 2))) (e : ℕ) :
      mixedKernelRow act B K T u v e s y t x = mixedKernelRow act B L T u v e s y t x := by
    simpa only [one_smul] using hrow (fun _ => 1) u e
  rw [hrow g w d]
  let H (u : List (Option (Fin 2))) (a : ℝ) (b : Torus2) :=
    spaceTimeDerivativeWord (kernelTerminalAction act) B T (L a b) u t x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hH (u : List (Option (Fin 2))) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => H u q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    (contDiffOn_terminal_parameter_word (kernelTerminalAction act) hB
      (φ := fun (q : ℝ × (Fin 2 → ℝ)) => L q.1 (torusProj q.2)) hL u).comp
      (contDiff_id.prodMk (contDiff_const (c := (t, ξ)))).contDiffOn
      (fun _ _ => ⟨mem_univ _, htT, mem_univ ξ⟩)
  have hslice (a : ℝ) (b : Torus2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => L a b q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
    obtain ⟨z, rfl⟩ := torusProj_surjective b
    exact hL.comp ((contDiff_const (c := (a, z))).prodMk contDiff_id).contDiffOn
      (fun _ hq => ⟨mem_univ _, hq⟩)
  obtain ⟨terms, hlen, horder, hexp⟩ := terminal_word_lag_expansion
    (kernelTerminalAction act) hB hslice hg w
  refine ⟨terms, hlen, horder, ?_⟩
  let G (j : ℕ) (a : ℝ) := iteratedDeriv j g (t - a)
  let φ (i : Fin terms.length) (a : ℝ) (b : Torus2) := G terms[i].1 a • H terms[i].2 a b
  have hφ (i : Fin terms.length) (_ : i ∈ Finset.univ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => φ i q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    (((contDiff_iteratedDeriv_lag hg _).comp (contDiff_const.sub contDiff_fst)).contDiffOn).smul
      (hH terms[i].2)
  rw [mixedKernelRow, congrFun (spaceTimeDerivativeWord_congr_Ioc
    (act := kernelSourceAction act) (B := B)
    (fun a _ => funext fun b => (hexp a b t htT _).trans (sum_spaceTimeTerms_eq_finset terms _))
    _ s hsT) y,
    spaceTimeWord_finset_sum (kernelSourceAction act) hB Finset.univ φ hφ _ s hsT y]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbare, hbare]
  have hsp := spatial_spaceTimeWord_time_smul (kernelSourceAction act) B T
    (H terms[i].2) (G terms[i].1) v
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simpa only [mixedKernelRow, List.replicate_zero, List.nil_append, ↓reduceIte, add_zero,
      Pi.smul_apply, G, H, φ] using congrFun (hsp s) y
  · simp only [mixedKernelRow, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, Nat.one_ne_zero, ↓reduceIte, spaceTimeDerivativeWord]
    change derivWithin (fun a => spaceTimeDerivativeWord (kernelSourceAction act) B T
      (fun a b => G terms[i].1 a • H terms[i].2 a b) (v.map some) a y) (Ioc 0 T) s = _
    simp only [hsp, Pi.smul_apply]
    have hd' : HasDerivAt (G terms[i].1) (-G (terms[i].1 + 1) s) s := by
      have hdg := ((contDiff_iteratedDeriv_lag hg terms[i].1).differentiable
        (by simp) (t - s)).hasDerivAt
      have hdsub := (hasDerivAt_id s).const_sub t
      simpa only [G, Function.comp_def, iteratedDeriv_succ, mul_neg, mul_one] using hdg.comp s hdsub
    exact timeLetter_smul hsT y hd'
      (contDiffOn_spaceTimeDerivativeWord (kernelSourceAction act) hB (hH terms[i].2) (v.map some))

private theorem mixedRowScale_pay_lag_derivatives (c N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (k m d e j : ℕ) (hd : d + e ≤ 1) (y x : Torus2) :
    ENNReal.ofReal ((N ^ 2) ^ (j + e)) * mixedRowScale c N s k m d y x ≤
      mixedRowScale c N s (2 * j + k) m (d + e) y x := by
  let a := min s (N ^ 2)⁻¹
  have ha : 0 < a := lt_min hs (inv_pos.mpr (pow_pos hN 2))
  have haN : N ^ 2 ≤ a⁻¹ := by
    have h := inv_anti₀ ha (min_le_right s (N ^ 2)⁻¹)
    simpa only [inv_inv] using h
  have hexp (b : ℕ) (hb : b ≤ 1) :
      (if b = 0 then -(m : ℝ) else -((m : ℝ) + 2)) / 2 = -(m : ℝ) / 2 - b := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · norm_num
    · norm_num; ring
  unfold mixedRowScale
  rw [← ENNReal.ofReal_mul (by positivity), hexp d (by omega), hexp (d + e) hd]
  apply ENNReal.ofReal_le_ofReal
  change (N ^ 2) ^ (j + e) * (a ^ (-(m : ℝ) / 2 - d) * N ^ (k + 2) * _) ≤
    a ^ (-(m : ℝ) / 2 - ((d + e : ℕ) : ℝ)) * N ^ (2 * j + k + 2) * _
  have hrpow : a ^ (-(m : ℝ) / 2 - ((d + e : ℕ) : ℝ)) =
      a ^ (-(m : ℝ) / 2 - d) * (a⁻¹) ^ e := by
    rw [Nat.cast_add, show -(m : ℝ) / 2 - ((d : ℝ) + e) = (-(m : ℝ) / 2 - d) + -(e : ℝ)
      by ring, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  rw [hrpow, pow_add (N ^ 2), ← pow_mul, show 2 * j + k + 2 = 2 * j + (k + 2) by omega,
    pow_add N]
  calc
    _ = (N ^ 2) ^ e * (a ^ (-(m : ℝ) / 2 - d) *
          (N ^ (2 * j) * N ^ (k + 2)) * Real.exp (-(c * N ^ 2 * dist x y ^ 2))) := by ring
    _ ≤ (a⁻¹) ^ e * (a ^ (-(m : ℝ) / 2 - d) *
          (N ^ (2 * j) * N ^ (k + 2)) * Real.exp (-(c * N ^ 2 * dist x y ^ 2))) := by
      gcongr
    _ = _ := by ring

private theorem mixedRowLoss_mono (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T C₀ : ℝ) {C C' : ℝ} (hC : C ≤ C') {a k m b d : ℕ} (hk : a ≤ k) (hd : b ≤ d) :
    mixedRowLoss S B T C₀ C a m b ≤ mixedRowLoss S B T C₀ C' k m d := by
  let Q (i : ℕ) : ℝ≥0∞ := 1 + curvNorm S B (fun r => curvature S (B r)) 0 T i
  have hQ (i : ℕ) : 1 ≤ Q i := le_self_add
  have hm : Q (max a (m + 2 * b)) ≤ Q (max k (m + 2 * d)) :=
    add_le_add le_rfl (curvNorm_mono_k S B _ 0 T (max_le_max hk (by omega)))
  have hp : Q (max a (m + 2 * b)) ^ (a + m + 2 * b + 2) ≤
      Q (max k (m + 2 * d)) ^ (k + m + 2 * d + 2) :=
    (pow_le_pow_left' hm _).trans (pow_le_pow_right' (hQ _) (by omega))
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl) hp

private theorem exists_lag_multiplier_bound (k d : ℕ) (hd : d ≤ 1)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {ρ₀ : ℝ → ℝ} (hρ₀ : ρ₀ ∈ mollifierClass) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {N τ : ℝ}, 0 < N → 1 / (64 * N ^ 2) ≤ τ →
      ∀ j ≤ k / 2 + d, |iteratedDeriv j (dyadicCutoffN χ N) τ| ≤ A * (N ^ 2) ^ j ∧
        ∀ ρ ∈ mollifierClass, (k ≤ 10 ∨ ρ = ρ₀) → ∀ ε > 0,
          |iteratedDeriv j (rhoEps ρ ε * dyadicCutoffN χ N) τ| ≤ A * (N ^ 2) ^ j := by
  classical
  choose C hC hχC using exists_abs_iteratedDeriv_dyadicCutoffN_le hχ
  choose D hD hρD using fun j => exists_iteratedDeriv_rhoEps_le_on_lag_window j ρ₀ hρ₀
  let J := k / 2 + d
  let M := 1 + ∑ j ∈ Finset.range (J + 1), C j
  let P := 1 + ∑ j ∈ Finset.range (J + 1), D j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  have hP : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hD j).le)
  have hCM (j : ℕ) (hj : j ≤ J) : C j ≤ M :=
    (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hDP (j : ℕ) (hj : j ≤ J) : D j ≤ P :=
    (Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  let A := (2 : ℝ) ^ J * P * M
  have hA : M ≤ A := by
    dsimp [A]
    have hp : 1 ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hP), hM]
  refine ⟨A, hM.trans hA, fun {N τ} hN hτ j hj => ⟨?_, ?_⟩⟩
  · exact (hχC j N τ).trans (mul_le_mul_of_nonneg_right ((hCM j hj).trans hA) (by positivity))
  · intro ρ hρ hguard ε hε
    have hρs : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
      hρ.1.comp (contDiff_const.mul contDiff_id)
    have hχs : ContDiff ℝ (⊤ : ℕ∞) (dyadicCutoffN χ N) :=
      hχ.1.comp (contDiff_const.mul contDiff_id)
    rw [iteratedDeriv_mul (hρs.of_le (by simp)).contDiffAt (hχs.of_le (by simp)).contDiffAt]
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i (rhoEps ρ ε) τ *
            iteratedDeriv (j - i) (dyadicCutoffN χ N) τ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (P * M * (N ^ 2) ^ j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : i ≤ j := by simpa using Finset.mem_range.mp hi
        have hb : i ≤ 20 ∨ ρ = ρ₀ := hguard.imp_left (fun hk => by omega)
        have h₁ := (hρD i ρ hρ hb hε hN hτ).trans
          (mul_le_mul_of_nonneg_right (hDP i (hij.trans hj)) (by positivity))
        have h₂ := (hχC (j - i) N τ).trans
          (mul_le_mul_of_nonneg_right (hCM (j - i) (by omega)) (by positivity))
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ (j.choose i : ℝ) * (P * (N ^ 2) ^ i) * (M * (N ^ 2) ^ (j - i)) := by gcongr
          _ = _ := by
            rw [show (N ^ 2) ^ j = (N ^ 2) ^ i * (N ^ 2) ^ (j - i) by
              rw [← pow_add, Nat.add_sub_of_le hij]]
            ring
      _ = (2 : ℝ) ^ j * (P * M * (N ^ 2) ^ j) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ A * (N ^ 2) ^ j := by
        rw [show A * (N ^ 2) ^ j = (2 : ℝ) ^ J * (P * M * (N ^ 2) ^ j) by dsimp [A]; ring]
        gcongr
        norm_num

/-- TeX L8459 and L8513. Use binomial Leibniz for the terminal word and differentiate the
lag multiplier once more in the source variable when requested. Pay that cost with the
source margin, and take a finite maximum over lower word orders. -/
theorem localized_mixedKernelRows_le_of_bareRows (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : ℝ → (ℝ → Torus2 → OneFormVal 𝔤) → OperatorKernel E → Prop)
    (hsmooth : ∀ {T B K}, valid T B K → IsPositiveGapSmooth K T)
    {C₀ c : ℝ} (hraw : MixedBareRows S act valid C₀ c) (k m d : ℕ) (hd : d ≤ 1)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {ρ₀ : ℝ → ℝ} (hρ₀ : ρ₀ ∈ mollifierClass) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T s t N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {K : OperatorKernel E},
        0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → valid T B K →
        0 < N → 0 < s → s < t → t ≤ T →
        (64 : ℝ)⁻¹ * (N ^ 2)⁻¹ ≤ t - s → t - s ≤ 64 * (N ^ 2)⁻¹ →
        ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k → v.length = m →
        ∀ y x : Torus2,
          let U := mixedRowLoss S B T C₀ C k m d * mixedRowScale c N s k m d y x
          (‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤ U) ∧
          (‖mixedKernelRow act B ((fun a b r z => dyadicKernel K χ N r z a b))
            T w v d s y t x‖ₑ ≤ U) ∧
          ∀ ρ ∈ mollifierClass, (k ≤ 10 ∧ m ≤ 10 ∨ ρ = ρ₀) → ∀ i : ℕ,
            ‖mixedKernelRow act B (fun a b r z =>
              rhoEps ρ ((2 : ℝ) ^ i)⁻¹ (r - a) • dyadicKernel K χ N r z a b)
                T w v d s y t x‖ₑ ≤ U := by
  classical
  obtain ⟨A, hA, hlag⟩ := exists_lag_multiplier_bound k d hd hχ hρ₀
  choose C hC hrawC using fun (p : ℕ × Fin 2) => hraw p.1 m p.2 (by have := p.2.isLt; omega)
  let orders := (Finset.range (k + 1)).product (Finset.univ : Finset (Fin 2))
  let C₁ := 1 + ∑ p ∈ orders, C p
  have hC₁ : 1 ≤ C₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => (hC p).le)
  let D := (2 : ℝ) ^ (k + 1) * A * C₁
  have hD : C₁ ≤ D := by
    dsimp [D]
    exact le_mul_of_one_le_left (zero_le_one.trans hC₁)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA)
  refine ⟨D, zero_lt_one.trans_le (hC₁.trans hD), ?_⟩
  intro T s t N B K hT hT' hB hK hN hs hst ht hlow hupp w v hw hv y x
  dsimp only
  have hbare (u : List (Option (Fin 2))) (hu : parabolicOrder u ≤ k) (b : ℕ) (hb : b ≤ 1) :
      ‖mixedKernelRow act B K T u v b s y t x‖ₑ ≤
        mixedRowLoss S B T C₀ C₁ (parabolicOrder u) m b *
          mixedRowScale c N s (parabolicOrder u) m b y x := by
    let p : ℕ × Fin 2 := (parabolicOrder u, ⟨b, by omega⟩)
    have hp : p ∈ orders := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [p]; omega),
      Finset.mem_univ _⟩
    have hCp : C p ≤ C₁ :=
      (Finset.single_le_sum (fun q _ => (hC q).le) hp).trans (le_add_of_nonneg_left zero_le_one)
    exact (hrawC p hT hT' hB hK hN hs hst ht hlow hupp u v rfl hv y x).trans
      (mul_le_mul' (mixedRowLoss_mono S B T C₀ hCp le_rfl le_rfl) le_rfl)
  refine ⟨(hbare w hw.le d hd).trans ?_, ?_⟩
  · rw [hw]
    exact mul_le_mul' (mixedRowLoss_mono S B T C₀ hD le_rfl le_rfl) le_rfl
  have hlocal {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hg' : ∀ j ≤ k / 2 + d, |iteratedDeriv j g (t - s)| ≤ A * (N ^ 2) ^ j) :
      ‖mixedKernelRow act B (fun a b r z => g (r - a) • K a b r z) T w v d s y t x‖ₑ ≤
        mixedRowLoss S B T C₀ D k m d * mixedRowScale c N s k m d y x := by
    obtain ⟨terms, hlen, horder, heq⟩ := mixed_row_smul_expansion act hB.1 (hsmooth hK)
      hs hst ht w v d hd y x hg
    let M := ENNReal.ofReal A * (mixedRowLoss S B T C₀ C₁ k m d * mixedRowScale c N s k m d y x)
    have hterm (u : List (Option (Fin 2))) (j b e : ℕ) (hj : 2 * j + parabolicOrder u = k)
        (hb : b + e = d) {a : ℝ} (ha : |a| ≤ A * (N ^ 2) ^ (j + e)) :
        ‖a • mixedKernelRow act B K T u v b s y t x‖ₑ ≤ M := by
      have hL := mixedRowLoss_mono S B T C₀ (C := C₁) le_rfl
        (show parabolicOrder u ≤ k by omega) (show b ≤ d by omega) (m := m)
      have hP := mixedRowScale_pay_lag_derivatives c N s hN hs (parabolicOrder u) m b e j
        (by omega) y x
      rw [hj, hb] at hP
      rw [enorm_smul, Real.enorm_eq_ofReal_abs]
      calc
        _ ≤ ENNReal.ofReal (A * (N ^ 2) ^ (j + e)) *
              (mixedRowLoss S B T C₀ C₁ k m d * mixedRowScale c N s (parabolicOrder u) m b y x) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal ha)
            ((hbare u (by omega) b (by omega)).trans (mul_le_mul' hL le_rfl))
        _ = ENNReal.ofReal A * (mixedRowLoss S B T C₀ C₁ k m d *
              (ENNReal.ofReal ((N ^ 2) ^ (j + e)) * mixedRowScale c N s (parabolicOrder u) m b y x))
              := by rw [ENNReal.ofReal_mul (zero_le_one.trans hA)]; ac_rfl
        _ ≤ M := mul_le_mul' le_rfl (mul_le_mul' le_rfl hP)
    let term (i : Fin terms.length) : E →L[ℝ] E :=
      iteratedDeriv terms[i].1 g (t - s) • mixedKernelRow act B K T terms[i].2 v d s y t x +
        if d = 0 then 0 else (-iteratedDeriv (terms[i].1 + 1) g (t - s)) •
          mixedKernelRow act B K T terms[i].2 v 0 s y t x
    rw [heq]
    change ‖∑ i, term i‖ₑ ≤ _
    refine (enorm_sum_le Finset.univ term).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => M + M) ?_).trans ?_
    · intro i _
      have hj := horder terms[i] (List.getElem_mem _)
      rw [hw] at hj
      dsimp only [term]
      apply enorm_add_le_of_le (E := E →L[ℝ] E)
      · exact hterm _ _ d 0 hj (by simp) (hg' _ (by omega))
      · split
        · exact (enorm_zero (E := E →L[ℝ] E)).le.trans zero_le
        · have hd' : d = 1 := by omega
          apply hterm _ _ 0 1 hj (by omega)
          rw [abs_neg]
          exact hg' _ (by omega)
    · have hlen' := hlen.trans (Nat.pow_le_pow_right (by decide) (parabolicOrder_length_le w))
      rw [hw] at hlen'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ ≤ ((2 : ℝ≥0∞) ^ k) * (M + M) :=
          mul_le_mul' (by exact_mod_cast hlen') le_rfl
        _ = mixedRowLoss S B T C₀ D k m d * mixedRowScale c N s k m d y x := by
          have hpow : 0 ≤ (2 : ℝ) ^ (k + 1) := by positivity
          have hD' : ENNReal.ofReal D = (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal A *
              ENNReal.ofReal C₁ := by
            dsimp only [D]
            rw [ENNReal.ofReal_mul (mul_nonneg hpow (zero_le_one.trans hA)),
              ENNReal.ofReal_mul hpow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          rw [show M + M = 2 * M by rw [two_mul]]
          simp only [M, mixedRowLoss, hD', pow_succ]
          ac_rfl
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (dyadicCutoffN χ N) :=
    hχ.1.comp (contDiff_const.mul contDiff_id)
  have hlow' : 1 / (64 * N ^ 2) ≤ t - s := by
    rwa [← div_eq_mul_inv, ← one_div, div_div] at hlow
  have hmult := hlag hN hlow'
  refine ⟨hlocal hχs (fun j hj => (hmult j hj).1), ?_⟩
  intro ρ hρ hguard i
  let ε := ((2 : ℝ) ^ i)⁻¹
  have hρs : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := hρ.1.comp (contDiff_const.mul contDiff_id)
  simpa only [Pi.mul_apply, mul_smul, ε, dyadicKernel] using hlocal (hρs.mul hχs)
    (fun j hj => (hmult j hj).2 ρ hρ (hguard.imp_left And.left) ε (by positivity))

end LocalizedMixedRows

end Proofs

end YangMillsGlobal

end
