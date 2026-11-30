/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalPathIntegral

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.UniformSpace.HeineCantor
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Time-varying tests of cylindrical Wiener paths

On a compact slab, a frozen Wiener path has one distribution order and
one distribution constant. Smooth families of torus tests have a uniform
modulus in each of the frozen `cNorm` seminorms. Together these facts let
the test and the evaluation time vary independently.

A uniform time Taylor estimate in these seminorms controls summation by
parts for the left-endpoint noise sums. The same grids approximate the
deterministic kernel row in time-space `L²`, identifying the frozen
path integral with the closed-domain cylindrical integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

private abbrev Cover := Fin 2 → ℝ

private theorem iteratedFDeriv_torusLift_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2 → E) (j : ℕ) {x y : Cover}
    (hxy : torusProj x = torusProj y) :
    iteratedFDeriv ℝ j (f ∘ torusProj) x = iteratedFDeriv ℝ j (f ∘ torusProj) y := by
  have ht (z : Cover) : torusProj (z + (y - x)) = torusProj z := by
    funext i
    have hi : (x i : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := congrFun hxy i
    simp [torusProj, hi]
  have hf : (fun z => (f ∘ torusProj) (z + (y - x))) = f ∘ torusProj := by
    funext z
    simp only [Function.comp_apply, ht]
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f ∘ torusProj) j (y - x) x
  rw [hf, show x + (y - x) = y by abel] at hd
  exact hd

private noncomputable def periodCube : Set Cover := Set.univ.pi fun _ => Icc (0 : ℝ) (2 * Real.pi)

private theorem isCompact_periodCube : IsCompact periodCube :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem exists_periodCube_rep (x : Cover) :
    ∃ y ∈ periodCube, torusProj x = torusProj y := by
  have (i : Fin 2) : ∃ y ∈ Icc (0 : ℝ) (2 * Real.pi),
      (y : AddCircle (2 * Real.pi)) = (x i : AddCircle (2 * Real.pi)) := by
    have hi : (x i : AddCircle (2 * Real.pi)) ∈
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    simpa only [zero_add, Set.mem_image] using hi
  choose y hy hy' using this
  exact ⟨y, fun i _ => hy i, funext fun i => (hy' i).symm⟩

private theorem contDiff_torusSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {U : Set ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) {u : ℝ} (hu : u ∈ U) :
    ContDiff ℝ (⊤ : ℕ∞) (f u ∘ torusProj) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hu, mem_univ _⟩)

private theorem iteratedFDeriv_torusSlice_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E} {U : Set ℝ}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (j : ℕ) (p : ℝ × Cover) (hp : p.1 ∈ U) :
    iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2 =
      ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDeriv ℝ j (fun z : ℝ × Cover => f z.1 (torusProj z.2)) p)
        (fun _ => ContinuousLinearMap.inr ℝ ℝ Cover) := by
  let F (p : ℝ × Cover) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ ℝ Cover
  have hO : IsOpen (U ×ˢ (univ : Set Cover)) := hU.prod isOpen_univ
  let a : ℝ × Cover := (p.1, 0)
  let G (z : ℝ × Cover) := F (z + a)
  let D := (fun z : ℝ × Cover => z + a) ⁻¹' (U ×ˢ (univ : Set Cover))
  have hD : IsOpen D := hO.preimage (continuous_id.add continuous_const)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G D :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz => hz)
  have hpre : L ⁻¹' D = univ := by
    ext z
    simp [D, L, a, hp]
  have hL : L p.2 ∈ D := by
    change p.2 ∈ L ⁻¹' D
    rw [hpre]
    trivial
  have hLset : UniqueDiffOn ℝ (L ⁻¹' D) := by rw [hpre]; exact uniqueDiffOn_univ
  have hdiff := L.iteratedFDerivWithin_comp_right hG hD.uniqueDiffOn hLset hL
    (i := j) (by simp)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen j hD hL] at hdiff
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDeriv ℝ j G (L p.2)).compContinuousLinearMap (fun _ => L) at hdiff
  have hGL : G ∘ L = f p.1 ∘ torusProj := by
    funext z
    simp [G, F, L, a]
  have hLa : L p.2 + a = p := by simp [L, a]
  rw [hGL, show iteratedFDeriv ℝ j G (L p.2) = iteratedFDeriv ℝ j F p from by
    rw [show G = (fun z => F (z + a)) from rfl, iteratedFDeriv_comp_add_right, hLa]] at hdiff
  exact hdiff

private theorem continuousOn_iteratedFDeriv_torusSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E} {U : Set ℝ}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (j : ℕ) :
    ContinuousOn (fun p : ℝ × Cover => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2)
      (U ×ˢ (univ : Set Cover)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Cover
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j)
    (F := E) (fun _ => L)
  have hO : IsOpen (U ×ˢ (univ : Set Cover)) := hU.prod isOpen_univ
  refine (A.continuous.comp_continuousOn
    (ContinuousOn.continuousOn_iteratedFDeriv hf hO (by simp))).congr ?_
  intro p hp
  exact iteratedFDeriv_torusSlice_eq hU hf j p hp.1

private theorem fderiv_iteratedFDeriv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} (hS : IsOpen S) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S)
    (v : E) (n : ℕ) {x : E} (hx : x ∈ S) :
    fderiv ℝ (iteratedFDeriv ℝ n f) x v = iteratedFDeriv ℝ n (fun z => fderiv ℝ f z v) x := by
  induction n generalizing x with
  | zero =>
    let A := (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap
    have hd := (hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (A ∘ f) x v = A (fderiv ℝ f x v)
    rw [(A.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  | succ n ih =>
    let G := iteratedFDeriv ℝ n f
    have hG : ContDiffAt ℝ 2 G x :=
      (hf.contDiffAt (hS.mem_nhds hx)).iteratedFDeriv_right (by simp)
    have hD : DifferentiableAt ℝ (fderiv ℝ G) x :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    let A := C.symm.toLinearIsometry.toContinuousLinearMap
    have hl : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x v = A (fderiv ℝ (fderiv ℝ G) x v) := by
      change fderiv ℝ (A ∘ fderiv ℝ G) x v = _
      rw [(A.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
      rfl
    ext m
    rw [hl, iteratedFDeriv_succ_apply_left]
    have he : (fun z => fderiv ℝ G z v) =ᶠ[𝓝 x]
        iteratedFDeriv ℝ n (fun z => fderiv ℝ f z v) := by
      filter_upwards [hS.mem_nhds hx] with z hz
      exact ih hz
    rw [← he.fderiv_eq (𝕜 := ℝ)]
    let B := ContinuousLinearMap.apply ℝ (E [×n]→L[ℝ] F) v
    change ((fderiv ℝ (fderiv ℝ G) x v) (m 0)) (Fin.tail m) =
      (fderiv ℝ (B ∘ fderiv ℝ G) x (m 0)) (Fin.tail m)
    rw [(B.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
    have hsym := hG.isSymmSndFDerivAt (by simp) v (m 0)
    exact congrArg (fun N : E [×n]→L[ℝ] F => N (Fin.tail m)) hsym

private theorem exists_torusSliceJet_modulus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E} {U : Set ℝ} {r t : ℝ}
    (hU : IsOpen U) (hS : Icc r t ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc r t, ∀ u ∈ Icc r t, dist s u < δ → ∀ y : Cover,
      ‖iteratedFDeriv ℝ j (f s ∘ torusProj) y -
        iteratedFDeriv ℝ j (f u ∘ torusProj) y‖ ≤ ε := by
  let C := Icc r t ×ˢ periodCube
  have hc : IsCompact C := isCompact_Icc.prod isCompact_periodCube
  have hCU : C ⊆ U ×ˢ (univ : Set Cover) := fun z hz => ⟨hS hz.1, mem_univ z.2⟩
  have hj := (continuousOn_iteratedFDeriv_torusSlice hU hf j).mono hCU
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hj) ε hε
  refine ⟨δ, hδ, fun s hs u hu hsu y => ?_⟩
  obtain ⟨y', hy', hyy'⟩ := exists_periodCube_rep y
  rw [iteratedFDeriv_torusLift_congr (f s) j hyy',
    iteratedFDeriv_torusLift_congr (f u) j hyy']
  have hp : dist (s, y') (u, y') < δ := by rwa [dist_prod_same_right]
  simpa only [dist_eq_norm] using (h (s, y') ⟨hs, hy'⟩ (u, y') ⟨hu, hy'⟩ hp).le

private theorem cNorm_nonneg (k : ℕ) (f : Torus2 → ℝ) : 0 ≤ cNorm k f :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

/-- Joint smoothness on a time neighborhood of a compact slab gives a
uniform modulus in each spatial `cNorm`. The suprema on the whole covering
space reduce to one compact period cube. -/
theorem exists_cNorm_sub_le_of_contDiffOn {f : ℝ → Torus2 → ℝ} {U : Set ℝ} {r t : ℝ}
    (hU : IsOpen U) (hS : Icc r t ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc r t, ∀ u ∈ Icc r t,
      dist s u < δ → cNorm k (f s - f u) ≤ ε := by
  let η := ε / (k + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hmod (j : Fin (k + 1)) : ∃ δ > 0, ∀ s ∈ Icc r t, ∀ u ∈ Icc r t, dist s u < δ →
      ∀ y : Cover, ‖iteratedFDeriv ℝ j.val ((f s - f u) ∘ torusProj) y‖ ≤ η := by
    obtain ⟨δ, hδ, h⟩ :=
      exists_torusSliceJet_modulus hU hS hf j.val hη
    refine ⟨δ, hδ, fun s hs u hu hsu y => ?_⟩
    change ‖iteratedFDeriv ℝ j.val (f s ∘ torusProj - f u ∘ torusProj) y‖ ≤ η
    rw [iteratedFDeriv_sub ((contDiff_torusSlice hf (hS hs)).of_le (by simp))
      ((contDiff_torusSlice hf (hS hu)).of_le (by simp)), Pi.sub_apply]
    exact h s hs u hu hsu y
  choose d hd hclose using hmod
  let S := Finset.univ.image d
  have hne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let δ := S.min' hne
  have hδ : 0 < δ := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (S.min'_mem hne)
    rw [show δ = d j from hj.symm]
    exact hd j
  refine ⟨δ, hδ, fun s hs u hu hsu => ?_⟩
  unfold cNorm
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), η := by
      apply Finset.sum_le_sum
      intro j hj
      let i : Fin (k + 1) := ⟨j, Finset.mem_range.mp hj⟩
      have hi : δ ≤ d i := S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ciSup_le (hclose i s hs u hu (hsu.trans_le hi))
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)

/-- The time derivative of a torus kernel at each fixed spatial argument. -/
@[expose] noncomputable def torusTimeDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ → Torus2 → E) (s : ℝ) (y : Torus2) : E :=
  deriv (fun u => K u y) s

private theorem contDiffOn_torusTimeDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E} {U : Set ℝ}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Cover => torusTimeDeriv f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) := by
  let F (p : ℝ × Cover) := f p.1 (torusProj p.2)
  have hO : IsOpen (U ×ˢ (univ : Set Cover)) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (U ×ˢ (univ : Set Cover)) :=
    hf.fderiv_of_isOpen hO (by simp)
  refine ((ContinuousLinearMap.apply ℝ E (1, (0 : Cover))).contDiff.comp_contDiffOn hd).congr ?_
  intro p hp
  have hD := (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) (1, (0 : Cover)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hD.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

private theorem hasDerivAt_iteratedFDeriv_torusSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E} {U : Set ℝ}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (j : ℕ) (x : Cover) {s : ℝ} (hs : s ∈ U) :
    HasDerivAt (fun u => iteratedFDeriv ℝ j (f u ∘ torusProj) x)
      (iteratedFDeriv ℝ j (torusTimeDeriv f s ∘ torusProj) x) s := by
  let F (p : ℝ × Cover) := f p.1 (torusProj p.2)
  let D := U ×ˢ (univ : Set Cover)
  let e : ℝ × Cover := (1, 0)
  let p : ℝ × Cover := (s, x)
  have hD : IsOpen D := hU.prod isOpen_univ
  have hp : p ∈ D := ⟨hs, mem_univ x⟩
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j)
    (F := E) (fun _ => ContinuousLinearMap.inr ℝ ℝ Cover)
  have hJ₁ : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j F) p :=
    (hf.contDiffAt (hD.mem_nhds hp)).iteratedFDeriv_right (by simp)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) p := hJ₁.differentiableAt (by simp)
  have hline (u : ℝ) : HasDerivAt (fun v : ℝ => (v, x)) e u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
  have hJ : HasDerivAt (fun u => A (iteratedFDeriv ℝ j F (u, x)))
      (A (fderiv ℝ (iteratedFDeriv ℝ j F) p e)) s :=
    A.hasFDerivAt.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s (hline s))
  have hJetEq : (fun u => iteratedFDeriv ℝ j (f u ∘ torusProj) x) =ᶠ[𝓝 s]
      fun u => A (iteratedFDeriv ℝ j F (u, x)) := by
    filter_upwards [hU.mem_nhds hs] with u hu
    exact iteratedFDeriv_torusSlice_eq hU hf j (u, x) hu
  have hJ' := hJ.congr_of_eventuallyEq hJetEq
  refine hJ'.congr_deriv ?_
  let F' (z : ℝ × Cover) := torusTimeDeriv f z.1 (torusProj z.2)
  have hEq : (fun z => fderiv ℝ F z e) =ᶠ[𝓝 p] F' := by
    filter_upwards [hD.mem_nhds hp] with z hz
    have hzD : DifferentiableAt ℝ F z :=
      (hf.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    have hzline : HasDerivAt (fun u : ℝ => (u, z.2)) e z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hzD.hasFDerivAt.comp_hasDerivAt z.1 hzline).deriv.symm
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) F' D := contDiffOn_torusTimeDeriv (f := f) hU hf
  calc
    A (fderiv ℝ (iteratedFDeriv ℝ j F) p e) =
        A (iteratedFDeriv ℝ j (fun z => fderiv ℝ F z e) p) :=
      congrArg A (fderiv_iteratedFDeriv_apply hD hf e j hp)
    _ = A (iteratedFDeriv ℝ j F' p) := congrArg A ((hEq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds)
    _ = _ := (iteratedFDeriv_torusSlice_eq hU hf' j p hs).symm

private theorem exists_cNorm_timeTaylor_bound {f : ℝ → Torus2 → ℝ} {U : Set ℝ} {r t : ℝ}
    (hU : IsOpen U) (hS : Icc r t ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ Icc r t, ∀ b ∈ Icc r t, a ≤ b → b - a < δ →
      cNorm k (f b - f a - (b - a) • torusTimeDeriv f b) ≤ ε * (b - a) := by
  let g := torusTimeDeriv f
  let η := ε / (k + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => g p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) := contDiffOn_torusTimeDeriv (f := f) hU hf
  choose d hd hclose using fun j : Fin (k + 1) =>
    exists_torusSliceJet_modulus hU hS hg j.val hη
  let D := Finset.univ.image d
  have hne : D.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let δ := D.min' hne
  have hδ : 0 < δ := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (D.min'_mem hne)
    rw [show δ = d j from hj.symm]
    exact hd j
  refine ⟨δ, hδ, fun a ha b hb hab hsmall => ?_⟩
  unfold cNorm
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), η * (b - a) := by
      apply Finset.sum_le_sum
      intro k' hk'
      let j : Fin (k + 1) := ⟨k', Finset.mem_range.1 hk'⟩
      have hjδ : δ ≤ d j := D.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      apply ciSup_le
      intro y
      let J (s : ℝ) := iteratedFDeriv ℝ j.val (f s ∘ torusProj) y
      let J' (s : ℝ) := iteratedFDeriv ℝ j.val (g s ∘ torusProj) y
      have hf₁ : ContDiff ℝ j.val (f b ∘ torusProj) :=
        (contDiff_torusSlice hf (hS hb)).of_le (by simp)
      have hf₂ : ContDiff ℝ j.val (f a ∘ torusProj) :=
        (contDiff_torusSlice hf (hS ha)).of_le (by simp)
      have hg₁ : ContDiff ℝ j.val (g b ∘ torusProj) :=
        (contDiff_torusSlice hg (hS hb)).of_le (by simp)
      change ‖iteratedFDeriv ℝ j.val
        ((f b ∘ torusProj) - (f a ∘ torusProj) - (b - a) • (g b ∘ torusProj)) y‖ ≤ η * (b - a)
      have hfd : ContDiff ℝ j.val ((f b ∘ torusProj) - (f a ∘ torusProj)) := hf₁.sub hf₂
      have hgs : ContDiff ℝ j.val ((b - a) • (g b ∘ torusProj)) := hg₁.const_smul (b - a)
      have hs : iteratedFDeriv ℝ j.val ((b - a) • (g b ∘ torusProj)) y =
          (b - a) • iteratedFDeriv ℝ j.val (g b ∘ torusProj) y :=
        iteratedFDeriv_const_smul_apply hg₁.contDiffAt
      rw [iteratedFDeriv_sub_apply hfd.contDiffAt hgs.contDiffAt,
        iteratedFDeriv_sub_apply hf₁.contDiffAt hf₂.contDiffAt, hs]
      change ‖J b - J a - (b - a) • J' b‖ ≤ _
      have hsub : Icc a b ⊆ Icc r t := Icc_subset_Icc ha.1 hb.2
      have hJi : IntervalIntegrable J' volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        have hc := continuousOn_iteratedFDeriv_torusSlice hU hg j.val
        exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hS (hsub hs), mem_univ y⟩)
      have hFTC : (∫ s in a..b, J' s) = J b - J a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hJi
        intro s hs
        rw [uIcc_of_le hab] at hs
        exact hasDerivAt_iteratedFDeriv_torusSlice hU hf j.val y (hS (hsub hs))
      rw [← hFTC, ← intervalIntegral.integral_const,
        ← intervalIntegral.integral_sub hJi intervalIntegrable_const,
        ← abs_of_nonneg (sub_nonneg.mpr hab)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le hab] at hs
      have hs' : s ∈ Icc r t := hsub ⟨hs.1.le, hs.2⟩
      have hd' : dist s b < d j := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
        exact (sub_lt_sub_left hs.1 _).trans (hsmall.trans_le hjδ)
      exact hclose j s hs' b hb hd' y
    _ = ε * (b - a) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, mul_comm (↑k + 1 : ℝ) η, div_mul_cancel₀ _ (by positivity)]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

private theorem continuousOn_prod_of_uniform_second {E : Type*} [PseudoMetricSpace E]
    {F : ℝ × ℝ → E} {A : Set ℝ} (h₁ : ∀ u, ContinuousOn (fun s => F (s, u)) A)
    (h₂ : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      dist u v < δ → dist (F (s, u)) (F (s, v)) < ε) :
    ContinuousOn F (A ×ˢ A) := by
  refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
  obtain ⟨δ₁, hδ₁, hmod⟩ := h₂ (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, ht⟩ := Metric.continuousOn_iff.1 (h₁ p.2) p.1 hp.1 (ε / 2)
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist => ?_⟩
  rw [Prod.dist_eq] at hdist
  have hfst : dist q.1 p.1 < δ₂ :=
    ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hsnd : dist q.2 p.2 < δ₁ :=
    ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
  exact (dist_triangle _ (F (q.1, p.2)) _).trans_lt
    ((add_lt_add (hmod q.1 hq.1 q.2 hq.2 p.2 hp.2 hsnd) (ht q.1 hq.1 hfst)).trans_eq
      (by ring))

private theorem exists_pathwise_cNorm_bound (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) (r t : ℝ≥0) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ s ∈ Icc (r : ℝ) (t : ℝ), ∀ (ψ : testFunctions),
      ‖W ω s ψ‖ ≤ B * cNorm k ψ := by
  obtain ⟨k, C, hC⟩ := hW.isDistribution ω t
  refine ⟨k, max C 0, le_max_right _ _, fun s hs ψ => ?_⟩
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ (r.coe_nonneg.trans hs.1)
  have hs' : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [hcoe]; exact hs.2)
  have h := hC s.toNNReal hs' ψ
  rw [hcoe] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg k ψ))

/-- On a compact nonnegative slab, fixed-test path continuity and the
single pathwise distribution bound imply continuity with both time
arguments varying. -/
theorem IsCylindricalWiener.continuousOn_apply_varyingTest
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (φ : ℝ → testFunctions)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => (φ p.1 : Torus2 → ℝ) (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContinuousOn (fun p : ℝ × ℝ => W ω p.1 (φ p.2))
      (Icc (r : ℝ) (t : ℝ) ×ˢ Icc (r : ℝ) (t : ℝ)) := by
  refine continuousOn_prod_of_uniform_second (F := fun p : ℝ × ℝ => W ω p.1 (φ p.2)) ?_ ?_
  · intro u
    refine ((hW.continuous ω (φ u)).comp continuous_real_toNNReal).continuousOn.congr ?_
    intro s hs
    change W ω s (φ u) = W ω (s.toNNReal : ℝ) (φ u)
    rw [Real.coe_toNNReal _ (r.coe_nonneg.trans hs.1)]
  obtain ⟨k, B, hB, hw⟩ := exists_pathwise_cNorm_bound hW ω r t
  intro ε hε
  let η := ε / (B + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hηB : B * η < ε := by
    have he : η * (B + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, hη]
  obtain ⟨δ, hδ, ht⟩ :=
    exists_cNorm_sub_le_of_contDiffOn (f := fun s => (φ s : Torus2 → ℝ)) hU hS hφ k hη
  refine ⟨δ, hδ, fun s hs u hu v hv huv => ?_⟩
  change dist (W ω s (φ u)) (W ω s (φ v)) < ε
  rw [dist_eq_norm, ← map_sub]
  have hn : cNorm k (φ u - φ v : testFunctions) ≤ η := ht u hu v hv huv
  calc
    ‖W ω s (φ u - φ v)‖ ≤ B * cNorm k (φ u - φ v : testFunctions) := hw s hs _
    _ ≤ B * η := mul_le_mul_of_nonneg_left hn hB
    _ < ε := hηB

private noncomputable def testSlice (f : ℝ → Torus2 → ℝ) (s : ℝ) : testFunctions :=
  open Classical in if h : f s ∈ testFunctions then ⟨f s, h⟩ else 0

private theorem coe_testSlice {f : ℝ → Torus2 → ℝ} {s : ℝ}
    (h : f s ∈ testFunctions) : (testSlice f s : Torus2 → ℝ) = f s := by
  simp only [testSlice, dite_eq_left h]

/-- Time-varying smooth operator kernels can be paired with the frozen
Wiener path continuously, with independent time arguments for path and
kernel. -/
theorem IsCylindricalWiener.continuousOn_pairKernel_varying
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContinuousOn (fun p : ℝ × ℝ => pairKernel (W ω p.1) (K p.2))
      (Icc (r : ℝ) (t : ℝ) ×ˢ Icc (r : ℝ) (t : ℝ)) := by
  let b := stdOrthonormalBasis ℝ Y
  let m (i j : Fin (Module.finrank ℝ Y)) (s : ℝ) (y : Torus2) :=
    inner ℝ (b j) (K s y (b i))
  have hm (i j : Fin (Module.finrank ℝ Y)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => m i j p.1 (torusProj p.2))
        (U ×ˢ (univ : Set Cover)) :=
    (innerSL ℝ (b j)).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ Y (b i)).contDiff.comp_contDiffOn hK)
  have hφ (i j : Fin (Module.finrank ℝ Y)) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Cover => (testSlice (m i j) p.1 : Torus2 → ℝ) (torusProj p.2))
        (U ×ˢ (univ : Set Cover)) := by
    apply (hm i j).congr
    intro p hp
    exact congrFun (coe_testSlice (contDiff_torusSlice (hm i j) hp.1)) _
  have hcont (i j : Fin (Module.finrank ℝ Y)) :
      ContinuousOn (fun p : ℝ × ℝ =>
        inner ℝ (W ω p.1 (testSlice (m i j) p.2)) (b i) • b j)
        (Icc (r : ℝ) (t : ℝ) ×ˢ Icc (r : ℝ) (t : ℝ)) :=
    ((hW.continuousOn_apply_varyingTest ω _ hU hS (hφ i j)).inner
      continuousOn_const).smul continuousOn_const
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => hcont i j).congr ?_
  intro p hp
  let hKs := contDiff_torusSlice hK (hS hp.2)
  change pairKernel (W ω p.1) (K p.2) =
    ∑ i, ∑ j, inner ℝ (W ω p.1 (testSlice (m i j) p.2)) (b i) • b j
  rw [pairKernel_eq_sum_matrixTests _ _ hKs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have htest : testSlice (m i j) p.2 = pairKernelMatrixTest (K p.2) hKs i j :=
    Subtype.ext (coe_testSlice (contDiff_torusSlice (hm i j) (hS hp.2)))
  rw [htest]

private theorem continuousOn_diagonal {E : Type*} [TopologicalSpace E]
    {F : ℝ × ℝ → E} {A : Set ℝ} (h : ContinuousOn F (A ×ˢ A)) :
    ContinuousOn (fun s => F (s, s)) A := by
  have hdiag : Continuous (fun s : ℝ => (s, s)) := continuous_id.prodMk continuous_id
  exact h.comp hdiag.continuousOn (fun _ hx => ⟨hx, hx⟩)

/-- The paired time derivative appearing in the frozen path integral is
continuous on the whole compact time slab, including its endpoints. -/
theorem IsCylindricalWiener.continuousOn_pairKernel_timeDerivative
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContinuousOn (fun s : ℝ => pairKernel (W ω s) (torusTimeDeriv K s))
      (Icc (r : ℝ) (t : ℝ)) := by
  let D : ℝ → Torus2 → Y →L[ℝ] Y := torusTimeDeriv K
  let F (p : ℝ × ℝ) := pairKernel (W ω p.1) (D p.2)
  let A : Set ℝ := Icc (r : ℝ) (t : ℝ)
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => D p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) := contDiffOn_torusTimeDeriv (f := K) hU hK
  have hc : ContinuousOn F (A ×ˢ A) :=
    hW.continuousOn_pairKernel_varying ω D hU (r := r) (t := t) hS hd
  exact continuousOn_diagonal (F := F) (A := A) hc

/-- The `j`-th point of the regular grid with `n + 1` cells on `[r,t]`. -/
@[expose] noncomputable def uniformSlabPoint (r t : ℝ) (n j : ℕ) : ℝ :=
  r + (t - r) * j / (n + 1)

private theorem uniformSlabPoint_first (r t : ℝ) (n : ℕ) :
    uniformSlabPoint r t n 0 = r := by simp [uniformSlabPoint]

private theorem uniformSlabPoint_last (r t : ℝ) (n : ℕ) :
    uniformSlabPoint r t n (n + 1) = t := by
  simp only [uniformSlabPoint, Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel_right₀ _ (by positivity)]
  ring

private theorem monotone_uniformSlabPoint {r t : ℝ} (hrt : r ≤ t) (n : ℕ) :
    Monotone (uniformSlabPoint r t n) := by
  intro i j hij
  dsimp only [uniformSlabPoint]
  gcongr

private theorem uniformSlabPoint_mem_Icc {r t : ℝ} (hrt : r ≤ t)
    (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) : uniformSlabPoint r t n j ∈ Icc r t := by
  have hm := monotone_uniformSlabPoint hrt n
  exact ⟨by simpa only [uniformSlabPoint_first] using hm (Nat.zero_le j),
    by simpa only [uniformSlabPoint_last] using hm hj⟩

private theorem uniformSlabPoint_width (r t : ℝ) (n j : ℕ) :
    uniformSlabPoint r t n (j + 1) - uniformSlabPoint r t n j = (t - r) / (n + 1) := by
  simp only [uniformSlabPoint, Nat.cast_add, Nat.cast_one]
  ring

private theorem tendsto_uniformSlabWidth (r t : ℝ) :
    Tendsto (fun n : ℕ => (t - r) / (n + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem tendsto_uniformSlab_riemann {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    {r t : ℝ} (hrt : r ≤ t) (hf : ContinuousOn f (Icc r t)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n + 1),
      (uniformSlabPoint r t n (j + 1) - uniformSlabPoint r t n j) •
        f (uniformSlabPoint r t n (j + 1))) atTop (𝓝 (∫ s in r..t, f s)) := by
  let q := uniformSlabPoint r t
  have hmono (n : ℕ) := monotone_uniformSlabPoint hrt n
  have hsub (n j : ℕ) (hj : j < n + 1) : Icc (q n j) (q n (j + 1)) ⊆ Icc r t :=
    Icc_subset_Icc (uniformSlabPoint_mem_Icc hrt n hj.le).1
      (uniformSlabPoint_mem_Icc hrt n (Nat.succ_le_of_lt hj)).2
  have hcell (n j : ℕ) (hj : j < n + 1) : IntervalIntegrable f volume (q n j) (q n (j + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hmono n (Nat.le_succ j))]
    exact hf.mono (hsub n j hj)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  let η := ε / (t - r + 1)
  have hrt0 : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_uniformSlabWidth r t).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  have hp : (∑ j ∈ Finset.range (n + 1), ∫ s in q n j..q n (j + 1), f s) = ∫ s in r..t, f s := by
    simpa only [q, uniformSlabPoint_first, uniformSlabPoint_last] using
      intervalIntegral.sum_integral_adjacent_intervals (hcell n)
  change dist (∑ j ∈ Finset.range (n + 1), (q n (j + 1) - q n j) • f (q n (j + 1)))
    (∫ s in r..t, f s) < ε
  rw [dist_eq_norm, ← hp, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖(q n (j + 1) - q n j) • f (q n (j + 1)) -
        ∫ s in q n j..q n (j + 1), f s‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), η * (q n (j + 1) - q n j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hjle := hmono n (Nat.le_succ j)
      rw [← intervalIntegral.integral_const,
        ← intervalIntegral.integral_sub (intervalIntegrable_const) (hcell n j hj'),
        ← abs_of_nonneg (sub_nonneg.mpr hjle)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le hjle] at hs
      have hs' : s ∈ Icc r t := hsub n j hj' ⟨hs.1.le, hs.2⟩
      have hq : q n (j + 1) ∈ Icc r t := uniformSlabPoint_mem_Icc hrt n (Nat.succ_le_of_lt hj')
      have hsmall : dist (q n (j + 1)) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_lt_sub_left hs.1 _).trans
          ((uniformSlabPoint_width r t n j).trans_lt (hN n hn))
      simpa only [dist_eq_norm] using (hclose (q n (j + 1)) hq s hs' hsmall).le
    _ = η * (t - r) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
      simp only [q, uniformSlabPoint_first, uniformSlabPoint_last]
    _ < ε := by
      have he : η * (t - r + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [he, hη]

/-- The frozen pathwise integral is the limit of its endpoint terms
minus the right-endpoint Riemann sums for the paired time derivative. -/
theorem IsCylindricalWiener.tendsto_noisePathIntegral_derivative_riemann
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    Tendsto (fun n =>
      pairKernel (W ω t) (K t) - pairKernel (W ω r) (K r) -
        ∑ j ∈ Finset.range (n + 1),
          (uniformSlabPoint r t n (j + 1) - uniformSlabPoint r t n j) •
            pairKernel (W ω (uniformSlabPoint r t n (j + 1)))
              (torusTimeDeriv K (uniformSlabPoint r t n (j + 1))))
      atTop (𝓝 (noisePathIntegral (W ω) K r t)) := by
  unfold noisePathIntegral
  have hc := hW.continuousOn_pairKernel_timeDerivative ω K hU (r := r) (t := t) hS hK
  exact tendsto_const_nhds.sub (tendsto_uniformSlab_riemann (NNReal.coe_le_coe.mpr hrt) hc)

private theorem contDiffOn_testSlice {f : ℝ → Torus2 → ℝ} {U : Set ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover =>
      (testSlice f p.1 : Torus2 → ℝ) (torusProj p.2)) (U ×ˢ (univ : Set Cover)) := by
  apply hf.congr
  intro p hp
  exact congrFun (coe_testSlice (contDiff_torusSlice hf hp.1)) _

private theorem tendsto_testSlice_grid_increment
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (f : ℝ → Torus2 → ℝ)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) :
    Tendsto (fun n =>
      ∑ j ∈ Finset.range (n + 1),
        (W ω (uniformSlabPoint r t n (j + 1)) - W ω (uniformSlabPoint r t n j))
          (testSlice f (uniformSlabPoint r t n j))) atTop
      (𝓝 (W ω t (testSlice f t) - W ω r (testSlice f r) -
        ∫ s in (r : ℝ)..(t : ℝ), W ω s (testSlice (torusTimeDeriv f) s))) := by
  let q := uniformSlabPoint (r : ℝ) (t : ℝ)
  let φ := testSlice f
  let g := torusTimeDeriv f
  let ψ := testSlice g
  let R (n : ℕ) := ∑ j ∈ Finset.range (n + 1),
    (q n (j + 1) - q n j) • W ω (q n (j + 1)) (ψ (q n (j + 1)))
  let D (n : ℕ) := ∑ j ∈ Finset.range (n + 1),
    W ω (q n (j + 1)) (φ (q n (j + 1)) - φ (q n j))
  let C := W ω t (φ t) - W ω r (φ r)
  let I := ∫ s in (r : ℝ)..(t : ℝ), W ω s (ψ s)
  have hle : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => g p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) := contDiffOn_torusTimeDeriv (f := f) hU hf
  let G (p : ℝ × ℝ) := W ω p.1 (ψ p.2)
  let A : Set ℝ := Icc (r : ℝ) (t : ℝ)
  have hψ : ContinuousOn G (A ×ˢ A) :=
    hW.continuousOn_apply_varyingTest ω ψ hU (r := r) (t := t) hS (contDiffOn_testSlice hg)
  have hψdiag : ContinuousOn (fun s : ℝ => W ω s (ψ s)) (Icc (r : ℝ) (t : ℝ)) :=
    continuousOn_diagonal (F := G) (A := A) hψ
  have hR : Tendsto R atTop (𝓝 I) := tendsto_uniformSlab_riemann hle hψdiag
  obtain ⟨k, B, hB, hw⟩ := exists_pathwise_cNorm_bound hW ω r t
  have hD0 : Tendsto (fun n => D n - R n) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hle₀ : 0 ≤ (t : ℝ) - r := sub_nonneg.mpr hle
    let η := ε / (B * ((t : ℝ) - r) + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hTaylor⟩ := exists_cNorm_timeTaylor_bound hU hS hf k hη
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_uniformSlabWidth (r : ℝ) (t : ℝ)).eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have heq : D n - R n = ∑ j ∈ Finset.range (n + 1),
        W ω (q n (j + 1)) (φ (q n (j + 1)) - φ (q n j) -
          (q n (j + 1) - q n j) • ψ (q n (j + 1))) := by
      dsimp only [D, R]
      rw [← Finset.sum_sub_distrib]
      simp only [map_sub, map_smul]
    rw [heq]
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1),
          ‖W ω (q n (j + 1)) (φ (q n (j + 1)) - φ (q n j) -
            (q n (j + 1) - q n j) • ψ (q n (j + 1)))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (B * η) * (q n (j + 1) - q n j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have ha := uniformSlabPoint_mem_Icc hle n hj'.le
        have hb := uniformSlabPoint_mem_Icc hle n (Nat.succ_le_of_lt hj')
        let a := q n j
        let b := q n (j + 1)
        have hab : a ≤ b := monotone_uniformSlabPoint hle n (Nat.le_succ j)
        have hh : b - a < δ := (uniformSlabPoint_width r t n j).trans_lt (hN n hn)
        let ηφ : testFunctions := φ b - φ a - (b - a) • ψ b
        have hcoe : (ηφ : Torus2 → ℝ) = f b - f a - (b - a) • g b := by
          change (φ b : Torus2 → ℝ) - (φ a : Torus2 → ℝ) - (b - a) • (ψ b : Torus2 → ℝ) = _
          rw [coe_testSlice (contDiff_torusSlice hf (hS hb)),
            coe_testSlice (contDiff_torusSlice hf (hS ha)),
            coe_testSlice (contDiff_torusSlice hg (hS hb))]
        have hηφ : cNorm k ηφ ≤ η * (b - a) := by
          rw [hcoe]
          exact hTaylor a ha b hb hab hh
        calc
          ‖W ω b ηφ‖ ≤ B * cNorm k ηφ := hw b hb ηφ
          _ ≤ B * (η * (b - a)) := mul_le_mul_of_nonneg_left hηφ hB
          _ = (B * η) * (b - a) := (mul_assoc _ _ _).symm
      _ = B * η * ((t : ℝ) - r) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        simp only [q, uniformSlabPoint_first, uniformSlabPoint_last]
      _ < ε := by
        have he : η * (B * ((t : ℝ) - r) + 1) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith only [he, hη]
  have hD : Tendsto D atTop (𝓝 I) := by
    simpa only [zero_add, sub_add_cancel] using hD0.add hR
  refine (tendsto_const_nhds.sub hD : Tendsto (fun n => C - D n) atTop (𝓝 (C - I))).congr ?_
  intro n
  symm
  calc
    (∑ j ∈ Finset.range (n + 1), (W ω (q n (j + 1)) - W ω (q n j)) (φ (q n j))) =
        ∑ j ∈ Finset.range (n + 1),
          (W ω (q n (j + 1)) (φ (q n (j + 1))) - W ω (q n j) (φ (q n j)) -
            W ω (q n (j + 1)) (φ (q n (j + 1)) - φ (q n j))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [LinearMap.sub_apply, map_sub]
      abel
    _ = C - D n := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => W ω (q n j) (φ (q n j)))]
      simp only [q, uniformSlabPoint_first, uniformSlabPoint_last, C, D]

private noncomputable def kernelMatrixEntry (K : ℝ → Torus2 → Y →L[ℝ] Y)
    (i j : Fin (Module.finrank ℝ Y)) (s : ℝ) (y : Torus2) : ℝ :=
  inner ℝ (stdOrthonormalBasis ℝ Y j) (K s y (stdOrthonormalBasis ℝ Y i))

private theorem contDiffOn_kernelMatrixEntry {K : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (i j : Fin (Module.finrank ℝ Y)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Cover => kernelMatrixEntry K i j p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) :=
  (innerSL ℝ (stdOrthonormalBasis ℝ Y j)).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ Y (stdOrthonormalBasis ℝ Y i)).contDiff.comp_contDiffOn hK)

private theorem kernelMatrixEntry_timeDeriv {K : ℝ → Torus2 → Y →L[ℝ] Y} {U : Set ℝ}
    (hU : IsOpen U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (i j : Fin (Module.finrank ℝ Y)) {s : ℝ} (hs : s ∈ U) :
    torusTimeDeriv (kernelMatrixEntry K i j) s = kernelMatrixEntry (torusTimeDeriv K) i j s := by
  funext y
  obtain ⟨x, rfl⟩ := torusProj_surjective y
  have hO : IsOpen (U ×ˢ (univ : Set Cover)) := hU.prod isOpen_univ
  have hp : (s, x) ∈ U ×ˢ (univ : Set Cover) := ⟨hs, mem_univ x⟩
  have hD := (hK.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun q : ℝ => (q, x)) (1, (0 : Cover)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have h := hD.hasFDerivAt.comp_hasDerivAt s hline
  have hK' : HasDerivAt (fun q => K q (torusProj x)) (torusTimeDeriv K s (torusProj x)) s :=
    h.congr_deriv h.deriv.symm
  let L := (innerSL ℝ (stdOrthonormalBasis ℝ Y j)).comp
    (ContinuousLinearMap.apply ℝ Y (stdOrthonormalBasis ℝ Y i))
  exact (L.hasFDerivAt.comp_hasDerivAt s hK').deriv

private theorem inner_pairKernel_eq_testSlice
    (w : TestDual Y) (K : ℝ → Torus2 → Y →L[ℝ] Y) {U : Set ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) {s : ℝ} (hs : s ∈ U) (j : Fin (Module.finrank ℝ Y)) :
    inner ℝ (stdOrthonormalBasis ℝ Y j) (pairKernel w (K s)) =
      ∑ i, inner ℝ (w (testSlice (kernelMatrixEntry K i j) s)) (stdOrthonormalBasis ℝ Y i) := by
  let hKs := contDiff_torusSlice hK hs
  rw [inner_pairKernel_eq_sum_matrixTests _ _ hKs]
  apply Finset.sum_congr rfl
  intro i _
  have he : testSlice (kernelMatrixEntry K i j) s = pairKernelMatrixTest (K s) hKs i j :=
    Subtype.ext (coe_testSlice (contDiff_torusSlice (contDiffOn_kernelMatrixEntry hK i j) hs))
  rw [he]

private theorem inner_noisePathIntegral_eq_testSlice
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) (j : Fin (Module.finrank ℝ Y)) :
    inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) K r t) =
      ∑ i, inner ℝ
        (W ω t (testSlice (kernelMatrixEntry K i j) t) -
          W ω r (testSlice (kernelMatrixEntry K i j) r) -
          ∫ s in (r : ℝ)..(t : ℝ),
            W ω s (testSlice (torusTimeDeriv (kernelMatrixEntry K i j)) s))
        (stdOrthonormalBasis ℝ Y i) := by
  let b := stdOrthonormalBasis ℝ Y
  let D := torusTimeDeriv K
  let H (s : ℝ) := pairKernel (W ω s) (D s)
  let L (i : Fin (Module.finrank ℝ Y)) := innerSL ℝ (b i)
  let m := fun i => kernelMatrixEntry K i j
  let F (i : Fin (Module.finrank ℝ Y)) (s : ℝ) :=
    W ω s (testSlice (torusTimeDeriv (m i)) s)
  have hle : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => D p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover)) := contDiffOn_torusTimeDeriv (f := K) hU hK
  have hc : ContinuousOn H (Icc (r : ℝ) (t : ℝ)) :=
    hW.continuousOn_pairKernel_timeDerivative ω K hU (r := r) (t := t) hS hK
  have hi : IntervalIntegrable H volume r t :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  have hF (i) : IntervalIntegrable (F i) volume r t := by
    let ψ := testSlice (torusTimeDeriv (m i))
    have hm := contDiffOn_kernelMatrixEntry hK i j
    have hh := contDiffOn_torusTimeDeriv (f := m i) hU hm
    let A := Icc (r : ℝ) (t : ℝ)
    let G (p : ℝ × ℝ) := W ω p.1 (ψ p.2)
    have hG : ContinuousOn G (A ×ˢ A) :=
      hW.continuousOn_apply_varyingTest ω ψ hU (r := r) (t := t) hS (contDiffOn_testSlice hh)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact continuousOn_diagonal (F := G) (A := A) hG
  have hrow (s : ℝ) (hs : s ∈ Icc (r : ℝ) (t : ℝ)) : L j (H s) = ∑ i, L i (F i s) := by
    change inner ℝ (b j) (pairKernel (W ω s) (D s)) = _
    rw [inner_pairKernel_eq_testSlice _ D hD (hS hs) j]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (W ω s (testSlice (kernelMatrixEntry D i j) s)) (b i) =
      inner ℝ (b i) (W ω s (testSlice (torusTimeDeriv (m i)) s))
    have he : testSlice (kernelMatrixEntry D i j) s = testSlice (torusTimeDeriv (m i)) s := by
      unfold testSlice
      rw [kernelMatrixEntry_timeDeriv hU hK i j (hS hs)]
    rw [he, real_inner_comm]
  change L j (pairKernel (W ω t) (K t) - pairKernel (W ω r) (K r) -
    ∫ s in (r : ℝ)..(t : ℝ), H s) = _
  rw [map_sub, map_sub, ← (L j).intervalIntegral_comp_comm hi]
  have ht := inner_pairKernel_eq_testSlice (W ω t) K hK (hS ⟨hle, le_rfl⟩) j
  have hr := inner_pairKernel_eq_testSlice (W ω r) K hK (hS ⟨le_rfl, hle⟩) j
  have hI : (∫ s in (r : ℝ)..(t : ℝ), L j (H s)) = ∑ i, L i (∫ s in (r : ℝ)..(t : ℝ), F i s) := by
    calc
      _ = ∫ s in (r : ℝ)..(t : ℝ), ∑ i, L i (F i s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hle] at hs
        exact hrow s hs
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun i _ =>
          ⟨(L i).integrable_comp (hF i).1, (L i).integrable_comp (hF i).2⟩)]
        simp only [(L _).intervalIntegral_comp_comm (hF _)]
  rw [hI]
  change inner ℝ (b j) (pairKernel (W ω t) (K t)) -
    inner ℝ (b j) (pairKernel (W ω r) (K r)) - _ = _
  rw [ht, hr]
  simp only [Finset.sum_sub_distrib, inner_sub_left, real_inner_comm, L, innerSL_apply_apply,
    F, m, b]

/-- Left-endpoint smooth kernel sums against Wiener increments converge
pathwise to each output coordinate of the frozen integration-by-parts
integral on the compact slab. -/
theorem IsCylindricalWiener.tendsto_inner_noisePathIntegral_grid_increment
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) (j : Fin (Module.finrank ℝ Y)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1),
      inner ℝ (stdOrthonormalBasis ℝ Y j) (pairKernel
        (W ω (uniformSlabPoint r t n (i + 1)) - W ω (uniformSlabPoint r t n i))
        (K (uniformSlabPoint r t n i)))) atTop
      (𝓝 (inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) K r t))) := by
  let b := stdOrthonormalBasis ℝ Y
  let q := uniformSlabPoint (r : ℝ) (t : ℝ)
  let m i := kernelMatrixEntry K i j
  let X (i : Fin (Module.finrank ℝ Y)) (n k : ℕ) :=
    (W ω (q n (k + 1)) - W ω (q n k)) (testSlice (m i) (q n k))
  let F (i : Fin (Module.finrank ℝ Y)) :=
    W ω t (testSlice (m i) t) - W ω r (testSlice (m i) r) -
      ∫ s in (r : ℝ)..(t : ℝ), W ω s (testSlice (torusTimeDeriv (m i)) s)
  have h (i : Fin (Module.finrank ℝ Y)) :
      Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), inner ℝ (X i n k) (b i))
        atTop (𝓝 (inner ℝ (F i) (b i))) := by
    have hi := tendsto_testSlice_grid_increment hW ω (m i) hU hrt hS
      (contDiffOn_kernelMatrixEntry hK i j)
    have hL : Continuous (fun x : Y => inner ℝ x (b i)) := continuous_id.inner continuous_const
    refine ((hL.tendsto (F i)).comp hi).congr fun n => ?_
    change inner ℝ (∑ k ∈ Finset.range (n + 1), X i n k) (b i) =
      ∑ k ∈ Finset.range (n + 1), inner ℝ (X i n k) (b i)
    rw [sum_inner]
  rw [inner_noisePathIntegral_eq_testSlice hW ω K hU hrt hS hK j]
  refine (tendsto_finsetSum Finset.univ fun i _ => h i).congr ?_
  intro n
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hs := uniformSlabPoint_mem_Icc (NNReal.coe_le_coe.mpr hrt) n (Finset.mem_range.1 hk).le
  exact (inner_pairKernel_eq_testSlice (W ω (q n (k + 1)) - W ω (q n k)) K hK (hS hs) j).symm

private noncomputable def nnSlabPoint (r t : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  (uniformSlabPoint r t n i).toNNReal

private theorem coe_nnSlabPoint {r t : ℝ≥0} (hrt : r ≤ t) (n i : ℕ) :
    (nnSlabPoint r t n i : ℝ) = uniformSlabPoint r t n i := by
  have hm := monotone_uniformSlabPoint (NNReal.coe_le_coe.mpr hrt) n (Nat.zero_le i)
  rw [uniformSlabPoint_first] at hm
  exact Real.coe_toNNReal _ (r.coe_nonneg.trans hm)

private theorem monotone_nnSlabPoint {r t : ℝ≥0} (hrt : r ≤ t) (n : ℕ) :
    Monotone (nnSlabPoint r t n) :=
  Real.toNNReal_monotone.comp (monotone_uniformSlabPoint (NNReal.coe_le_coe.mpr hrt) n)

private noncomputable def smoothGridTests (f : ℝ → Torus2 → ℝ) (r t : ℝ≥0) (n : ℕ)
    (j : Fin (n + 1)) : testFunctions :=
  testSlice f (nnSlabPoint r t n j.val)

private noncomputable def smoothGridRep (f : ℝ → Torus2 → ℝ) (v : Y)
    (r t : ℝ≥0) (n : ℕ) : ℝ × Torus2 → Y :=
  cylindricalIntervalIntegrand (fun j : Fin (n + 1) => nnSlabPoint r t n j.val)
    (fun j => nnSlabPoint r t n (j.val + 1)) (smoothGridTests f r t n) (fun _ => v)

omit [FiniteDimensional ℝ Y] in
private theorem memLp_smoothGridRep (f : ℝ → Torus2 → ℝ) (v : Y) (r t : ℝ≥0) (n : ℕ) :
    MemLp (smoothGridRep f v r t n) 2 volume :=
  memLp_cylindricalIntervalIntegrand _ _ _ _

private noncomputable def smoothGridInput (f : ℝ → Torus2 → ℝ) (v : Y)
    {r t : ℝ≥0} (hrt : r ≤ t) (n : ℕ) : cylindricalIntervalClosure Y :=
  cylindricalIntervalStepsInclusion
    ⟨(memLp_smoothGridRep f v r t n).toLp (smoothGridRep f v r t n),
      cylindricalIntervalIntegrandLp_mem_steps
        (fun _ => monotone_nnSlabPoint hrt n (Nat.le_succ _)) _ _⟩

private noncomputable def slabTestRep (f : ℝ → Torus2 → ℝ) (v : Y)
    (r t : ℝ≥0) : ℝ × Torus2 → Y :=
  (Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)).indicator (fun z => f z.1 z.2 • v)

omit [FiniteDimensional ℝ Y] in
private theorem exists_uniform_smoothGridRep_approx (f : ℝ → Torus2 → ℝ) (v : Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℝ × Torus2,
      ‖smoothGridRep f v r t n z - slabTestRep f v r t z‖ ≤
        (Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)).indicator (fun _ => ε) z := by
  let η := ε / (‖v‖ + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := exists_torusSliceJet_modulus hU hS hf 0 hη
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_uniformSlabWidth (r : ℝ) (t : ℝ)).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn z => ?_⟩
  let q := uniformSlabPoint (r : ℝ) (t : ℝ) n
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  let B (j : Fin (n + 1)) := Ioc (q j.val) (q (j.val + 1))
  have hle : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrt
  have hsub (j : Fin (n + 1)) : B j ⊆ Ioc (r : ℝ) (t : ℝ) :=
    Ioc_subset_Ioc (uniformSlabPoint_mem_Icc hle n j.isLt.le).1
      (uniformSlabPoint_mem_Icc hle n (Nat.succ_le_of_lt j.isLt)).2
  have hrep : smoothGridRep f v r t n z =
      ∑ j : Fin (n + 1), (B j).indicator (1 : ℝ → ℝ) z.1 • (f (q j.val) z.2 • v) := by
    simp only [smoothGridRep, cylindricalIntervalIntegrand, smoothGridTests, coe_nnSlabPoint hrt]
    apply Finset.sum_congr rfl
    intro j _
    have hj := uniformSlabPoint_mem_Icc hle n j.isLt.le
    rw [coe_testSlice (contDiff_torusSlice hf (hS hj))]
  rw [hrep, slabTestRep]
  by_cases hz : z ∈ D
  · have hz' : z.1 ∈ Ioc (q 0) (q (n + 1)) := by
      change z.1 ∈ Ioc (r : ℝ) (t : ℝ) at hz
      simpa only [q, uniformSlabPoint_first, uniformSlabPoint_last] using hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioc_subset_biUnion_Ioc (n + 1) q hz')
    obtain ⟨hjN, hj⟩ := mem_iUnion.1 hj
    let i : Fin (n + 1) := ⟨j, Finset.mem_range.1 hjN⟩
    have hi : z.1 ∈ B i := hj
    have hsum : (∑ j : Fin (n + 1), (B j).indicator (1 : ℝ → ℝ) z.1 •
        (f (q j.val) z.2 • v)) = f (q i.val) z.2 • v := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [indicator_of_mem hi]
      · intro j _ hji
        have hp := (monotone_uniformSlabPoint hle n).pairwise_disjoint_on_Ioc_succ
          (show j.val ≠ i.val from fun h => hji (Fin.ext h))
        have hnB : z.1 ∉ B j := fun hj' => Set.disjoint_left.1 hp hj' hi
        simp [indicator_of_notMem hnB]
    rw [indicator_of_mem hz, indicator_of_mem hz, hsum, ← sub_smul, norm_smul]
    have hq := uniformSlabPoint_mem_Icc hle n i.isLt.le
    have hzt : z.1 ∈ Icc (r : ℝ) (t : ℝ) := ⟨hz.1.le, hz.2⟩
    have hs : dist (q i.val) z.1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.1.le), neg_sub]
      exact (sub_le_sub_right hi.2 _).trans_lt
        ((uniformSlabPoint_width r t n i.val).trans_lt (hN n hn))
    obtain ⟨x, hx⟩ := torusProj_surjective z.2
    have hb := hclose (q i.val) hq z.1 hzt hs x
    rw [← iteratedFDeriv_sub_apply ((contDiff_torusSlice hf (hS hq)).of_le zero_le).contDiffAt
      ((contDiff_torusSlice hf (hS hzt)).of_le zero_le).contDiffAt, norm_iteratedFDeriv_zero] at hb
    have hval : ‖f (q i.val) z.2 - f z.1 z.2‖ ≤ η := by
      simpa only [Pi.sub_apply, Function.comp_apply, hx] using hb
    have he : η * (‖v‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right hval (norm_nonneg v)).trans (by nlinarith only [he, hη])
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    have hnB (j : Fin (n + 1)) : z.1 ∉ B j := fun hj => hz (hsub j hj)
    simp [hnB]

private theorem exists_smoothGridInput_limit (f : ℝ → Torus2 → ℝ) (v : Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) :
    ∃ F : cylindricalIntervalClosure Y, Tendsto (smoothGridInput f v hrt) atTop (𝓝 F) ∧
      (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] slabTestRep f v r t := by
  let g := smoothGridInput f v hrt
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  let R := smoothGridRep f v r t
  let F₀ := slabTestRep f v r t
  have hrep (n : ℕ) : (g n : Lp Y 2 μ) =ᵐ[μ] R n :=
    (memLp_smoothGridRep f v r t n).coeFn_toLp
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hsub : D ⊆ Icc (r : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2) :=
    fun z hz => ⟨⟨hz.1.le, hz.2⟩, mem_univ z.2⟩
  have hfin : μ D ≠ ∞ := ne_top_of_le_ne_top
    (isCompact_Icc.prod isCompact_univ).measure_ne_top (measure_mono hsub)
  let c := μ.real D
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hC : CauchySeq g := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    let η := ε / (2 * (c + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := exists_uniform_smoothGridRep_approx f v hU hrt hS hf hη
    refine ⟨N, fun m hm n hn => ?_⟩
    let S := (g m : Lp Y 2 μ) - (g n : Lp Y 2 μ)
    rw [dist_eq_norm]
    change ‖S‖ < ε
    have hB : ∀ᵐ z ∂μ, ‖S z‖ ^ 2 ≤ D.indicator (fun _ => (2 * η) ^ 2) z := by
      filter_upwards [Lp.coeFn_sub (g m : Lp Y 2 μ) (g n : Lp Y 2 μ), hrep m, hrep n]
        with z hS' hgm hgn
      change S z = _ at hS'
      rw [hS', Pi.sub_apply, hgm, hgn]
      have h := norm_sub_le (R m z - F₀ z) (R n z - F₀ z)
      rw [sub_sub_sub_cancel_right] at h
      have h₁ := hN m hm z
      have h₂ := hN n hn z
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz] at h₁ h₂ ⊢
        have h₃ : ‖R m z - R n z‖ ≤ 2 * η := h.trans ((add_le_add h₁ h₂).trans_eq (by ring))
        exact pow_le_pow_left₀ (norm_nonneg _) h₃ 2
      · rw [indicator_of_notMem hz] at h₁ h₂ ⊢
        have h₃ : ‖R m z - R n z‖ = 0 :=
          le_antisymm (h.trans ((add_le_add h₁ h₂).trans_eq (zero_add 0))) (norm_nonneg _)
        simp [h₃]
    have hsq : ‖S‖ ^ 2 ≤ (2 * η) ^ 2 * c := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      have hnorm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable S)).1 (Lp.memLp S)
      have hbound : Integrable (D.indicator fun _ => (2 * η) ^ 2) μ :=
        (integrableOn_const hfin).integrable_indicator hD
      calc
        _ ≤ ∫ z, D.indicator (fun _ => (2 * η) ^ 2) z ∂μ := integral_mono_ae hnorm hbound hB
        _ = _ := by rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm]
    apply (sq_lt_sq₀ (norm_nonneg S) hε.le).1
    calc
      _ ≤ (2 * η) ^ 2 * c := hsq
      _ < (2 * η) ^ 2 * (c + 1) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith only [sq_nonneg c, hc]) (by positivity)
      _ = ε ^ 2 := by
        have he : η * (2 * (c + 1)) = ε := div_mul_cancel₀ _ (by positivity)
        rw [← mul_pow, mul_assoc, mul_left_comm (2 : ℝ) η, he]
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨F, hF, ?_⟩
  have hlp : Tendsto (fun n => (g n : Lp Y 2 μ)) atTop (𝓝 (F : Lp Y 2 μ)) :=
    (continuous_subtype_val.tendsto F).comp hF
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hlp).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.2 hrep] with z hz hzrep
  have hlim₀ : Tendsto (fun n => R n z) atTop (𝓝 (F₀ z)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_uniform_smoothGridRep_approx f v hU hrt hS hf (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hN n hn z).trans_lt ?_
    by_cases hz' : z ∈ D
    · rw [indicator_of_mem hz']
      exact half_lt_self hε
    · rw [indicator_of_notMem hz']
      exact hε
  exact tendsto_nhds_unique (hz.congr fun n => hzrep (k n)) (hlim₀.comp hk.tendsto_atTop)

section L2Comparison

variable [IsProbabilityMeasure P]

private theorem ae_cylindricalIntegration_smoothGridInput
    (hW : IsCylindricalWiener 𝓕 P W) (f : ℝ → Torus2 → ℝ) (v : Y)
    {r t : ℝ≥0} (hrt : r ≤ t) (n : ℕ) :
    (hW.cylindricalIntegration (smoothGridInput f v hrt n) : Ω → ℝ) =ᵐ[P] fun ω =>
      inner ℝ (∑ j ∈ Finset.range (n + 1),
        (W ω (uniformSlabPoint r t n (j + 1)) - W ω (uniformSlabPoint r t n j))
          (testSlice f (uniformSlabPoint r t n j))) v := by
  let l (j : Fin (n + 1)) := nnSlabPoint r t n j.val
  let u (j : Fin (n + 1)) := nnSlabPoint r t n (j.val + 1)
  let φ := smoothGridTests f r t n
  have h : ∀ j, l j ≤ u j := fun j => monotone_nnSlabPoint hrt n (Nat.le_succ j.val)
  unfold smoothGridInput
  change (hW.cylindricalIntegration (cylindricalIntervalStepsInclusion
    ⟨cylindricalIntervalIntegrandLp l u φ (fun _ => v),
      cylindricalIntervalIntegrandLp_mem_steps h φ (fun _ => v)⟩) : Ω → ℝ) =ᵐ[P] _
  rw [hW.cylindricalIntegration_apply_intervals h φ (fun _ => v)]
  have hL := (hW.memLp_two_integral_sq_cylindricalIntervalIntegral h φ (fun _ => v)).1
  refine hL.coeFn_toLp.trans ?_
  filter_upwards with ω
  simp only [Function.comp_apply, cylindricalIntervalIntegral, testedWienerPath, sum_inner,
    LinearMap.sub_apply, inner_sub_left, l, u, φ, smoothGridTests, coe_nnSlabPoint hrt]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem exists_ae_testSlice_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f : ℝ → Torus2 → ℝ) (v : Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set Cover))) :
    ∃ F : cylindricalIntervalClosure Y,
      ((F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] slabTestRep f v r t) ∧
      (fun ω => inner ℝ
        (W ω t (testSlice f t) - W ω r (testSlice f r) -
          ∫ s in (r : ℝ)..(t : ℝ), W ω s (testSlice (torusTimeDeriv f) s)) v) =ᵐ[P]
        (hW.cylindricalIntegration F : Ω → ℝ) := by
  obtain ⟨F, hF, hrep⟩ := exists_smoothGridInput_limit f v hU hrt hS hf
  refine ⟨F, hrep, ?_⟩
  let I := hW.cylindricalIntegration
  have hI : Tendsto (fun n => I (smoothGridInput f v hrt n)) atTop (𝓝 (I F)) :=
    (I.continuous.tendsto F).comp hF
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hI).exists_seq_tendsto_ae
  have hstep := ae_all_iff.2 (ae_cylindricalIntegration_smoothGridInput hW f v hrt)
  filter_upwards [hlim, hstep] with ω hω hs
  have hC : Continuous (fun x : Y => inner ℝ x v) := continuous_id.inner continuous_const
  have hpath := (hC.tendsto _).comp (tendsto_testSlice_grid_increment hW ω f hU hrt hS hf)
  exact tendsto_nhds_unique (hpath.comp hk.tendsto_atTop) (hω.congr fun n => hs (k n))

/-- Each output coordinate of the frozen integral for a jointly smooth
operator-valued kernel agrees almost everywhere with the closed-domain
cylindrical integral of its deterministic matrix row on `(r,t]`. -/
theorem IsCylindricalWiener.exists_ae_inner_noisePathIntegral_eq_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (K : ℝ → Torus2 → Y →L[ℝ] Y)
    {U : Set ℝ} (hU : IsOpen U) {r t : ℝ≥0} (hrt : r ≤ t)
    (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) (j : Fin (Module.finrank ℝ Y)) :
    ∃ F : cylindricalIntervalClosure Y,
      ((F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)).indicator (fun z =>
          ∑ i, inner ℝ (stdOrthonormalBasis ℝ Y j)
            (K z.1 z.2 (stdOrthonormalBasis ℝ Y i)) • stdOrthonormalBasis ℝ Y i)) ∧
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ Y j) (noisePathIntegral (W ω) K r t)) =ᵐ[P]
        (hW.cylindricalIntegration F : Ω → ℝ) := by
  let b := stdOrthonormalBasis ℝ Y
  let m (i : Fin (Module.finrank ℝ Y)) := kernelMatrixEntry K i j
  have h (i : Fin (Module.finrank ℝ Y)) :=
    exists_ae_testSlice_cylindricalIntegration hW (m i) (b i) hU hrt hS
      (contDiffOn_kernelMatrixEntry hK i j)
  choose G hrepr hprob using h
  refine ⟨∑ i, G i, ?_, ?_⟩
  · let μ : Measure (ℝ × Torus2) := volume
    have hcoe : ((∑ i, G i : cylindricalIntervalClosure Y) : Lp Y 2 μ) =
        ∑ i, (G i : Lp Y 2 μ) :=
      map_sum (cylindricalIntervalClosure Y).subtype G Finset.univ
    rw [hcoe]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (G i : Lp Y 2 μ)),
      ae_all_iff.2 hrepr] with z hz hg
    rw [hz]
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD]
      apply Finset.sum_congr rfl
      intro i _
      rw [hg i, slabTestRep, indicator_of_mem hzD]
      rfl
    · rw [indicator_of_notMem hzD]
      apply Finset.sum_eq_zero
      intro i _
      rw [hg i, slabTestRep, indicator_of_notMem hzD]
  · rw [map_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => hW.cylindricalIntegration (G i)),
      ae_all_iff.2 hprob] with ω hI hω
    rw [inner_noisePathIntegral_eq_testSlice hW ω K hU hrt hS hK j, hI]
    exact Finset.sum_congr rfl fun i _ => hω i

end L2Comparison

end YangMillsGlobal
