/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Uniqueness of smooth solutions on a compact time interval

For the difference of two connections, use the covariant derivative at their midpoint.
The curvature difference is its covariant curl. In the energy identity the curl term
gives minus the squared curvature difference, and the remaining bracket terms are
bounded by the connection difference energy.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def smoothUniq_lift {E : Type*} (f : ℝ → Torus2 → E)
    (q : ℝ × (Fin 2 → ℝ)) : E :=
  f q.1 (torusProj q.2)

private theorem smoothUniq_continuous_slab {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (smoothUniq_lift f) (I ×ˢ univ)) :
    Continuous (fun q : I × Torus2 => f q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun q => ⟨q.1.property, mem_univ _⟩)

private theorem smoothUniq_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (smoothUniq_lift f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem smoothUniq_partial_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (smoothUniq_lift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (smoothUniq_lift (fun t => torusPartial j (f t))) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ (smoothUniq_lift f) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (smoothUniq_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [show smoothUniq_lift (fun s => torusPartial j (f s)) (t, y) =
    torusPartial j (f t) (torusProj y) from rfl, torusPartial_torusProj hs, hsp.fderiv]
  rfl

private theorem smoothUniq_comp_lift {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → Torus2 → E} {m : ℕ∞ω} {I : Set ℝ}
    (hf : ContDiffOn ℝ m (smoothUniq_lift f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (smoothUniq_lift (fun t x => L (f t x))) (I ×ˢ univ) :=
  L.contDiff.comp_contDiffOn hf

private theorem smoothUniq_bracket_lift (S : YMHSetting n 𝔤 V) {f g : ℝ → Torus2 → 𝔤}
    {m : ℕ∞ω} {I : Set ℝ}
    (hf : ContDiffOn ℝ m (smoothUniq_lift f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ m (smoothUniq_lift g) (I ×ˢ univ)) :
    ContDiffOn ℝ m (smoothUniq_lift (fun t x => S.bracket (f t x) (g t x))) (I ×ˢ univ) :=
  (smoothUniq_comp_lift S.bracket.toContinuousBilinearMap hf).clm_apply hg

private theorem smoothUniq_curvature_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (smoothUniq_lift B) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (smoothUniq_lift (fun t x => curvature S (B t) x 0 1))
      (Icc a b ×ˢ univ) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hcomp (j : Fin 2) := smoothUniq_comp_lift (p j) hB
  exact ((smoothUniq_partial_lift hab (hcomp 1) 0).sub
    (smoothUniq_partial_lift hab (hcomp 0) 1)).add
    (smoothUniq_bracket_lift S ((hcomp 0).of_le (by simp)) ((hcomp 1).of_le (by simp)))

private theorem smoothUniq_covD_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (smoothUniq_lift B) (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ (m + 1) (smoothUniq_lift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (smoothUniq_lift (fun t x => covD S.bracket (B t) j (f t) x))
      (Icc a b ×ˢ univ) := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  exact (smoothUniq_partial_lift hab hf j).add
    (smoothUniq_bracket_lift S (smoothUniq_comp_lift p hB)
      (hf.of_le (by simp)))

private theorem smoothUniq_integrable {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [FiniteDimensional ℝ 𝔤] in
private theorem smoothUniq_partial_sub {u v : Torus2 → 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y - v y) x = torusPartial j u x - torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have hd : DifferentiableAt ℝ ((fun z => u z - v z) ∘ torusProj) y := hu'.sub hv'
  rw [torusPartial_torusProj hd, torusPartial_torusProj hu', torusPartial_torusProj hv']
  exact DFunLike.congr_fun (fderiv_sub hu' hv') _

private theorem smoothUniq_bracket_midpoint (S : YMHSetting n 𝔤 V) (u u' v v' : 𝔤) :
    S.bracket u v - S.bracket u' v' =
      S.bracket ((1 / 2 : ℝ) • (u + u')) (v - v') +
        S.bracket (u - u') ((1 / 2 : ℝ) • (v + v')) := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

private theorem smoothUniq_covD_sub (S : YMHSetting n 𝔤 V) (A A' : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j u x - covD S.bracket A' j v x =
      covD S.bracket (fun y => (1 / 2 : ℝ) • (A y + A' y)) j (fun y => u y - v y) x +
        S.bracket (A x j - A' x j) ((1 / 2 : ℝ) • (u x + v x)) := by
  unfold covD
  rw [smoothUniq_partial_sub hu hv]
  have hbr := smoothUniq_bracket_midpoint S (A x j) (A' x j) (u x) (v x)
  change _ = _ - _ + S.bracket ((1 / 2 : ℝ) • (A x j + A' x j)) (u x - v x) + _
  rw [add_assoc, ← hbr]
  abel

private theorem smoothUniq_curvature_sub (S : YMHSetting n 𝔤 V)
    {A A' : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (x : Torus2) :
    curvature S A x 0 1 - curvature S A' x 0 1 =
      covD S.bracket (fun y => (1 / 2 : ℝ) • (A y + A' y)) 0 (fun y => A y 1 - A' y 1) x -
        covD S.bracket (fun y => (1 / 2 : ℝ) • (A y + A' y)) 1 (fun y => A y 0 - A' y 0) x := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have ha (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    (p j).contDiff.comp hA
  have ha' (j : Fin 2) : ContDiff ℝ 1 ((fun y => A' y j) ∘ torusProj) :=
    (p j).contDiff.comp hA'
  unfold curvature covD
  rw [smoothUniq_partial_sub (ha 1) (ha' 1), smoothUniq_partial_sub (ha 0) (ha' 0)]
  have hbr := smoothUniq_bracket_midpoint S (A x 0) (A' x 0) (A x 1) (A' x 1)
  rw [S.bracket_swap ((1 / 2 : ℝ) • (A x 1 + A' x 1)) (A x 0 - A' x 0)] at hbr
  change _ = _ - _ + S.bracket ((1 / 2 : ℝ) • (A x 0 + A' x 0)) (A x 1 - A' x 1) -
    (_ - _ + S.bracket ((1 / 2 : ℝ) • (A x 1 + A' x 1)) (A x 0 - A' x 0))
  calc
    _ = (torusPartial 0 (fun y => A y 1) x - torusPartial 0 (fun y => A' y 1) x) -
        (torusPartial 1 (fun y => A y 0) x - torusPartial 1 (fun y => A' y 0) x) +
        (S.bracket (A x 0) (A x 1) - S.bracket (A' x 0) (A' x 1)) := by abel
    _ = _ := by rw [hbr]; abel

private theorem smoothUniq_zero_energy {E : ℝ → ℝ} {a b C : ℝ}
    (hE : ContinuousOn E (Icc a b)) (ha : E a = 0) (hab : a ≤ b)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hderiv : ∀ t ∈ interior (Icc a b), ∃ v, HasDerivAt E v t ∧ v ≤ C * E t) :
    ∀ t ∈ Icc a b, E t = 0 := by
  let w : ℝ → ℝ := fun t => Real.exp (-C * t)
  have hw (t : ℝ) : HasDerivAt w (-C * w t) t := by
    have hd := (Real.hasDerivAt_exp (-C * t)).comp t ((hasDerivAt_id t).const_mul (-C))
    change HasDerivAt w (w t * (-C * 1)) t at hd
    simpa only [mul_one, mul_comm] using hd
  have hd (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      ∃ v, HasDerivAt (fun s => w s * E s) v t ∧ v ≤ 0 := by
    obtain ⟨v, hv, hle⟩ := hderiv t ht
    refine ⟨_, (hw t).mul hv, ?_⟩
    have hp : 0 ≤ w t := (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left hle hp
    linarith only [hm, show -C * w t * E t + w t * (C * E t) = 0 by ring]
  have hanti : AntitoneOn (fun s => w s * E s) (Icc a b) := by
    have hwc : Continuous w := by fun_prop
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hwc.continuousOn.mul hE)
    · intro t ht
      obtain ⟨_, hv, _⟩ := hd t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hv, hle⟩ := hd t ht
      change deriv (fun s => w s * E s) t ≤ 0
      rwa [hv.deriv]
  intro t ht
  have hle := hanti (left_mem_Icc.mpr hab) ht ht.1
  change w t * E t ≤ w a * E a at hle
  rw [ha, mul_zero] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hnonneg t ht)

private theorem smoothUniq_continuous_integral {I : Set ℝ} [LocallyCompactSpace I]
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun q : I × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (t : I) x => f t x) hf isCompact_univ

private theorem smoothUniq_integral_derivative {I : Set ℝ} [CompactSpace I]
    {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : I × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : I × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ interior I, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ interior I := isOpen_interior.mem_nhds ht
  have htI := interior_subset ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (interior_subset hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    (smoothUniq_integrable (hcont f hf t htI)) (hcont df hdf t htI).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Filter.Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem smoothUniq_pointwise_energy (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    (hB' : IsYMFlowOn S (Icc a b) B') {t : ℝ} (ht : t ∈ interior (Icc a b)) (x : Torus2)
    (hf : ContDiff ℝ 1 ((fun y => curvature S (B t) y 0 1) ∘ torusProj))
    (hf' : ContDiff ℝ 1 ((fun y => curvature S (B' t) y 0 1) ∘ torusProj)) :
    let p := fun (j : Fin 2) (s : ℝ) (y : Torus2) => B s y j - B' s y j
    let M := fun y => (1 / 2 : ℝ) • (B t y + B' t y)
    let f := fun y => curvature S (B t) y 0 1
    let f' := fun y => curvature S (B' t) y 0 1
    let flux := fun j => covD S.bracket M j (fun y => f y - f' y) x +
      S.bracket (p j t x) ((1 / 2 : ℝ) • (f x + f' x))
    HasDerivAt (fun s => ‖p 0 s x‖ ^ 2 + ‖p 1 s x‖ ^ 2)
      (2 * (inner ℝ (-flux 1) (p 0 t x) + inner ℝ (flux 0) (p 1 t x))) t := by
  dsimp only
  let p (j : Fin 2) (s : ℝ) (y : Torus2) := B s y j - B' s y j
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let f (y : Torus2) := curvature S (B t) y 0 1
  let f' (y : Torus2) := curvature S (B' t) y 0 1
  let flux (j : Fin 2) := covD S.bracket (fun y => (1 / 2 : ℝ) • (B t y + B' t y)) j
    (fun y => f y - f' y) x + S.bracket (p j t x) ((1 / 2 : ℝ) • (f x + f' x))
  have hq (j : Fin 2) :
      covD S.bracket (B t) j f x - covD S.bracket (B' t) j f' x = flux j :=
    smoothUniq_covD_sub S (B t) (B' t) hf hf' j x
  have hvel (j : Fin 2) : HasDerivAt (fun s => p j s x)
      (-(covDivCurvature S (B t) x j) - -(covDivCurvature S (B' t) x j)) t :=
    ((proj j).hasFDerivAt.comp_hasDerivAt t (hB.2 t ht x)).sub
      ((proj j).hasFDerivAt.comp_hasDerivAt t (hB'.2 t ht x))
  have hv₀ : HasDerivAt (fun s => p 0 s x) (-flux 1) t := by
    rw [← hq 1, neg_sub]
    simpa only [covDivCurvature_apply_zero, sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm]
      using hvel 0
  have hv₁ : HasDerivAt (fun s => p 1 s x) (flux 0) t := by
    rw [← hq 0]
    simpa only [covDivCurvature_apply_one, neg_neg] using hvel 1
  have hv := hv₀.norm_sq.add hv₁.norm_sq
  have heq : 2 * inner ℝ (p 0 t x) (-flux 1) + 2 * inner ℝ (p 1 t x) (flux 0) =
      2 * (inner ℝ (-flux 1) (p 0 t x) + inner ℝ (flux 0) (p 1 t x)) := by
    rw [real_inner_comm (p 0 t x), real_inner_comm (p 1 t x), mul_add]
  rw [heq] at hv
  exact hv

private theorem smoothUniq_bracket_bound (S : YMHSetting n 𝔤 V) (u v w : 𝔤)
    {N : ℝ} (hN : ‖v‖ ≤ N) :
    |inner ℝ (S.bracket u v) w| ≤ (‖S.bracket.toContinuousBilinearMap‖ * N) * ‖u‖ * ‖w‖ := by
  let br := S.bracket.toContinuousBilinearMap
  have hop : ‖S.bracket u v‖ ≤ ‖br‖ * ‖u‖ * ‖v‖ := calc
    ‖S.bracket u v‖ ≤ ‖br u‖ * ‖v‖ := (br u).le_opNorm v
    _ ≤ _ := by gcongr; exact br.le_opNorm u
  calc
    _ ≤ ‖S.bracket u v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖br‖ * ‖u‖ * N) * ‖w‖ := by
      exact mul_le_mul_of_nonneg_right
        (hop.trans (mul_le_mul_of_nonneg_left hN (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
        (norm_nonneg _)
    _ = _ := by change _ = (‖br‖ * N) * ‖u‖ * ‖w‖; ring

private theorem smoothUniq_energy_bound (S : YMHSetting n 𝔤 V)
    {A A' : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (hf : ContDiff ℝ 1 ((fun y => curvature S A y 0 1) ∘ torusProj))
    (hf' : ContDiff ℝ 1 ((fun y => curvature S A' y 0 1) ∘ torusProj))
    {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ x, ‖(1 / 2 : ℝ) • (curvature S A x 0 1 + curvature S A' x 0 1)‖ ≤ N) :
    let p := fun (j : Fin 2) (x : Torus2) => A x j - A' x j
    let M := fun x => (1 / 2 : ℝ) • (A x + A' x)
    let f := fun x => curvature S A x 0 1
    let f' := fun x => curvature S A' x 0 1
    let flux := fun (j : Fin 2) x => covD S.bracket M j (fun y => f y - f' y) x +
      S.bracket (p j x) ((1 / 2 : ℝ) • (f x + f' x))
    (∫ x, 2 * (inner ℝ (-flux 1 x) (p 0 x) + inner ℝ (flux 0 x) (p 1 x))) ≤
      (2 * (‖S.bracket.toContinuousBilinearMap‖ * N)) *
        ∫ x, ‖p 0 x‖ ^ 2 + ‖p 1 x‖ ^ 2 := by
  let p (j : Fin 2) (x : Torus2) := A x j - A' x j
  let M (x : Torus2) := (1 / 2 : ℝ) • (A x + A' x)
  let f (x : Torus2) := curvature S A x 0 1
  let f' (x : Torus2) := curvature S A' x 0 1
  let e (x : Torus2) := f x - f' x
  let F (x : Torus2) := (1 / 2 : ℝ) • (f x + f' x)
  let Q (j : Fin 2) (x : Torus2) := covD S.bracket M j e x
  let R (j : Fin 2) (x : Torus2) := S.bracket (p j x) (F x)
  let rate (x : Torus2) :=
    2 * (inner ℝ (-(Q 1 x + R 1 x)) (p 0 x) + inner ℝ (Q 0 x + R 0 x) (p 1 x))
  let density (x : Torus2) := ‖p 0 x‖ ^ 2 + ‖p 1 x‖ ^ 2
  let K := ‖S.bracket.toContinuousBilinearMap‖ * N
  change (∫ x, rate x) ≤ (2 * K) * ∫ x, density x
  let diff (x : Torus2) := inner ℝ (Q 0 x) (p 1 x) - inner ℝ (Q 1 x) (p 0 x)
  let react (x : Torus2) := inner ℝ (R 0 x) (p 1 x) - inner ℝ (R 1 x) (p 0 x)
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hM : ContDiff ℝ 1 (M ∘ torusProj) := (hA.add hA').const_smul _
  have hp (j : Fin 2) : ContDiff ℝ 1 (p j ∘ torusProj) :=
    ((proj j).contDiff.comp hA).sub ((proj j).contDiff.comp hA')
  have he : ContDiff ℝ 1 (e ∘ torusProj) := hf.sub hf'
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := (hf.add hf').const_smul _
  have hcp (j : Fin 2) := continuous_of_continuous_comp_torusProj (hp j).continuous
  have hcq (j : Fin 2) : Continuous (Q j) := continuous_covD_bracket S hM he j
  have hcr (j : Fin 2) : Continuous (R j) :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hcp j)).clm_apply
      (continuous_of_continuous_comp_torusProj hF.continuous)
  have hqi (j k : Fin 2) : Integrable (fun x => inner ℝ (Q j x) (p k x)) volume :=
    smoothUniq_integrable ((hcq j).inner (hcp k))
  have hdif : Integrable diff volume := (hqi 0 1).sub (hqi 1 0)
  have hreact : Integrable react volume :=
    smoothUniq_integrable (((hcr 0).inner (hcp 1)).sub ((hcr 1).inner (hcp 0)))
  have hdi : Integrable density volume :=
    smoothUniq_integrable (((hcp 0).norm.pow 2).add ((hcp 1).norm.pow 2))
  have hreactBound (x : Torus2) : react x ≤ K * density x := by
    have h₀ := (le_abs_self _).trans
      (smoothUniq_bracket_bound S (p 0 x) (F x) (p 1 x) (hbound x))
    have h₁ := (neg_le_abs _).trans
      (smoothUniq_bracket_bound S (p 1 x) (F x) (p 0 x) (hbound x))
    have hs := mul_nonneg (show 0 ≤ K from mul_nonneg (norm_nonneg _) hN)
      (sq_nonneg (‖p 0 x‖ - ‖p 1 x‖))
    change inner ℝ (R 0 x) (p 1 x) ≤ K * ‖p 0 x‖ * ‖p 1 x‖ at h₀
    change -inner ℝ (R 1 x) (p 0 x) ≤ K * ‖p 1 x‖ * ‖p 0 x‖ at h₁
    change inner ℝ (R 0 x) (p 1 x) - inner ℝ (R 1 x) (p 0 x) ≤
      K * (‖p 0 x‖ ^ 2 + ‖p 1 x‖ ^ 2)
    nlinarith only [h₀, h₁, hs]
  -- Moving both derivatives onto the connection difference gives the negative curvature square.
  have hdiff_nonpos : (∫ x, diff x) ≤ 0 := by
    have hby (j k : Fin 2) := integral_inner_covD_eq_neg S hM he (hp k) j
    have hcurl (x : Torus2) : e x = covD S.bracket M 0 (p 1) x - covD S.bracket M 1 (p 0) x :=
      smoothUniq_curvature_sub S hA hA' x
    have hce := continuous_of_continuous_comp_torusProj he.continuous
    have hi (j k : Fin 2) :
        Integrable (fun x => inner ℝ (e x) (covD S.bracket M j (p k) x)) volume :=
      smoothUniq_integrable (hce.inner (continuous_covD_bracket S hM (hp k) j))
    have hneg : (∫ x, diff x) = -(∫ x, ‖e x‖ ^ 2) := calc
      _ = -(∫ x, inner ℝ (e x) (covD S.bracket M 0 (p 1) x)) -
          -(∫ x, inner ℝ (e x) (covD S.bracket M 1 (p 0) x)) := by
        unfold diff
        change (∫ x, inner ℝ (covD S.bracket M 0 e x) (p 1 x) -
          inner ℝ (covD S.bracket M 1 e x) (p 0 x)) = _
        rw [integral_sub (hqi 0 1) (hqi 1 0), hby 0 1, hby 1 0]
      _ = _ := by
        rw [neg_sub_neg, ← neg_sub, ← integral_sub (hi 0 1) (hi 1 0)]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← inner_sub_right, ← hcurl, real_inner_self_eq_norm_sq]
    rw [hneg]
    exact neg_nonpos.mpr (integral_nonneg fun x => sq_nonneg _)
  have hsplit (x : Torus2) : rate x = 2 * (diff x + react x) := by
    simp only [rate, diff, react, inner_neg_left, inner_add_left]
    ring
  calc
    (∫ x, rate x) = 2 * ((∫ x, diff x) + ∫ x, react x) := by
      simp_rw [hsplit]
      rw [integral_const_mul, integral_add hdif hreact]
    _ ≤ 2 * (∫ x, K * density x) := by
      have hrle := integral_mono hreact (hdi.const_mul K) hreactBound
      linarith only [hrle, hdiff_nonpos]
    _ = _ := by simp only [integral_const_mul, mul_assoc]

theorem isYMFlowOn_Icc_unique (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    (hB' : IsYMFlowOn S (Icc a b) B') (h : B a = B' a) : ∀ t ∈ Icc a b, B t = B' t := by
  by_cases hab : a < b
  · let I := Icc a b
    let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let p (j : Fin 2) (t : ℝ) (x : Torus2) := B t x j - B' t x j
    let M (t : ℝ) (x : Torus2) := (1 / 2 : ℝ) • (B t x + B' t x)
    let f (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
    let f' (t : ℝ) (x : Torus2) := curvature S (B' t) x 0 1
    let e (t : ℝ) (x : Torus2) := f t x - f' t x
    let F (t : ℝ) (x : Torus2) := (1 / 2 : ℝ) • (f t x + f' t x)
    let Q (j : Fin 2) (t : ℝ) (x : Torus2) := covD S.bracket (M t) j (e t) x
    let R (j : Fin 2) (t : ℝ) (x : Torus2) := S.bracket (p j t x) (F t x)
    let v₀ (t : ℝ) (x : Torus2) := -(Q 1 t x + R 1 t x)
    let v₁ (t : ℝ) (x : Torus2) := Q 0 t x + R 0 t x
    let density (t : ℝ) (x : Torus2) := ‖p 0 t x‖ ^ 2 + ‖p 1 t x‖ ^ 2
    let rate (t : ℝ) (x : Torus2) :=
      2 * (inner ℝ (v₀ t x) (p 0 t x) + inner ℝ (v₁ t x) (p 1 t x))
    let E (t : ℝ) := ∫ x, density t x
    let E' (t : ℝ) := ∫ x, rate t x
    let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have hB₁ : ContDiffOn ℝ 1 (smoothUniq_lift B) (I ×ˢ univ) := hB.1.of_le (by simp)
    have hB'₁ : ContDiffOn ℝ 1 (smoothUniq_lift B') (I ×ˢ univ) := hB'.1.of_le (by simp)
    have hp (j : Fin 2) : ContDiffOn ℝ 1 (smoothUniq_lift (p j)) (I ×ˢ univ) :=
      (smoothUniq_comp_lift (proj j) hB₁).sub (smoothUniq_comp_lift (proj j) hB'₁)
    have hM : ContDiffOn ℝ 1 (smoothUniq_lift M) (I ×ˢ univ) :=
      (hB₁.add hB'₁).const_smul _
    have hf : ContDiffOn ℝ 1 (smoothUniq_lift f) (I ×ˢ univ) :=
      smoothUniq_curvature_lift S hab (hB.1.of_le (by simp))
    have hf' : ContDiffOn ℝ 1 (smoothUniq_lift f') (I ×ˢ univ) :=
      smoothUniq_curvature_lift S hab (hB'.1.of_le (by simp))
    have he : ContDiffOn ℝ 1 (smoothUniq_lift e) (I ×ˢ univ) := hf.sub hf'
    have hF : ContDiffOn ℝ 1 (smoothUniq_lift F) (I ×ˢ univ) := (hf.add hf').const_smul _
    have hcP (j : Fin 2) : Continuous (fun z : I × Torus2 => p j z.1 z.2) :=
      smoothUniq_continuous_slab (hp j).continuousOn
    have hcQ (j : Fin 2) : Continuous (fun z : I × Torus2 => Q j z.1 z.2) := by
      apply smoothUniq_continuous_slab
      apply (smoothUniq_covD_lift S hab (m := 0) (hM.of_le (by simp)) ?_ j).continuousOn
      simpa using he
    have hcR (j : Fin 2) : Continuous (fun z : I × Torus2 => R j z.1 z.2) :=
      smoothUniq_continuous_slab (smoothUniq_bracket_lift S (hp j) hF).continuousOn
    have hcF : Continuous (fun z : I × Torus2 => F z.1 z.2) :=
      smoothUniq_continuous_slab hF.continuousOn
    have hcd : Continuous (fun z : I × Torus2 => density z.1 z.2) :=
      ((hcP 0).norm.pow 2).add ((hcP 1).norm.pow 2)
    have hcr : Continuous (fun z : I × Torus2 => rate z.1 z.2) := by
      have hv₀ : Continuous (fun z : I × Torus2 => v₀ z.1 z.2) := ((hcQ 1).add (hcR 1)).neg
      have hv₁ : Continuous (fun z : I × Torus2 => v₁ z.1 z.2) := (hcQ 0).add (hcR 0)
      exact continuous_const.mul ((hv₀.inner (hcP 0)).add (hv₁.inner (hcP 1)))
    have hcE : ContinuousOn E I := smoothUniq_continuous_integral hcd
    have hdcont (t : ℝ) (ht : t ∈ I) : Continuous (density t) :=
      hcd.comp (continuous_const (y := (⟨t, ht⟩ : I)) |>.prodMk continuous_id)
    have hpoint (t : ℝ) (ht : t ∈ interior I) (x : Torus2) :
        HasDerivAt (fun s => density s x) (rate t x) t :=
      smoothUniq_pointwise_energy S hB hB' ht x
        (smoothUniq_slice hf (interior_subset ht)) (smoothUniq_slice hf' (interior_subset ht))
    have hEDeriv (t : ℝ) (ht : t ∈ interior I) : HasDerivAt E (E' t) t :=
      smoothUniq_integral_derivative hcd hcr hpoint ht
    obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image hcF.norm.continuousOn
    let K := ‖S.bracket.toContinuousBilinearMap‖ * max N 0
    have hEbound (t : ℝ) (ht : t ∈ I) : E' t ≤ (2 * K) * E t :=
      smoothUniq_energy_bound S (smoothUniq_slice hB₁ ht) (smoothUniq_slice hB'₁ ht)
        (smoothUniq_slice hf ht) (smoothUniq_slice hf' ht) (le_max_right _ _)
        (fun x => (hN ⟨(⟨t, ht⟩, x), mem_univ _, rfl⟩).trans (le_max_left _ _))
    have hEz := smoothUniq_zero_energy hcE (by simp [E, density, p, h]) hab.le
      (fun t _ => integral_nonneg (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun t ht => ⟨E' t, hEDeriv t ht, hEbound t (interior_subset ht)⟩)
    intro t ht
    have hdae := (integral_eq_zero_iff_of_nonneg
      (fun x => show 0 ≤ density t x from add_nonneg (sq_nonneg _) (sq_nonneg _))
      (smoothUniq_integrable (hdcont t ht))).mp (hEz t ht)
    have hd (x : Torus2) : density t x = 0 := by
      have heq := ((hdcont t ht).ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hdae
      exact congrFun heq x
    funext x
    ext j
    have hd₀ : ‖p 0 t x‖ = 0 := by
      have hh := hd x
      change ‖p 0 t x‖ ^ 2 + ‖p 1 t x‖ ^ 2 = 0 at hh
      nlinarith only [hh, sq_nonneg ‖p 1 t x‖, norm_nonneg (p 0 t x)]
    have hd₁ : ‖p 1 t x‖ = 0 := by
      have hh := hd x
      change ‖p 0 t x‖ ^ 2 + ‖p 1 t x‖ ^ 2 = 0 at hh
      nlinarith only [hh, sq_nonneg ‖p 0 t x‖, norm_nonneg (p 1 t x)]
    fin_cases j
    · exact sub_eq_zero.mp (norm_eq_zero.mp hd₀)
    · exact sub_eq_zero.mp (norm_eq_zero.mp hd₁)
  · intro t ht
    have : t = a := le_antisymm (ht.2.trans (le_of_not_gt hab)) ht.1
    exact this ▸ h

end YangMillsGlobal

end
