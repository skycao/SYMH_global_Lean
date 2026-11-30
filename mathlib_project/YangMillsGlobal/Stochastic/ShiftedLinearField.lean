/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
public import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
public import YangMillsGlobal.Stochastic.RefinedExpectations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffFrom
import YangMillsGlobal.Stochastic.SlabTestDensity
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The shifted linear field kernel, no jump

Internal helpers for issue #107, covering the field and Gaussian identities in
`Yang-Mills_Global.tex` §10.1, L12450–12486.

In the Q4 convention, `B` is a Yang–Mills flow on `[a, a + 2]` and the noise runs over
`(a, σ]`, with `a < σ < t ≤ a + 2`. The covariant kernel `q` belongs to the translated
flow `B(a + ·)` on `(0, 2]`, so `𝔮_B(s, y; t, x) = q(s − a, y; t − a, x)`.
The hypothesis `hK` specifies the direct curl and negative codifferential kernel on
`a < s < t`. The kernel is smooth through `s = σ` and agrees with the Q1 composite
through `σ` for `s < σ`.

For smooth forcing supported strictly inside the slab, integrating the direct kernel
gives the covariant curl and negative codifferential of the Duhamel field.

The hypothesis `hL` names the almost-sure pathwise limit of `∫_r^σ K ξ` as `r ↓ a`.
It is supplied for every `a ≥ 0` by
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel_shift`
(and at `a = 0` also by
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel`).

The last two sections reduce the second moment of the field to a bound on the smooth test
class of `SlabTestDensity`, first for an abstract kernel and then for the actual curl. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Time translation of the background (Q4) -/

/-- Internal (L12453, Q4 time origin; restriction). A Yang–Mills flow on `I` is one on every
`J ⊆ I`: smoothness restricts and `interior J ⊆ interior I`. -/
theorem IsYMFlowOn.mono {S : YMHSetting n 𝔤 V} {I J : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S I B) (hJ : J ⊆ I) : IsYMFlowOn S J B := by
  exact ⟨hB.1.mono (fun _ hp => ⟨hJ hp.1, hp.2⟩),
    fun t ht x => hB.2 t (interior_mono hJ ht) x⟩

/-- Internal (L12453, Q4 time origin; translation). If `B` is a Yang–Mills flow on `I`, then
`τ ↦ B(a + τ)` is one on `{τ | a + τ ∈ I}`: smoothness by composition with the affine map,
the equation by the chain rule (derivative `1`), and `interior` commutes with the preimage under
the homeomorphism `τ ↦ a + τ`. -/
theorem IsYMFlowOn.comp_const_add {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B) (a : ℝ) :
    IsYMFlowOn S ((fun τ => a + τ) ⁻¹' I) (fun τ => B (a + τ)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft a
  refine ⟨?_, fun t ht x => ?_⟩
  · exact hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨hz.1, hz.2⟩)
  · have ht' : a + t ∈ interior I := by
      change t ∈ interior (e ⁻¹' I) at ht
      rw [← e.preimage_interior] at ht
      exact ht
    simpa only [Function.comp_def, one_smul] using
      (hB.2 (a + t) ht' x).scomp t ((hasDerivAt_id t).const_add a)

private theorem shiftedYMFlow_closed {S : YMHSetting n 𝔤 V} {a T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + T)) B) :
    IsYMFlowOn S (Icc 0 T) (fun τ => B (a + τ)) :=
  (hB.comp_const_add a).mono fun τ hτ =>
    show a + τ ∈ Icc a (a + T) from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Internal (L12453, Q4 time origin; the kernel of the translated flow). If `B` is a
Yang–Mills flow on `[a, a + T]`, `T > 0`, then `B(a + ·)` is one on `[0, T]`, and it has a
covariant curvature kernel `q` on `(0, T]` (`IsYMFlowOn.comp_const_add`, `IsYMFlowOn.mono` and
the sealed `existsUnique_isCovHeatKernelCurv`). In the source `𝔮_B(s, y; t, x)` is
`q(s − a, y; t − a, x)`. -/
theorem exists_isCovHeatKernelCurv_comp_const_add (S : YMHSetting n 𝔤 V) {a T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + T)) B) :
    IsYMFlowOn S (Icc 0 T) (fun τ => B (a + τ)) ∧
      ∃ q, IsCovHeatKernelCurv S S.bracket T (fun τ => B (a + τ)) q := by
  have hshift := shiftedYMFlow_closed hB
  exact ⟨hshift, (existsUnique_isCovHeatKernelCurv S hT
    (hshift.mono Ioc_subset_Icc_self)).1⟩

/-! ## The differentiated kernel of the shifted field (no jump) -/

section Kernel

open scoped ContDiff

private theorem shifted_torusPartial_clm_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) {u : Torus2 → E} (hu : Differentiable ℝ (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (D ∘ u) x = D (torusPartial j u x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hd := (hu ξ).hasFDerivAt
  have h := D.hasFDerivAt.comp ξ hd
  change HasFDerivAt ((D ∘ u) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hd.differentiableAt,
    h.fderiv]
  rfl

private theorem exists_shiftedCurlDiv_coefficients (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ∃ D₀ D₁ E : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
      ∀ {Q : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        Differentiable ℝ (Q ∘ torusProj) → ∀ v,
        let R := D₀.comp (torusPartial 0 Q x) + D₁.comp (torusPartial 1 Q x) + E.comp (Q x)
        R v 0 = covariantCurl S A (fun z => Q z v) x ∧
          R v 1 = -covCodiff S.bracket A (fun z => Q z v) x := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let C (j i : Fin 2) := (S.bracket (A x j)).toContinuousLinearMap.comp (P i)
  let pack (F G : OneFormVal 𝔤 →L[ℝ] 𝔤) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
      (LinearMap.pi ![F.toLinearMap, G.toLinearMap])).toContinuousLinearMap
  have hpack (F G : OneFormVal 𝔤 →L[ℝ] 𝔤) (u : OneFormVal 𝔤) :
      pack F G u 0 = F u ∧ pack F G u 1 = G u := ⟨rfl, rfl⟩
  refine ⟨pack (P 1) (P 0), pack (-P 0) (P 1),
    pack (C 0 1 - C 1 0) (C 0 0 + C 1 1), fun {Q} hQ v => ?_⟩
  have hj (j i : Fin 2) : torusPartial j (fun z => Q z v i) x = torusPartial j Q x v i := by
    let ev : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] 𝔤 :=
      (P i).comp (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
    exact shifted_torusPartial_clm_comp ev (u := Q) hQ j x
  dsimp only
  constructor
  · change (pack (P 1) (P 0) (torusPartial 0 Q x v) 0 +
        pack (-P 0) (P 1) (torusPartial 1 Q x v) 0) +
        pack (C 0 1 - C 1 0) (C 0 0 + C 1 1) (Q x v) 0 = _
    rw [(hpack _ _ _).1, (hpack _ _ _).1, (hpack _ _ _).1]
    simp only [covariantCurl, covD, hj, neg_apply,
      sub_apply]
    change torusPartial 0 Q x v 1 + -torusPartial 1 Q x v 0 +
        (S.bracket (A x 0) (Q x v 1) - S.bracket (A x 1) (Q x v 0)) = _
    abel
  · change (pack (P 1) (P 0) (torusPartial 0 Q x v) 1 +
        pack (-P 0) (P 1) (torusPartial 1 Q x v) 1) +
        pack (C 0 1 - C 1 0) (C 0 0 + C 1 1) (Q x v) 1 = _
    rw [(hpack _ _ _).2, (hpack _ _ _).2, (hpack _ _ _).2]
    simp only [covCodiff, covD, Fin.sum_univ_two, neg_neg, hj, add_apply]
    change torusPartial 0 Q x v 0 + torusPartial 1 Q x v 1 +
        (S.bracket (A x 0) (Q x v 0) + S.bracket (A x 1) (Q x v 1)) = _
    abel

private theorem shifted_covKernel_column {S : YMHSetting n 𝔤 V}
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t ≤ T) {y : Torus2} :
    ContDiff ℝ (⊤ : ℕ∞) (q s y t ∘ torusProj) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  exact hq.1.comp_contDiff
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
    (fun _ => ⟨hs, hst, ht⟩)

private theorem shifted_torusPartial_param
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → Torus2 → F} {U : Set E} (hU : IsOpen U) {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + 1) (fun p : E × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ k
      (fun p : E × (Fin 2 → ℝ) => torusPartial j (f p.1) (torusProj p.2)) (U ×ˢ univ) := by
  let lift (p : E × (Fin 2 → ℝ)) := f p.1 (torusProj p.2)
  let w : E × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hOpen : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  apply ((ContinuousLinearMap.apply ℝ F w).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hOpen le_rfl)).congr
  intro p hp
  have hDiff := (hf.differentiableOn (by simp) p hp).differentiableAt (hOpen.mem_nhds hp)
  have hSlice := hDiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  change HasFDerivAt (f p.1 ∘ torusProj) _ p.2 at hSlice
  change torusPartial j (f p.1) (torusProj p.2) = fderiv ℝ lift p w
  rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
  rfl

private theorem contDiffOn_shiftedCurlDiv_lift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {t : ℝ} (ht : t ≤ a + 2)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨D₀, D₁, E, hD⟩ := exists_shiftedCurlDiv_coefficients S A (torusProj ξ)
  let f (z : ℝ × (Fin 2 → ℝ)) := q (z.1 - a) (torusProj z.2) (t - a)
  let U := Ioo a t ×ˢ (univ : Set (Fin 2 → ℝ))
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) =>
      f p.1 (torusProj p.2)) (U ×ˢ univ) := by
    apply hq.1.comp
      (((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk
          (contDiff_const.prodMk contDiff_snd))).contDiffOn
    intro p hp
    exact ⟨sub_pos.mpr hp.1.1.1, sub_lt_sub_right hp.1.1.2 a, by linarith⟩
  have hfreeze : MapsTo (fun z : ℝ × (Fin 2 → ℝ) => (z, ξ)) U (U ×ˢ univ) :=
    fun _ hz => ⟨hz, mem_univ _⟩
  have hpartial (j : Fin 2) := (shifted_torusPartial_param (f := f) (k := (⊤ : ℕ∞)) hU
    (by simpa using hf) j).comp (contDiff_id.prodMk contDiff_const).contDiffOn hfreeze
  have hval := hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn hfreeze
  have h₀ := (contDiffOn_const (c := D₀)).clm_comp (hpartial 0)
  have h₁ := (contDiffOn_const (c := D₁)).clm_comp (hpartial 1)
  have hE := (contDiffOn_const (c := E)).clm_comp hval
  refine ((h₀.add h₁).add hE).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have h := hD ((shifted_covKernel_column hq (sub_pos.mpr hz.1.1)
    (sub_lt_sub_right hz.1.2 a) (by linarith) (y := torusProj z.2)).differentiable (by simp)) v
  have hk := hK z.1 hz.1 (torusProj z.2) v
  exact PiLp.ext (Fin.forall_fin_two.2 ⟨hk.1.trans h.1.symm, hk.2.trans h.2.symm⟩)

/-- Internal (L12438, L12484, the kernel `∇_x 𝔮_B(s, y; t, x)` of the curl and divergence; Q1, Q4).
For the kernel `q` of the translated flow `B(a + ·)` on `(0, 2]`, `t ≤ a + 2`, any connection
`A` (in the source `A = B(t)`) and `x`, there is an operator kernel `K` with
`K(s, y) v = (curl_A(q(s − a, y; t − a, ·) v)(x), −∇_A^*(q(s − a, y; t − a, ·) v)(x))` for
`a < s < t`. Both components are linear in `v` and continuous (finite dimension), since the column
`x' ↦ q(s − a, y; t − a, x') v` is smooth (frozen joint smoothness on `{0 < s' < t' ≤ 2}`); `K` is
that map on `(a, t)` and `0` elsewhere. -/
theorem exists_curlDivKernel_isCovHeatKernelCurv_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {t : ℝ} (ht : t ≤ a + 2)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ∃ K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤, ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x := by
  classical
  obtain ⟨D₀, D₁, E, hD⟩ := exists_shiftedCurlDiv_coefficients S A x
  refine ⟨fun s y => if s ∈ Ioo a t then
    D₀.comp (torusPartial 0 (q (s - a) y (t - a)) x) +
      D₁.comp (torusPartial 1 (q (s - a) y (t - a)) x) +
      E.comp (q (s - a) y (t - a) x) else 0, ?_⟩
  intro s hs y v
  simpa only [ite_eq_left hs] using hD ((shifted_covKernel_column hq (sub_pos.mpr hs.1)
    (sub_lt_sub_right hs.2 a) (by linarith) (y := y)).differentiable (by simp)) v

/-- Internal (L12481–12484, the smoothness the frozen field integral needs; Q1, Q4). The direct
curl/div kernel `K` is smooth on the tails `[r, σ]`, `a < r ≤ σ < t`: take `U = (a, t)`; on
`U × ℝ²` the lifted `K` agrees with a map built from `q(s − a, η; t − a, ξ)` and its first
`ξ`-derivatives at `ξ = x̃`, which is C^∞ because the frozen kernel is jointly C^∞ on
`{0 < s' < t' ≤ 2}` and, at the fixed target time `t − a`, the slice `{0 < s' < t − a}` is open in
`(s', η, ξ)` (so the terminal face `t = a + 2` is no obstacle: no time derivative is taken in `t`).
-/
theorem kernelSmoothOnTailsFrom_curlDivKernel_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x) :
    KernelSmoothOnTailsFrom K a σ := by
  intro r hr
  exact ⟨Ioo a t, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hσt⟩,
    contDiffOn_shiftedCurlDiv_lift S hq ht A x hK⟩

private abbrev ShiftedCover := Fin 2 → ℝ

private noncomputable abbrev shifted_pairLift {E : Type*} (f : Torus2 → Torus2 → E)
    (p : ShiftedCover × ShiftedCover) : E :=
  f (torusProj p.1) (torusProj p.2)

private theorem shifted_continuous_pair_of_lift {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (shifted_pairLift f)) :
    Continuous (fun p : Torus2 × Torus2 => f p.1 p.2) :=
  (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp hf

private theorem shifted_continuous_first_slice_of_pair {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (shifted_pairLift f)) (x : Torus2) :
    Continuous (f x) :=
  (shifted_continuous_pair_of_lift hf).comp (continuous_const.prodMk continuous_id)

private theorem shifted_torusPartial_first_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (shifted_pairLift f)) (j : Fin 2)
    (x z : ShiftedCover) :
    torusPartial j (fun y => f y (torusProj z)) (torusProj x) =
      fderiv ℝ (shifted_pairLift f) (x, z) (Pi.single j 1, 0) := by
  let g (v : ShiftedCover) := (v, z)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ ShiftedCover).prod
      (0 : ShiftedCover →L[ℝ] ShiftedCover)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  have h := (hf.differentiable (by simp) (g x)).hasFDerivAt.comp x hg
  change HasFDerivAt ((fun y => f y (torusProj z)) ∘ torusProj) _ x at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem shifted_contDiff_torusPartial_first_of_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} {m : ℕ∞ω}
    (hf : ContDiff ℝ (m + 1) (shifted_pairLift f)) (j : Fin 2) :
    ContDiff ℝ m (shifted_pairLift (fun x z => torusPartial j (fun y => f y z) x)) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : ShiftedCover))).contDiff.comp
    (hf.fderiv_right (m := m) le_rfl)
  rw [show shifted_pairLift (fun x z => torusPartial j (fun y => f y z) x) =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : ShiftedCover))) ∘
        fderiv ℝ (shifted_pairLift f) from
    funext (fun p => shifted_torusPartial_first_lift (hf.of_le (by simp)) j p.1 p.2)]
  exact h

private theorem shifted_torusProj_translate_first (x : ShiftedCover) (j : Fin 2) (r : ℝ) :
    torusProj (x + r • Pi.single j 1) =
      torusProj x + Pi.single j (r : AddCircle (2 * Real.pi)) := by
  ext k
  by_cases hj : k = j
  · subst k
    simp [torusProj]
  · simp [torusProj, hj]

private theorem shifted_torusPartial_integral_of_joint_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (shifted_pairLift f)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ∫ z, f y z) x =
      ∫ z, torusPartial j (fun y => f y z) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let x (r : ℝ) := torusProj (ξ + r • Pi.single j 1)
  let F (r : ℝ) (z : Torus2) := f (x r) z
  let D (r : ℝ) (z : Torus2) := torusPartial j (fun y => f y z) (x r)
  have hX : Continuous x := torusProj_isOpenQuotientMap.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hF : Continuous (fun p : ℝ × Torus2 => F p.1 p.2) :=
    (shifted_continuous_pair_of_lift hf.continuous).comp
      ((hX.comp continuous_fst).prodMk continuous_snd)
  have hD : Continuous (fun p : ℝ × Torus2 => D p.1 p.2) :=
    (shifted_continuous_pair_of_lift
      (shifted_contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hf) j).continuous).comp
        ((hX.comp continuous_fst).prodMk continuous_snd)
  have hDer (z : Torus2) (r : ℝ) : HasDerivAt (fun v => F v z) (D r z) r := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    have hR : HasDerivAt (fun v : ℝ => ξ + v • Pi.single j 1) (Pi.single j 1) r := by
      simpa only [id, one_smul] using
        ((hasDerivAt_id r).smul_const (Pi.single j (1 : ℝ))).const_add ξ
    have hLine : HasDerivAt (fun v : ℝ => (ξ + v • Pi.single j 1, η)) (Pi.single j 1, 0) r :=
      hR.prodMk (hasDerivAt_const r η)
    have h := (hf.differentiable (by simp) (ξ + r • Pi.single j 1, η)).hasFDerivAt
      |>.comp_hasDerivAt r hLine
    simpa only [F, D, x, Function.comp_def, shifted_torusPartial_first_lift hf] using h
  let S : Set ℝ := Icc (-1) 1
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ : IsCompact (univ : Set Torus2))).exists_bound_of_continuousOn
      hD.continuousOn
  have hFs (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hDs (r : ℝ) : Continuous (D r) := hD.comp (continuous_const.prodMk continuous_id)
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Torus2)) (s := S) (x₀ := (0 : ℝ))
    (F := F) (F' := D) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall (fun r => (hFs r).aestronglyMeasurable))
    ((hFs 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hDs 0).aestronglyMeasurable)
    (Eventually.of_forall (fun z r hr => hM (r, z) ⟨hr, mem_univ _⟩))
    (integrable_const _)
    (Eventually.of_forall (fun z r _ => hDer z r))
  have hd := h'.2.deriv
  simp only [F, D, x, zero_smul, add_zero] at hd
  simpa only [torusPartial, shifted_torusProj_translate_first] using hd
private theorem shiftedCurlDiv_semigroup (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {s m t : ℝ}
    (has : a < s) (hsm : s < m) (hmt : m < t) (ht : t ≤ a + 2)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    (y : Torus2) :
    K s y = ∫ z, (K m z).comp (q (s - a) y (m - a) z) := by
  let Q (w z : Torus2) := q (m - a) z (t - a) w
  let R := q (s - a) y (m - a)
  let F (w z : Torus2) := (Q w z).comp (R z)
  have ht' : t - a ≤ 2 := by linarith
  have hm' : 0 < m - a := sub_pos.mpr (has.trans hsm)
  have hmt' : m - a < t - a := sub_lt_sub_right hmt a
  have hQ : ContDiff ℝ 1 (shifted_pairLift Q) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)))
      (fun _ => ⟨hm', hmt', ht'⟩) |>.of_le (by simp)
  have hR₁ : ContDiff ℝ 1 (R ∘ torusProj) :=
    (shifted_covKernel_column hq (sub_pos.mpr has) (sub_lt_sub_right hsm a)
      (hmt'.le.trans ht') (y := y)).of_le (by simp)
  have hF : ContDiff ℝ 1 (shifted_pairLift F) := hQ.clm_comp (hR₁.comp contDiff_snd)
  have hFval := shifted_continuous_first_slice_of_pair hF.continuous x
  have hFpart (j : Fin 2) : Continuous (fun z => torusPartial j (fun w => F w z) x) :=
    shifted_continuous_first_slice_of_pair
      (shifted_contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hF) j).continuous x
  have hcomp : q (s - a) y (t - a) = fun w => ∫ z, F w z := by
    funext w
    exact Proofs.isCovHeatKernelCurv_bracket_comp S
      ((shiftedYMFlow_closed hB).mono Ioc_subset_Icc_self) hq (sub_pos.mpr has)
      (sub_lt_sub_right hsm a) hmt' ht' y w
  obtain ⟨D₀, D₁, E, hD⟩ := exists_shiftedCurlDiv_coefficients S A x
  have hK_eq (u : ℝ) (hu : u ∈ Ioo a t) (z : Torus2) :
      K u z = D₀.comp (torusPartial 0 (q (u - a) z (t - a)) x) +
        D₁.comp (torusPartial 1 (q (u - a) z (t - a)) x) + E.comp (q (u - a) z (t - a) x) := by
    apply ContinuousLinearMap.ext
    intro v
    have hk := hK u hu z v
    have hd := hD ((shifted_covKernel_column hq (sub_pos.mpr hu.1)
      (sub_lt_sub_right hu.2 a) ht' (y := z)).differentiable (by simp)) v
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨hk.1.trans hd.1.symm, hk.2.trans hd.2.symm⟩)
  let post := ContinuousLinearMap.compL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) (OneFormVal 𝔤)
  have hI (j : Fin 2) := Continuous.integrable_of_hasCompactSupport
    (f := fun z : Torus2 => torusPartial j (fun w => F w z) x)
    (μ := (volume : Measure Torus2)) (hFpart j) (.of_compactSpace _)
  have hIx := Continuous.integrable_of_hasCompactSupport (f := F x)
    (μ := (volume : Measure Torus2)) hFval (.of_compactSpace _)
  let pull := ContinuousLinearMap.integral_comp_comm (μ := (volume : Measure Torus2))
    (𝕜 := ℝ) (E := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (Fₗ := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
  have hpost₀ := (pull (post D₀) (hI 0)).symm
  have hpost₁ := (pull (post D₁) (hI 1)).symm
  have hpostE := (pull (post E) hIx).symm
  rw [hK_eq s ⟨has, hsm.trans hmt⟩ y, hcomp,
    shifted_torusPartial_integral_of_joint_contDiff hF,
    shifted_torusPartial_integral_of_joint_contDiff hF]
  change post D₀ _ + post D₁ _ + post E _ = _
  rw [hpost₀, hpost₁, hpostE]
  let push (D : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
      {φ : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} :=
    ContinuousLinearMap.integrable_comp (μ := (volume : Measure Torus2))
      (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) (φ := φ)
      (E := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (post D)
  have hI₀ := push D₀ (hI 0)
  have hI₁ := push D₁ (hI 1)
  rw [← integral_add hI₀ hI₁]
  have hAdd := integral_add (hI₀.add hI₁) (push E hIx)
  simp only [Pi.add_apply] at hAdd
  rw [← hAdd]
  apply integral_congr_ae
  filter_upwards [] with z
  have hpartial (j : Fin 2) :
      torusPartial j (fun w => F w z) x = (torusPartial j (fun w => Q w z) x).comp (R z) := by
    let D : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
      post.flip (R z)
    exact shifted_torusPartial_clm_comp (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
      D (u := fun w => Q w z)
      ((shifted_covKernel_column hq hm' hmt' ht' (y := z)).differentiable (by simp)) j x
  rw [hpartial, hpartial, hK_eq m ⟨has.trans hsm, hmt⟩ z]
  simp only [post, ContinuousLinearMap.compL_apply, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc, F, Q, R]

/-- Internal (L12435–12441, the semigroup factorisation of `∇_x 𝔮_B`; Q1, Q4). For
`a < s < m < t ≤ a + 2` the components of the direct kernel are the composites through the
intermediate time `m`: `K(s, y) v = (∫ A_c(z) q(s − a, y; m − a, z) v dz, −∫ A_d(z) q(…) v dz)`,
with `A_c, A_d` the curl/codifferential column maps of `q(m − a, ·; t − a, ·)` at `x` (they exist
by `exists_clm_covariantCurl_covCodiff_comp_isCovHeatKernelCurv`). `m = σ` is the source display
L12484 and discharges the composite form of Q1; `m ∈ (σ, t)` fixed gives the uniform bound below.
Proof: `isCovHeatKernelCurv_bracket_comp` for the translated flow, then differentiation in `x'`
under `∫ dz` (dominated: the integrand is jointly C¹ in `(x', z)` on the compact torus; local copy
of the private `torusPartial_integral_of_joint_contDiff`). -/
theorem curlDivKernel_shift_eq_integral_comp (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {m t : ℝ}
    (hmt : m < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {Ac Ad : Torus2 → OneFormVal 𝔤 →L[ℝ] 𝔤}
    (hAc : ∀ z w, Ac z w = covariantCurl S A (fun x' => q (m - a) z (t - a) x' w) x)
    (hAd : ∀ z w, Ad z w = covCodiff S.bracket A (fun x' => q (m - a) z (t - a) x' w) x) :
    ∀ s ∈ Ioo a m, ∀ y v,
      K s y v 0 = (∫ z, (Ac z).comp (q (s - a) y (m - a) z)) v ∧
      K s y v 1 = -(∫ z, (Ad z).comp (q (s - a) y (m - a) z)) v := by
  intro s hs y v
  have hm : m ∈ Ioo a t := ⟨hs.1.trans hs.2, hmt⟩
  have hKm : Continuous (K m) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (contDiffOn_shiftedCurlDiv_lift S hq ht A x hK) hm).continuous
  have hqsm := continuous_of_continuous_comp_torusProj
    (shifted_covKernel_column hq (sub_pos.mpr hs.1)
      (sub_lt_sub_right hs.2 a) (by linarith) (y := y)).continuous
  have hInt := (hKm.clm_comp hqsm).integrable_of_hasCompactSupport
    (μ := (volume : Measure Torus2)) (.of_compactSpace _)
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let read (i : Fin 2) : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ]
      (OneFormVal 𝔤 →L[ℝ] 𝔤) := ContinuousLinearMap.compL ℝ _ _ _ (proj i)
  have hc : ∀ z, read 0 (K m z) = Ac z := fun z =>
    ContinuousLinearMap.ext fun w => (hK m hm z w).1.trans (hAc z w).symm
  have hd : ∀ z, read 1 (K m z) = -Ad z := fun z =>
    ContinuousLinearMap.ext fun w =>
      (hK m hm z w).2.trans (congrArg Neg.neg (hAd z w).symm)
  have hread (i : Fin 2) :
      read i (K s y) = ∫ z, (read i (K m z)).comp (q (s - a) y (m - a) z) := by
    rw [shiftedCurlDiv_semigroup S hB hq hs.1 hs.2 hmt ht A x hK y]
    exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (Fₗ := (OneFormVal 𝔤 →L[ℝ] 𝔤)) (read i) hInt).symm
  have hzero := hread 0
  have hone := hread 1
  simp_rw [hc] at hzero
  simp_rw [hd, ContinuousLinearMap.neg_comp, integral_neg] at hone
  exact ⟨congrArg (fun L : OneFormVal 𝔤 →L[ℝ] 𝔤 => L v) hzero,
    congrArg (fun L : OneFormVal 𝔤 →L[ℝ] 𝔤 => L v) hone⟩

private theorem exists_bound_shifted_curvature (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 2) B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) 2, ∀ y, ‖curvature S (B r) y 0 1‖ ≤ M := by
  have hB₁ := hB.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hc (k : Fin 2) :
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k)
        (Icc 0 2 ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp_contDiffOn hB₁
  have hp (j k : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r y => B r y k) (show (0 : ℝ) < 2 by norm_num) (m := 0)
    (by simpa only [zero_add] using hc k) j
  have hb := (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
    (hc 0).continuousOn).clm_apply (hc 1).continuousOn
  exact exists_bound_torusLift_slab (f := fun r y => curvature S (B r) y 0 1)
    (((hp 0 1).continuousOn.sub (hp 1 0).continuousOn).add hb)

/-- Internal (L12435–12441 with `k = 1`, no jump, uniform in the source time; Q4). The direct
kernel is bounded on the noise window: `‖K(s, y)‖ ≤ C` for `a < s ≤ σ` and all `y`, with `C`
independent of `s, y`. Fix `m ∈ (σ, t)` and use `curlDivKernel_shift_eq_integral_comp`:
`‖K(s, y)‖ ≤ sup_z (‖A_c(z)‖ + ‖A_d(z)‖) · ∫ ‖q(s − a, y; m − a, z)‖ dz`, the sup finite by
continuity in `z`, and the integral `≤ exp(2‖ad‖ ∫_0^2 sup|F_{B(a+·)}|)` by
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` and `integral_torusHeatKernel`
(`sup|F|` is bounded on `[0, 2]` because `B` is smooth on the closed slab `[a, a + 2]`; this is
where `a` itself, not only `(a, a + 2]`, is needed). No `t − s ≤ 1` restriction arises.
The slab-continuity lemmas `continuous_curvature_slab`, `continuousOn_iSup_norm_of_slab` and the
translated `integral_torusHeatKernel_sub` are private on main: bound `|F_{B(a+·)}| ≤ M` on the
compact slab `[0, 2] × 𝕋²`, then `intervalIntegral.norm_integral_le_of_norm_le_const` (no
integrability needed) and `integral_sub_right_eq_self` with `integral_torusHeatKernel`. -/
theorem exists_norm_curlDivKernel_shift_le (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K s y‖ ≤ C := by
  by_cases haσ : a < (σ : ℝ)
  · obtain ⟨m, hσm, hmt⟩ := exists_between hσt
    have hm : m ∈ Ioo a t := ⟨haσ.trans hσm, hmt⟩
    have hKm : Continuous (K m) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice
        (contDiffOn_shiftedCurlDiv_lift S hq ht A x hK) hm).continuous
    have hcompact : IsCompact (univ : Set Torus2) := isCompact_univ
    obtain ⟨N, hN⟩ := hcompact.exists_bound_of_continuousOn (f := K m) hKm.continuousOn
    obtain ⟨M, hM₀, hM⟩ := exists_bound_shifted_curvature S (shiftedYMFlow_closed hB)
    let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
    have hc : 0 ≤ c := mul_nonneg (by norm_num) S.bracket.toContinuousBilinearMap.opNorm_nonneg
    let G := Real.exp (c * (M * 2))
    refine ⟨max N 1 * G, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (Real.exp_pos _), fun s hs y => ?_⟩
    have hsm : s < m := hs.2.trans_lt hσm
    have hs' : 0 < s - a := sub_pos.mpr hs.1
    have hm' : m - a ≤ 2 := by linarith
    have hsm' : s - a < m - a := sub_lt_sub_right hsm a
    let g (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B (a + r)) z 0 1‖
    have hg (r : ℝ) (hr : r ∈ uIcc (s - a) (m - a)) : ‖g r‖ ≤ M := by
      rw [uIcc_of_le hsm'.le] at hr
      have hr' : r ∈ Icc (0 : ℝ) 2 := ⟨hs'.le.trans hr.1, hr.2.trans hm'⟩
      have hbd : BddAbove (range fun z : Torus2 => ‖curvature S (B (a + r)) z 0 1‖) :=
        ⟨M, forall_mem_range.2 (hM r hr')⟩
      have hnon : 0 ≤ g r := (norm_nonneg (curvature S (B (a + r)) 0 0 1)).trans
        (le_ciSup hbd (0 : Torus2))
      rw [Real.norm_of_nonneg hnon]
      exact ciSup_le (hM r hr')
    have htime : (∫ r in (s - a)..(m - a), g r) ≤ M * 2 := by
      calc
        _ ≤ ‖∫ r in (s - a)..(m - a), g r‖ := le_abs_self _
        _ ≤ M * |(m - a) - (s - a)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => hg r (uIoc_subset_uIcc hr)
        _ ≤ M * 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hsm'.le)]
          exact mul_le_mul_of_nonneg_left (by linarith) hM₀
    let p (z : Torus2) := torusHeatKernel ((m - a) - (s - a)) (z - y)
    have hgap : 0 < (m - a) - (s - a) := sub_pos.mpr hsm'
    have hp (z : Torus2) : 0 ≤ p z := (torusHeatKernel_pos hgap _).le
    have hpcont : Continuous p :=
      (continuous_torusHeatKernel hgap).comp (continuous_id.sub continuous_const)
    have hpint := hpcont.integrable_of_hasCompactSupport
      (μ := (volume : Measure Torus2)) (.of_compactSpace _)
    have hmass : (∫ z, p z) = 1 :=
      (integral_sub_right_eq_self (torusHeatKernel _) y).trans (integral_torusHeatKernel hgap)
    have hqbd (z : Torus2) : ‖q (s - a) y (m - a) z‖ ≤ G * p z :=
      (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
        ((shiftedYMFlow_closed hB).mono Ioc_subset_Icc_self) hq hs' hsm' hm' y z).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left htime hc)) (hp z))
    let F (z : Torus2) := (K m z).comp (q (s - a) y (m - a) z)
    have hqsm := continuous_of_continuous_comp_torusProj
      (shifted_covKernel_column hq hs' hsm' hm' (y := y)).continuous
    have hF := Continuous.integrable_of_hasCompactSupport (f := F)
      (μ := (volume : Measure Torus2)) (hKm.clm_comp hqsm) (.of_compactSpace _)
    rw [shiftedCurlDiv_semigroup S hB hq hs.1 hsm hmt ht A x hK y]
    calc
      ‖∫ z, F z‖ ≤ ∫ z, ‖F z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (max N 1 * G) * p z := by
        refine integral_mono hF.norm (hpint.const_mul _) fun z => ?_
        calc
          ‖F z‖ ≤ ‖K m z‖ * ‖q (s - a) y (m - a) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ max N 1 * (G * p z) :=
            mul_le_mul ((hN z (mem_univ _)).trans (le_max_left _ _)) (hqbd z)
              ((q (s - a) y (m - a) z).opNorm_nonneg) (zero_le_one.trans (le_max_right _ _))
          _ = _ := (mul_assoc _ _ _).symm
      _ = _ := by rw [integral_const_mul, hmass, mul_one]
  · exact ⟨1, zero_lt_one, fun s hs => (haσ (hs.1.trans_le hs.2)).elim⟩

/-- Internal (L12484–12485, `∫∫ K h = (curl_B u_h, −∇_B^* u_h)(t, x)` for the direct kernel; Q1,
Q4). For `σ < t ≤ a + 2`, the direct curl/div kernel `K` of `ShiftedLinearField` (`hK`) and `h`
in the test class (C^∞ lift, time support in `[c, d] ⊆ (a, σ)`), the slab integral of `K h` is
integrable and its components are the curl and minus the codifferential at `x` of
`u_h(t, ·) = ∫_a^t ∫ 𝔮_B(s, y; t, ·) h(s, y)`. Both sides live on `s ∈ [c, d]`, where
`(s, y, x') ↦ q(s − a, y; t − a, x')` is jointly C^∞ (frozen smoothness, `t − a > d − a`), so
`∂_{x'}` passes under `∫∫` (compact domain: reuse the private
`shifted_torusPartial_integral_of_joint_contDiff` already in `ShiftedLinearField`, hence the
placement there; no new copy), then Fubini on `volume = vol_ℝ ⊗ vol_𝕋²`. No `hB` is needed: the
joint smoothness comes from `hq.1`. If `σ ≤ a` or `c > d`, then `h = 0` and both sides vanish. -/
theorem integral_curlDivKernel_shift_eq_covariantCurl_duhamel (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ t : ℝ}
    (hσt : σ < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)))
    {c d : ℝ} (hac : a < c) (hdσ : d < σ)
    (hsupp : ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) :
    Integrable (fun z : ℝ × Torus2 => K z.1 z.2 (h z))
        ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ)) ∧
      (∫ z in Prod.fst ⁻¹' Ioc a σ, K z.1 z.2 (h z) 0) =
        covariantCurl S A (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x ∧
      (∫ z in Prod.fst ⁻¹' Ioc a σ, K z.1 z.2 (h z) 1) =
        -covCodiff S.bracket A
          (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x := by
  by_cases hcd : c ≤ d
  swap
  · have hzero (z : ℝ × Torus2) : h z = 0 :=
      hsupp z fun hz => hcd (hz.1.trans hz.2)
    simp [hzero, covariantCurl, covCodiff, covD, torusPartial]
  have hct : c < t := hcd.trans_lt (hdσ.trans hσt)
  have hinside : Icc c d ⊆ Ioo a t :=
    fun _ hs => ⟨hac.trans_le hs.1, hs.2.trans_lt (hdσ.trans hσt)⟩
  let C := Icc c d ×ˢ (univ : Set Torus2)
  let slab : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  let μ := (volume : Measure (ℝ × Torus2)).restrict C
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hslab : MeasurableSet slab := measurableSet_Ioc.preimage measurable_fst
  have hCslab : C ⊆ slab := fun _ hz => ⟨hac.trans_le hz.1.1, hz.1.2.trans hdσ.le⟩
  have hμ : μ = ((volume : Measure ℝ).restrict (Icc c d)).prod volume := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  -- The forcing makes the lifted integrand zero outside the compact time support.
  let F (w : Torus2) (z : ℝ × Torus2) := q (z.1 - a) z.2 (t - a) w (h z)
  let lift (p : (ShiftedCover × ShiftedCover) × ℝ) :=
    F (torusProj p.1.1) (p.2, torusProj p.1.2)
  have hLift : ContDiff ℝ 1 lift := by
    have hqOn : ContDiffOn ℝ 1
        (fun p : (ShiftedCover × ShiftedCover) × ℝ =>
          q (p.2 - a) (torusProj p.1.2) (t - a) (torusProj p.1.1))
        (Prod.snd ⁻¹' Ioo a t) := by
      apply (hq.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp
        ((contDiff_snd.sub contDiff_const).prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk
            (contDiff_const.prodMk (contDiff_fst.comp contDiff_fst)))).contDiffOn
      intro p (hp : p.2 ∈ Ioo a t)
      exact ⟨sub_pos.mpr hp.1, sub_lt_sub_right hp.2 a, by linarith⟩
    have hhLift : ContDiff ℝ 1 (fun p : (ShiftedCover × ShiftedCover) × ℝ =>
        h (p.2, torusProj p.1.2)) :=
      (hh.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hOn : ContDiffOn ℝ 1 lift (Prod.snd ⁻¹' Ioo a t) :=
      hqOn.clm_apply hhLift.contDiffOn
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 ∈ Ioo a t
    · exact hOn.contDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp)
    · have hm : ∀ᶠ v : (ShiftedCover × ShiftedCover) × ℝ in 𝓝 p, v.2 ∉ Icc c d :=
        (isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds (fun hc => hp (hinside hc))
      apply (contDiffAt_const (c := (0 : OneFormVal 𝔤))).congr_of_eventuallyEq
      filter_upwards [hm] with v hv
      exact show lift v = 0 by simp [lift, F, hsupp (v.2, torusProj v.1.2) hv]
  -- Integrate time while retaining joint differentiability in both spatial variables.
  let : NormedAddCommGroup ((ShiftedCover × ShiftedCover) →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let D (p : ShiftedCover × ShiftedCover) (s : ℝ) :
      (ShiftedCover × ShiftedCover) →L[ℝ] OneFormVal 𝔤 :=
    (fderiv ℝ lift (p, s)).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  have hD : Continuous (Function.uncurry D) :=
    (hLift.continuous_fderiv (by simp)).clm_comp_const _
  have hLiftDeriv (p : ShiftedCover × ShiftedCover) (s : ℝ) :
      HasFDerivAt (fun v => lift (v, s)) (D p s) p := by
    simpa only [D, Function.comp_def] using
      ((hLift.differentiable (by simp) (p, s)).hasFDerivAt.comp p
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s))
  have hDInt (p : ShiftedCover × ShiftedCover) :
      IntegrableOn (D p) (Icc c d) volume := by
    have hDp : Continuous (D p) := hD.comp (continuous_const.prodMk continuous_id)
    exact hDp.integrableOn_Icc
  have hTime (p : ShiftedCover × ShiftedCover) :
      HasFDerivAt (fun v => ∫ s in Icc c d, lift (v, s))
        (∫ s in Icc c d, D p s) p := by
    obtain ⟨U, hU, hUp⟩ := exists_compact_mem_nhds p
    obtain ⟨M, hM⟩ := (hU.prod isCompact_Icc).exists_bound_of_continuousOn hD.continuousOn
    have hSlice (v : ShiftedCover × ShiftedCover) : Continuous (fun s => lift (v, s)) :=
      hLift.continuous.comp (continuous_const.prodMk continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun v s => lift (v, s)) (F' := D) (bound := fun _ => M)
      hUp (Eventually.of_forall fun v => (hSlice v).aestronglyMeasurable)
      ((hSlice p).continuousOn.integrableOn_compact isCompact_Icc) (hDInt p).1 ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs v hv using
        hM (v, s) ⟨hv, hs⟩
    · exact integrableOn_const isCompact_Icc.measure_ne_top
    · exact Eventually.of_forall fun s v _ => hLiftDeriv v s
  let G (w y : Torus2) := ∫ s in Icc c d, F w (s, y)
  have hG : ContDiff ℝ 1 (shifted_pairLift G) := contDiff_one_iff_hasFDerivAt.2
    ⟨_, continuous_parametric_integral_of_continuous hD isCompact_Icc, hTime⟩
  -- Compute the spatial partials of the time integral on the covering space.
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let J (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) (z : ℝ × Torus2) :=
    torusPartial j (fun w => L (F w z)) x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hPartial (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) (s : ℝ) (η : ShiftedCover) :
      J L j (s, torusProj η) = L (D (ξ, η) s (Pi.single j 1, 0)) := by
    have hf := L.contDiff.comp
      (hLift.comp (contDiff_id.prodMk (contDiff_const (c := s))))
    have hDf := L.hasFDerivAt.comp (ξ, η) (hLiftDeriv (ξ, η) s)
    exact (shifted_torusPartial_first_lift
      (f := fun w y => L (F w (s, y))) hf j ξ η).trans
      (congrArg (fun M : (ShiftedCover × ShiftedCover) →L[ℝ] 𝔤 =>
        M (Pi.single j 1, 0)) hDf.fderiv)
  have hGPartial (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) (y : Torus2) :
      torusPartial j (fun w => L (G w y)) (torusProj ξ) =
        ∫ s in Icc c d, J L j (s, y) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    let e : ShiftedCover × ShiftedCover := (Pi.single j 1, 0)
    let eval := L.comp (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e)
    have hd : HasFDerivAt (shifted_pairLift (fun w y => L (G w y)))
        (L.comp (∫ s in Icc c d, D (ξ, η) s)) (ξ, η) :=
      L.hasFDerivAt.comp (ξ, η) (hTime (ξ, η))
    rw [shifted_torusPartial_first_lift (f := fun w y => L (G w y))
      (L.contDiff.comp hG) j ξ η, hd.fderiv]
    change eval (∫ s in Icc c d, D (ξ, η) s) = _
    refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := 𝔤)
      eval (hDInt (ξ, η))).symm.trans ?_
    exact setIntegral_congr_fun measurableSet_Icc fun s _ => (hPartial L j s η).symm
  -- Descend continuity to the torus to obtain integrability on the support slab.
  have hQuot : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  have hFCont (w : Torus2) : Continuous (F w) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective w
    apply hQuot.continuous_comp_iff.1
    exact hLift.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  have hJCont (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) : Continuous (J L j) := by
    apply hQuot.continuous_comp_iff.1
    change Continuous (fun p : ℝ × ShiftedCover => J L j (p.1, torusProj p.2))
    simp_rw [hPartial]
    exact (L.comp (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) (Pi.single j 1, 0))).continuous.comp
      (hD.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst))
  have hFInt (w : Torus2) : Integrable (F w) μ :=
    (hFCont w).continuousOn.integrableOn_compact hC
  have hJInt (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) : Integrable (J L j) μ :=
    (hJCont L j).continuousOn.integrableOn_compact hC
  have hRight (f : ℝ × Torus2 → 𝔤) (hf : Integrable f μ) :
      (∫ z, f z ∂μ) = ∫ y, ∫ s in Icc c d, f (s, y) := by
    rw [hμ] at hf ⊢
    exact integral_prod_symm f hf
  -- Fubini identifies the support integral with both orders of integration.
  let u (w : Torus2) := ∫ z, F w z ∂μ
  have huSwap (w : Torus2) : u w = ∫ y, G w y := by
    have hi := hFInt w
    rw [hμ] at hi
    dsimp only [u]
    rw [hμ]
    exact integral_prod_symm _ hi
  have hu (w : Torus2) : u w = ∫ s in a..t, ∫ y, F w (s, y) := by
    have hi := hFInt w
    rw [hμ] at hi
    dsimp only [u]
    rw [hμ, integral_prod _ hi, intervalIntegral.integral_of_le (hac.trans hct).le]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (fun _ hs => ⟨(hinside hs).1, (hinside hs).2.le⟩) ?_
    intro s hs
    simp [F, hsupp (s, _) hs.2]
  have hUPartial (L : OneFormVal 𝔤 →L[ℝ] 𝔤) (j : Fin 2) :
      torusPartial j (fun w => L (u w)) (torusProj ξ) = ∫ z, J L j z ∂μ := by
    have hLG (w : Torus2) : L (u w) = ∫ y, L (G w y) := by
      rw [huSwap]
      have hGw := shifted_continuous_first_slice_of_pair hG.continuous w
      exact (L.integral_comp_comm (hGw.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
    simp_rw [hLG]
    rw [shifted_torusPartial_integral_of_joint_contDiff
      (f := fun w y => L (G w y)) (L.contDiff.comp hG), hRight (J L j) (hJInt L j)]
    exact integral_congr_ae (Eventually.of_forall (hGPartial L j))
  have hCov (j i : Fin 2) :
      covD S.bracket A j (fun w => u w i) (torusProj ξ) =
        ∫ z, covD S.bracket A j (fun w => F w z i) (torusProj ξ) ∂μ := by
    let L := (S.bracket (A (torusProj ξ) j)).toContinuousLinearMap.comp (P i)
    have hleft := hJInt (P i) j
    have hright := L.integrable_comp (hFInt (torusProj ξ))
    change torusPartial j (fun w => P i (u w)) (torusProj ξ) + L (u (torusProj ξ)) =
      ∫ z, J (P i) j z + L (F (torusProj ξ) z) ∂μ
    rw [hUPartial]
    dsimp only [u]
    rw [← L.integral_comp_comm (hFInt _), integral_add hleft hright]
  have hCovInt (j i : Fin 2) :
      Integrable (fun z => covD S.bracket A j (fun w => F w z i) (torusProj ξ)) μ :=
    (hJInt (P i) j).add
      (((S.bracket (A (torusProj ξ) j)).toContinuousLinearMap.comp (P i)).integrable_comp
        (hFInt (torusProj ξ)))
  -- The direct kernel agrees with the differentiated integrand on the support slab.
  let k (z : ℝ × Torus2) := K z.1 z.2 (h z)
  have hkzero (z : ℝ × Torus2) (hz : z ∉ C) : k z = 0 := by
    simp [k, hsupp z (fun hs => hz ⟨hs, mem_univ _⟩)]
  have hhCont : Continuous h := hQuot.continuous_comp_iff.1 hh.continuous
  have hKCont : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2) C := by
    have hKOn : ContinuousOn (fun z : ℝ × ShiftedCover => K z.1 (torusProj z.2))
        ((Prod.map (id : ℝ → ℝ) torusProj) ⁻¹' C) := by
      refine (contDiffOn_shiftedCurlDiv_lift S hq ht A (torusProj ξ) hK).continuousOn.mono ?_
      intro z (hz : (z.1, torusProj z.2) ∈ C)
      exact ⟨hinside hz.1, mem_univ _⟩
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hQuot.restrictPreimage C).continuous_comp_iff.1
    exact continuousOn_iff_continuous_domRestrict.1 hKOn
  have hkInt : IntegrableOn k C volume :=
    (hKCont.clm_apply hhCont.continuousOn).integrableOn_compact hC
  have hkRestrict (i : Fin 2) :
      (∫ z in slab, k z i) = ∫ z, k z i ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hslab hCslab ?_
    intro z (hz : z ∈ slab \ C)
    rw [hkzero z hz.2]
    rfl
  refine ⟨hkInt.of_forall_sdiff_eq_zero hslab (fun z hz => hkzero z hz.2), ?_, ?_⟩
  · change (∫ z in slab, k z 0) =
      covariantCurl S A (fun w => ∫ s in a..t, ∫ y, F w (s, y)) (torusProj ξ)
    simp_rw [← hu]
    rw [hkRestrict, covariantCurl, hCov, hCov, ← integral_sub (hCovInt 0 1) (hCovInt 1 0)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact (hK z.1 (hinside hz.1) z.2 (h z)).1
  · change (∫ z in slab, k z 1) =
      -covCodiff S.bracket A (fun w => ∫ s in a..t, ∫ y, F w (s, y)) (torusProj ξ)
    simp_rw [← hu]
    rw [hkRestrict, covCodiff, neg_neg, Fin.sum_univ_two, hCov, hCov,
      ← integral_add (hCovInt 0 0) (hCovInt 1 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    simpa only [covCodiff, neg_neg, Fin.sum_univ_two] using
      (hK z.1 (hinside hz.1) z.2 (h z)).2

end Kernel

/-! ## Slab second moments (conditional on the pathwise limit) -/

section Rows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Internal (L12481–12484, finiteness of the slab covariance). A kernel that is smooth on the
tails of `(a, T]` and bounded there, `‖K(s, y)‖ ≤ C`, has square-integrable rows on `(a, T]`:
the row is continuous on `(a, T] × 𝕋²` (hence a.e.-strongly measurable as an indicator), bounded
by `dim Y · C`, and supported in a set of finite measure `(T − a) · |𝕋²|`. (The bounded case of
the `(s − a)^{−γ}` envelope of PR #211, proved directly.) -/
theorem memLp_cylindricalKernelRowOn_of_norm_le {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {T : ℝ≥0} (hSmooth : KernelSmoothOnTailsFrom K a T) {C : ℝ}
    (hC : ∀ s ∈ Ioc a (T : ℝ), ∀ y, ‖K s y‖ ≤ C) (j : Fin (Module.finrank ℝ Y)) :
    MemLp (cylindricalKernelRowOn K j a T) 2 volume := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a (T : ℝ)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D) := by
    apply isFiniteMeasure_restrict.2
    have hprod : D = Ioc a (T : ℝ) ×ˢ (univ : Set Torus2) := by ext z; simp [D]
    rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hK : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2) D := by
    intro z hz
    obtain ⟨U, hU, htail, hLift⟩ := hSmooth z.1 hz
    have hQ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
      IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    have hU' : ContinuousOn (fun p : ℝ × Torus2 => K p.1 p.2)
        (U ×ˢ (univ : Set Torus2)) := by
      apply continuousOn_iff_continuous_domRestrict.2
      apply (hQ.restrictPreimage (U ×ˢ (univ : Set Torus2))).continuous_comp_iff.1
      exact continuousOn_iff_continuous_domRestrict.1 hLift.continuousOn
    exact (hU'.continuousAt ((hU.prod isOpen_univ).mem_nhds
      ⟨htail ⟨le_rfl, hz.2⟩, mem_univ _⟩)).continuousWithinAt
  have hrow : ContinuousOn (cylindricalKernelRow K j) D := by
    have hAdj := ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hK).clm_apply
      (continuousOn_const (c := stdOrthonormalBasis ℝ Y j))
    exact hAdj.congr fun z _ => cylindricalKernelRow_eq_adjoint K j z
  change MemLp (D.indicator (cylindricalKernelRow K j)) 2 volume
  rw [memLp_indicator_iff_restrict hD.nullMeasurableSet]
  refine MemLp.of_bound (hrow.aestronglyMeasurable hD) C ?_
  filter_upwards [ae_restrict_mem hD] with z hz
  rw [cylindricalKernelRow_eq_adjoint]
  calc
    _ ≤ ‖(K z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ := (K z.1 z.2).adjoint.le_opNorm _
    _ = ‖K z.1 z.2‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one, mul_one]
    _ ≤ C := hC z.1 hz z.2

end Rows

section GaussianSlab

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- Internal (L12481–12484, first equality of the duality display on the slab `(a, T]`; Q1, Q4).
Slab-start form of `IsCylindricalWiener.integral_sq_norm_clm_of_pathwise_tendsto`: if the frozen
pathwise integrals `∫_r^T K ξ` converge a.s. as `r ↓ a` to `L`, then for every continuous linear
`Λ : Y → Z` and orthonormal basis `e` of `Y`,
`E‖Λ L‖² = ∫∫_{(a,T] × 𝕋²} Σ_i ‖Λ (K(s, y) e_i)‖²`. Route:
`ae_eq_vectorIntegralFrom_of_pathwise_tendsto`, then
`IsCylindricalWiener.integral_sq_norm_clm_kernelVectorIntegral` with the inputs
`cylindricalKernelInputFrom` and rows `(hF j).coeFn_toLp`. -/
theorem IsCylindricalWiener.integral_sq_norm_clm_of_pathwise_tendsto_from
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] a) (𝓝 (L ω)))
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Λ : Y →L[ℝ] Z) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    (∫ ω, ‖Λ (L ω)‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ), ∑ i, ‖Λ (K z.1 z.2 (e i))‖ ^ 2 := by
  have hpath := hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haT hSmooth hF hL
  exact (integral_congr_ae (hpath.fun_comp (fun y => ‖Λ y‖ ^ 2))).trans
    (hW.integral_sq_norm_clm_kernelVectorIntegral K a T
      (fun j => cylindricalKernelInputFrom ha haT hSmooth (hF j))
      (fun j => (hF j).coeFn_toLp) Λ e)

private theorem ae_mem_open_shifted_slab (a b : ℝ) :
    ∀ᵐ z : ℝ × Torus2 ∂(volume.restrict (Prod.fst ⁻¹' Ioc a b)), z.1 ∈ Ioo a b := by
  have hnull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ b := by
    apply ae_iff.2
    rw [show {z : ℝ × Torus2 | ¬ z.1 ≠ b} = {b} ×ˢ (univ : Set Torus2) by ext z; simp]
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),
    ae_restrict_of_ae hnull] with z (hz : z.1 ∈ Ioc a b) hne
  exact ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩

/-- Internal (L12471–12479, abstract `E|curl|² = E|div|²` step on the slab `(a, T]`). Slab-start
form of `IsCylindricalWiener.integral_sq_norm_clm_eq_of_pathwise_tendsto`: if `Λ₁, Λ₂` have equal
Hilbert–Schmidt sums against `K(s, y)` for `a < s < T`, the a.s. pathwise limit `L` has
`E‖Λ₁ L‖² = E‖Λ₂ L‖²` (both sides by the previous lemma with `e = stdOrthonormalBasis`; the
integrands agree off the null slice `s = T`). -/
theorem IsCylindricalWiener.integral_sq_norm_clm_eq_of_pathwise_tendsto_from
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] a) (𝓝 (L ω)))
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Λ₁ Λ₂ : Y →L[ℝ] Z)
    (hK : ∀ s ∈ Ioo a (T : ℝ), ∀ y, ∑ i, ‖Λ₁ (K s y (stdOrthonormalBasis ℝ Y i))‖ ^ 2 =
      ∑ i, ‖Λ₂ (K s y (stdOrthonormalBasis ℝ Y i))‖ ^ 2) :
    (∫ ω, ‖Λ₁ (L ω)‖ ^ 2 ∂P) = ∫ ω, ‖Λ₂ (L ω)‖ ^ 2 ∂P := by
  rw [hW.integral_sq_norm_clm_of_pathwise_tendsto_from ha haT hSmooth hF hL Λ₁
      (stdOrthonormalBasis ℝ Y),
    hW.integral_sq_norm_clm_of_pathwise_tendsto_from ha haT hSmooth hF hL Λ₂
      (stdOrthonormalBasis ℝ Y)]
  apply integral_congr_ae
  filter_upwards [ae_mem_open_shifted_slab a T] with z hz
  exact hK z.1 hz z.2

/-- Internal (L12450–12459, Q1 on the slab `(a, T]`). If `K` is smooth on the tails of `(a, T]`
and bounded there, `‖K(s, y)‖ ≤ C`, the frozen pathwise integrals `∫_r^T K ξ` converge almost
surely as `r ↓ a`. So the hypothesis `hL` of the slab-start lemmas above is satisfiable for
bounded kernels. Route:
`IsCylindricalWiener.exists_continuous_lowerCutoffFrom_noisePathIntegral_of_power` (PR #211) with
`γ = 0` and the constant `max C 0`; that lemma needs `[MeasurableSpace Y] [BorelSpace Y]`,
supplied locally by `borel Y` (the conclusion does not mention it). -/
theorem IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_of_norm_le_from
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T) {C : ℝ}
    (hC : ∀ s ∈ Ioc a (T : ℝ), ∀ y, ‖K s y‖ ≤ C) :
    ∃ L : Ω → Y, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] a) (𝓝 (L ω)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hpower (s : ℝ) (hs : s ∈ Ioc a (T : ℝ)) (y : Torus2) :
      ‖K s y‖ ≤ max C 0 * (s - a) ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hC s hs y).trans (le_max_left C 0)
  obtain ⟨_, _, _, _, _, hLimit⟩ :=
    hW.exists_continuous_lowerCutoffFrom_noisePathIntegral_of_power ha haT hSmooth
      (γ := 0) le_rfl (by norm_num) ⟨max C 0, le_max_right _ _⟩ hpower
  exact ⟨_, hLimit.mono (fun _ h => h.2)⟩

end GaussianSlab

/-! ## The shifted field's curl and divergence (Gaussian half, no jump) -/

section GaussianShift

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
  [IsProbabilityMeasure P]

/-- Internal (L12471–12479, `E|curl|² = E|div|²` for the actual shifted field; Q1, Q4). Let `B`
be a Yang–Mills flow on `[a, a + 2]`, `0 ≤ a < σ < t ≤ a + 2`, `K` the direct curl/div kernel,
and `L` the a.s. pathwise limit `r ↓ a` of the frozen `∫_r^σ K ξ` (so `L₀ = curl`, `L₁ = div` of
the shifted field at `(t, x)`). Then `E|L₀|² = E|L₁|²`. Route:
`kernelSmoothOnTailsFrom_curlDivKernel_shift`, rows by `exists_norm_curlDivKernel_shift_le` and
`memLp_cylindricalKernelRowOn_of_norm_le`, then
`IsCylindricalWiener.integral_sq_norm_clm_eq_of_pathwise_tendsto_from` with `Λᵢ = PiLp.proj i`,
whose `hK` is `sum_norm_sq_covariantCurl_isCovHeatKernelCurv_eq` for the translated flow. -/
theorem IsCylindricalWiener.integral_sq_norm_curl_eq_div_shift_of_pathwise_tendsto
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {L : Ω → OneFormVal 𝔤}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (L ω))) :
    (∫ ω, ‖L ω 0‖ ^ 2 ∂P) = ∫ ω, ‖L ω 1‖ ^ 2 ∂P := by
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht A x hK
  obtain ⟨C, _, hC⟩ := exists_norm_curlDivKernel_shift_le S hB hq hσt ht A x hK
  let hF (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
    memLp_cylindricalKernelRowOn_of_norm_le hSmooth hC j
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  refine hW.integral_sq_norm_clm_eq_of_pathwise_tendsto_from ha haσ hSmooth hF hL
    (proj 0) (proj 1) (fun s hs y => ?_)
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  have hs' : s ∈ Ioo a t := ⟨hs.1, hs.2.trans hσt⟩
  change ∑ i, ‖K s y (e i) 0‖ ^ 2 = ∑ i, ‖K s y (e i) 1‖ ^ 2
  simp_rw [(hK s hs' y _).1, (hK s hs' y _).2, norm_neg]
  exact sum_norm_sq_covariantCurl_isCovHeatKernelCurv_eq S (by norm_num)
    ((shiftedYMFlow_closed hB).mono Ioc_subset_Icc_self)
    hq (sub_pos.mpr hs.1) (sub_lt_sub_right hs'.2 a) (by linarith) y A x e

/-- Internal (L12481–12484, first equality of the duality display for the actual shifted field;
Q1, Q4). In the setting of the previous lemma, `|L₀|²` is integrable and
`E|L₀|² = ∫∫_{(a,σ] × 𝕋²} Σ_i |curl_A(𝔮_B(s, y; t, ·) e_i)(x)|²
= ∫∫_{(a,σ] × 𝕋²} Σ_i |(∫ (curl_A 𝔮_B)(σ, z; t, x) 𝔮_B(s, y; σ, z) dz) e_i|²`
(`𝔮_B(s, y; t, x) = q(s − a, y; t − a, x)`; the second form is the printed display). Route:
`IsCylindricalWiener.integral_sq_norm_clm_of_pathwise_tendsto_from` with `Λ = PiLp.proj 0`
(integrability from the identification with the Gaussian vector integral, or from the bounded
kernel), then `curlDivKernel_shift_eq_integral_comp` at `m = σ` off the null slice `s = σ`. -/
theorem IsCylindricalWiener.integral_sq_norm_curl_shift_of_pathwise_tendsto
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {L : Ω → OneFormVal 𝔤}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (L ω)))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤))
    {Ac : Torus2 → OneFormVal 𝔤 →L[ℝ] 𝔤}
    (hAc : ∀ z w, Ac z w = covariantCurl S A (fun x' => q ((σ : ℝ) - a) z (t - a) x' w) x) :
    Integrable (fun ω => ‖L ω 0‖ ^ 2) P ∧
      (∫ ω, ‖L ω 0‖ ^ 2 ∂P) = ∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
        ∑ i, ‖covariantCurl S A (fun x' => q (z.1 - a) z.2 (t - a) x' (e i)) x‖ ^ 2 ∧
      (∫ ω, ‖L ω 0‖ ^ 2 ∂P) = ∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ),
        ∑ i, ‖(∫ w, (Ac w).comp (q (z.1 - a) z.2 ((σ : ℝ) - a) w)) (e i)‖ ^ 2 := by
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht A x hK
  obtain ⟨C, _, hC⟩ := exists_norm_curlDivKernel_shift_le S hB hq hσt ht A x hK
  let hF (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
    memLp_cylindricalKernelRowOn_of_norm_le hSmooth hC j
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  have hpath := hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ hSmooth hF hL
  have hMem : MemLp (hW.cylindricalKernelVectorIntegralFrom ha haσ hSmooth hF) 2 P :=
    hW.memLp_cylindricalVectorIntegral
      (fun j => cylindricalKernelInputFrom ha haσ hSmooth (hF j))
  have hEq := hW.integral_sq_norm_clm_of_pathwise_tendsto_from ha haσ hSmooth hF hL (proj 0) e
  refine ⟨((proj 0).comp_memLp' (MemLp.ae_eq hpath.symm hMem)).norm.integrable_sq, ?_, ?_⟩
  · refine hEq.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
      with z (hz : z.1 ∈ Ioc a (σ : ℝ))
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v : 𝔤 => ‖v‖ ^ 2) (hK z.1 ⟨hz.1, hz.2.trans_lt hσt⟩ z.2 (e i)).1
  · let Ad (z : Torus2) := -(proj 1).comp (K σ z)
    have hAd (z : Torus2) (w : OneFormVal 𝔤) :
        Ad z w = covCodiff S.bracket A (fun x' => q ((σ : ℝ) - a) z (t - a) x' w) x := by
      change -K σ z w 1 = _
      rw [(hK σ ⟨haσ, hσt⟩ z w).2, neg_neg]
    refine hEq.trans (integral_congr_ae ?_)
    filter_upwards [ae_mem_open_shifted_slab a σ] with z hz
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v : 𝔤 => ‖v‖ ^ 2)
      (curlDivKernel_shift_eq_integral_comp S hB hq hσt ht A x hK hAc hAd
        z.1 hz z.2 (e i)).1

/-- Internal (D5; L12450–12461, `le:curl_square_expectation_smoothB`: the pathwise limit is in
`L²(P)`, so the Bochner moments of
`IsCylindricalWiener.integral_sq_norm_curl_eq_div_shift_of_pathwise_tendsto` equal the frozen
`∫⁻ ‖X ω i‖ₑ²`). Same hypotheses as that lemma. Route: the `hpath`/`hMem` lines
of `IsCylindricalWiener.integral_sq_norm_curl_shift_of_pathwise_tendsto`
(`kernelSmoothOnTailsFrom_curlDivKernel_shift`, `exists_norm_curlDivKernel_shift_le`,
`memLp_cylindricalKernelRowOn_of_norm_le`, `ae_eq_vectorIntegralFrom_of_pathwise_tendsto`,
`memLp_cylindricalVectorIntegral`), then `MemLp.ae_eq`. Consumer:
`curl_square_expectation_smoothB` (`ofReal_integral_eq_lintegral_ofReal` for `‖X ω 1‖²`). -/
theorem IsCylindricalWiener.memLp_curlDiv_shift_of_pathwise_tendsto
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {L : Ω → OneFormVal 𝔤}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (L ω))) :
    MemLp L 2 P := by
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht A x hK
  obtain ⟨C, _, hC⟩ := exists_norm_curlDivKernel_shift_le S hB hq hσt ht A x hK
  let hF (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :=
    memLp_cylindricalKernelRowOn_of_norm_le hSmooth hC j
  have hpath := hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ hSmooth hF hL
  have hMem : MemLp (hW.cylindricalKernelVectorIntegralFrom ha haσ hSmooth hF) 2 P :=
    hW.memLp_cylindricalVectorIntegral
      (fun j => cylindricalKernelInputFrom ha haσ hSmooth (hF j))
  exact MemLp.ae_eq hpath.symm hMem

/-- Internal (L12450–12459 and Q1 at the initial slab `a = 0`, main only). For a Yang–Mills
flow on `[0, 2]`, `0 < σ < t ≤ 2` and the direct curl/div kernel `K` of its kernel `q`, the
frozen integrals `∫_r^σ K ξ` converge almost surely as `r ↓ 0` (so `hL` of the lemmas above is
satisfiable at `a = 0`). Route: `kernelSmoothOnTailsFrom_curlDivKernel_shift` and
`exists_norm_curlDivKernel_shift_le` at `a = 0` (rewriting `B (0 + ·) = B`, `s − 0 = s`), then
`IsCylindricalWiener.exists_continuous_lowerCutoff_noisePathIntegral_of_power` with `γ = 0`.
That lemma needs `[MeasurableSpace Y] [BorelSpace Y]`, which `OneFormVal 𝔤` does not carry
(`𝔤` has no measurable structure here): use `letI := borel (OneFormVal 𝔤)` locally; the
conclusion does not mention it. For general `a ≥ 0` see
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel_shift` below. -/
theorem IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 2) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 B q) {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ)
    (hσt : (σ : ℝ) < t) (ht : t ≤ 2) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo 0 t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q s y t x' v) x) :
    ∃ L : Ω → OneFormVal 𝔤, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] (0 : ℝ)) (𝓝 (L ω)) := by
  have hB' : IsYMFlowOn S (Icc (0 : ℝ) (0 + 2)) B := by simpa only [zero_add] using hB
  have hq' : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (0 + τ)) q := by
    simpa only [zero_add] using hq
  have ht' : t ≤ 0 + 2 := by simpa only [zero_add] using ht
  have hK' : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - 0) y (t - 0) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - 0) y (t - 0) x' v) x := by
    simpa only [sub_zero] using hK
  have hSmooth : KernelSmoothOnPositiveTails K σ :=
    kernelSmoothOnTailsFrom_curlDivKernel_shift S hq' hσt ht' A x hK'
  obtain ⟨C, hC₀, hC⟩ := exists_norm_curlDivKernel_shift_le S hB' hq' hσt ht' A x hK'
  let : MeasurableSpace (OneFormVal 𝔤) := borel (OneFormVal 𝔤)
  have : BorelSpace (OneFormVal 𝔤) := ⟨rfl⟩
  have hpower (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (σ : ℝ)) (y : Torus2) :
      ‖K s y‖ ≤ C * s ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hC s hs y
  obtain ⟨_, _, _, _, _, hLimit⟩ :=
    hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power hσ hSmooth
      (γ := 0) le_rfl (by norm_num) ⟨C, hC₀.le⟩ hpower
  exact ⟨_, hLimit.mono (fun _ h => h.2)⟩

/-- Internal (L12450–12459 and Q1, Q4, slab start `a ≥ 0`). For a Yang–Mills flow on
`[a, a + 2]`, `a < σ < t ≤ a + 2` and the direct curl/div kernel `K` of the kernel `q` of the
translated flow `B(a + ·)`, the frozen integrals `∫_r^σ K ξ` converge almost surely as `r ↓ a`.
So the hypothesis `hL` of
`IsCylindricalWiener.integral_sq_norm_curl_eq_div_shift_of_pathwise_tendsto` and
`IsCylindricalWiener.integral_sq_norm_curl_shift_of_pathwise_tendsto` is satisfiable; at
`a = 0` it recovers `IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel`
(up to `0 + τ = τ`, `s − 0 = s`). Route:
`kernelSmoothOnTailsFrom_curlDivKernel_shift`, `exists_norm_curlDivKernel_shift_le`, then
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_of_norm_le_from`. -/
theorem IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel_shift
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x) :
    ∃ L : Ω → OneFormVal 𝔤, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (L ω)) := by
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht A x hK
  obtain ⟨C, _, hC⟩ := exists_norm_curlDivKernel_shift_le S hB hq hσt ht A x hK
  exact hW.exists_ae_tendsto_noisePathIntegral_of_norm_le_from ha haσ hSmooth hC

end GaussianShift

/-! ## The duality reduction on the smooth test class (L12481–12486) -/

section DualityGaussianSmooth

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- Internal (L12481–12486, duality bound for the field tested on the smooth class; Q1, Q4).
`IsCylindricalWiener.integral_sq_norm_clm_le_finrank_mul_of_pathwise_tendsto_from` with `D` the
smooth test class: `hD` by `memLp_two_restrict_fst_preimage_Ioc_of_continuous` (continuity of `h`
from its C^∞ lift through the open quotient map), density by `dense_contDiff_timeSupport_Lp_two`.
A reduction lemma: `hM` is the dual (`sup_h`) side of the duality characterisation. It mirrors
`IsCylindricalWiener.integral_sq_norm_clm_le_finrank_mul_from_of_boundedContinuous`. -/
theorem IsCylindricalWiener.integral_sq_norm_clm_le_finrank_mul_from_of_contDiff
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
    (ha : 0 ≤ a) (haT : a < (T : ℝ)) (hSmooth : KernelSmoothOnTailsFrom K a T)
    (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j a T) 2 volume)
    {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T) (𝓝[>] a) (𝓝 (L ω)))
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Λ : Y →L[ℝ] Z) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ h : ℝ × Torus2 → Y,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)) →
      ∀ c d : ℝ, a < c → d < (T : ℝ) → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      ‖∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ), Λ (K z.1 z.2 (h z))‖ ^ 2 ≤
        M * ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ), ‖h z‖ ^ 2) :
    Integrable (fun ω => ‖Λ (L ω)‖ ^ 2) P ∧
      (∫ ω, ‖Λ (L ω)‖ ^ 2 ∂P) ≤ Module.finrank ℝ Z * M := by
  let D : Set (ℝ × Torus2 → Y) :=
    {h | ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)) ∧
      ∃ c d : ℝ, a < c ∧ d < (T : ℝ) ∧ ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0}
  refine hW.integral_sq_norm_clm_le_finrank_mul_of_pathwise_tendsto_from
    ha haT hSmooth hF hL Λ (D := D) ?_ (dense_contDiff_timeSupport_Lp_two a T Y) hM₀ ?_
  · rintro h ⟨hh, _⟩
    have hQuot : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
      IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    exact memLp_two_restrict_fst_preimage_Ioc_of_continuous a T
      (hQuot.continuous_comp_iff.mp hh.continuous)
  · rintro h ⟨hh, c, d, hac, hdT, hsupp⟩
    exact hM h hh c d hac hdT hsupp

end DualityGaussianSmooth

section DualityCurl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
  [IsProbabilityMeasure P]

/-- Internal (L12481–12486, `E|curl(…)(t, x)|² ≲ sup_h |curl_B u_h(t, x)|²` for the actual
shifted field; Q1, Q4). Let `B` be a Yang–Mills flow on `[a, a + 2]`, `0 ≤ a < σ < t ≤ a + 2`,
`K` the direct curl/div kernel and `L` the a.s. limit `r ↓ a` of `∫_r^σ K ξ`. If
`|curl_A u_h(t, x)|² ≤ M ‖h‖²_{L²((a,σ] × 𝕋²)}` for every `h` in the smooth test class, where
`u_h(t, ·) = ∫_a^t ∫ 𝔮_B(s, y; t, ·) h(s, y)`, then `E|L₀|² ≤ dim 𝔤 · M`. A reduction lemma
(`hM` is the dual side). Route: `kernelSmoothOnTailsFrom_curlDivKernel_shift`,
`exists_norm_curlDivKernel_shift_le`, `memLp_cylindricalKernelRowOn_of_norm_le`, then
`IsCylindricalWiener.integral_sq_norm_clm_le_finrank_mul_from_of_contDiff` with
`Λ = PiLp.proj 0` (reduces by `rfl`), its `hM` from
`integral_curlDivKernel_shift_eq_covariantCurl_duhamel`; `hL` is the output of
`IsCylindricalWiener.exists_ae_tendsto_noisePathIntegral_curlDivKernel_shift`. A conditional
helper: the source-facing `le:curl_square_expectation_smoothB` must discharge `hM`, never carry
it. -/
theorem IsCylindricalWiener.integral_sq_norm_curl_shift_le_finrank_mul_of_duhamel_bound
    (S : YMHSetting n 𝔤 V) (hW : IsCylindricalWiener 𝓕 P W) {a : ℝ} (ha : 0 ≤ a)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (haσ : a < (σ : ℝ)) (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => q (s - a) y (t - a) x' v) x)
    {L : Ω → OneFormVal 𝔤}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r σ) (𝓝[>] a) (𝓝 (L ω)))
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ h : ℝ × Torus2 → OneFormVal 𝔤,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)) →
      ∀ c d : ℝ, a < c → d < (σ : ℝ) → (∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) →
      ‖covariantCurl S A
          (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x‖ ^ 2 ≤
        M * ∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ), ‖h z‖ ^ 2) :
    Integrable (fun ω => ‖L ω 0‖ ^ 2) P ∧
      (∫ ω, ‖L ω 0‖ ^ 2 ∂P) ≤ Module.finrank ℝ 𝔤 * M := by
  have hSmooth := kernelSmoothOnTailsFrom_curlDivKernel_shift S hq hσt ht A x hK
  obtain ⟨C, _, hC⟩ := exists_norm_curlDivKernel_shift_le S hB hq hσt ht A x hK
  refine hW.integral_sq_norm_clm_le_finrank_mul_from_of_contDiff ha haσ hSmooth
    (memLp_cylindricalKernelRowOn_of_norm_le hSmooth hC) hL
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0) hM₀ ?_
  intro h hh c d hac hdσ hsupp
  change ‖∫ z in Prod.fst ⁻¹' Ioc a (σ : ℝ), K z.1 z.2 (h z) 0‖ ^ 2 ≤ _
  rw [(integral_curlDivKernel_shift_eq_covariantCurl_duhamel
    S hq hσt ht A x hK hh hac hdσ hsupp).2.1]
  exact hM h hh c d hac hdσ hsupp

end DualityCurl

end YangMillsGlobal
