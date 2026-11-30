/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.YMFlow.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Scalar parabolic comparison on the two-torus

Maximum principle for scalar subsolutions of `∂ₜ q ≤ Δ q + c q + d` on `[0, b) × 𝕋²`
(`c, d ≥ 0`), used for the uniform continuation bounds of the two-dimensional
Yang–Mills flow (`formalization/source-notes/proofs-smooth-ym-flow.md` §2).
The argument maximizes `exp (-c s) q - (d + ε) s` over the compact set
`[0, t] × 𝕋²`; time derivatives are used only at interior times.
-/

public section

open Set Filter Topology

namespace YangMillsGlobal

/-- A continuous lift on a slab descends to a continuous map on `I × 𝕋²`. -/
private theorem cmp_continuous_slab {f : ℝ → Torus2 → ℝ} {I : Set ℝ}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (I ×ˢ univ)) :
    Continuous (fun p : I × Torus2 => f p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun p => ⟨p.1.property, mem_univ _⟩)

/-- Derivative along a coordinate line through a lifted point. -/
private theorem cmp_hasDerivAt_line {h : Torus2 → ℝ} (hh : ContDiff ℝ 1 (h ∘ torusProj))
    (y : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    HasDerivAt (fun r : ℝ => h (torusProj (y + r • Pi.single j (1 : ℝ))))
      (torusPartial j h (torusProj (y + s • Pi.single j (1 : ℝ)))) s := by
  have hlift : DifferentiableAt ℝ (h ∘ torusProj) (y + s • Pi.single j (1 : ℝ)) :=
    hh.differentiable (by simp) _
  have hline : HasDerivAt (fun r : ℝ => y + r • Pi.single j (1 : ℝ)) (Pi.single j 1) s := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id s).smul_const (Pi.single j (1 : ℝ))).const_add y
  have hcomp := hlift.hasFDerivAt.comp_hasDerivAt s hline
  rw [torusPartial_torusProj hlift j]
  exact hcomp

/-- A `C²` lift has a `C¹` partial derivative lift. -/
private theorem cmp_contDiff_partial {h : Torus2 → ℝ} (hh : ContDiff ℝ 2 (h ∘ torusProj))
    (j : Fin 2) : ContDiff ℝ 1 (torusPartial j h ∘ torusProj) := by
  have hh1 : ContDiff ℝ 1 (h ∘ torusProj) :=
    hh.of_le one_le_two
  have heq : torusPartial j h ∘ torusProj =
      fun y => fderiv ℝ (h ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hh1.differentiable (by simp) y) j
  rw [heq]
  have hd : ContDiff ℝ 1 (fderiv ℝ (h ∘ torusProj)) :=
    hh.fderiv_right (by norm_num)
  exact hd.clm_apply contDiff_const

/-- One-dimensional second derivative test at a global maximum. -/
private theorem cmp_second_deriv_nonpos {g g' : ℝ → ℝ} {g2 : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' g2 0)
    (hmax : ∀ s, g s ≤ g 0) : g2 ≤ 0 := by
  have hloc : IsLocalMax g 0 := Filter.Eventually.of_forall hmax
  have hzero : g' 0 = 0 := hloc.hasDerivAt_eq_zero (hg 0)
  by_contra hpos
  push Not at hpos
  have hlim := hg'.tendsto_slope_zero_right
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r⁻¹ • (g' (0 + r) - g' 0) :=
    hlim.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hδpos : (0 : ℝ) < δ := hδ
  have hpos' : ∀ r ∈ Ioo (0 : ℝ) δ, 0 < g' r := by
    intro r hr
    have h1 : 0 < r⁻¹ • (g' (0 + r) - g' 0) := hsub hr
    rw [smul_eq_mul, zero_add, hzero, sub_zero] at h1
    have h2 := mul_pos hr.1 h1
    rwa [← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul] at h2
  have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδpos
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope g g' hδ2
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  have hr' : r ∈ Ioo (0 : ℝ) δ := ⟨hr.1, by linarith [hr.2]⟩
  have hgr := hpos' r hr'
  rw [hslope] at hgr
  have hden : (0 : ℝ) < δ / 2 - 0 := by linarith
  have hnum := mul_pos hgr hden
  rw [div_mul_cancel₀ _ hden.ne'] at hnum
  have hle : g (δ / 2) ≤ g 0 := hmax _
  linarith

/-- At a spatial maximum of a `C²` function on the torus the flat Laplacian is nonpositive. -/
theorem flatLap_nonpos_of_forall_le {h : Torus2 → ℝ} (hh : ContDiff ℝ 2 (h ∘ torusProj))
    {x₀ : Torus2} (hmax : ∀ y, h y ≤ h x₀) : flatLap h x₀ ≤ 0 := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x₀
  have hh1 : ContDiff ℝ 1 (h ∘ torusProj) :=
    hh.of_le one_le_two
  unfold flatLap
  apply Finset.sum_nonpos
  intro j _
  have hp := cmp_contDiff_partial hh j
  have hg := cmp_hasDerivAt_line hh1 y j
  have hg' := cmp_hasDerivAt_line hp y j 0
  rw [zero_smul, add_zero] at hg'
  apply cmp_second_deriv_nonpos hg hg'
  intro s
  show h (torusProj (y + s • Pi.single j (1 : ℝ))) ≤
    h (torusProj (y + (0 : ℝ) • Pi.single j (1 : ℝ)))
  rw [zero_smul, add_zero]
  exact hmax _

/-- A function maximal from the left at `t` has nonnegative derivative there. -/
private theorem cmp_deriv_nonneg_of_left_max {g : ℝ → ℝ} {g' a t : ℝ} (hat : a < t)
    (hg : HasDerivAt g g' t) (hmax : ∀ s ∈ Ioo a t, g s ≤ g t) : 0 ≤ g' := by
  have h1 : Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := self_mem_nhdsWithin
  have h2 : Ioi (a - t) ∈ 𝓝[<] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  refine ge_of_tendsto hg.tendsto_slope_zero_left ?_
  filter_upwards [h1, h2] with r hr1 hr2
  have hr0 : r < 0 := hr1
  have hra : a - t < r := hr2
  have hle : g (t + r) - g t ≤ 0 :=
    sub_nonpos.mpr (hmax _ ⟨by linarith, by linarith⟩)
  have hmul := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hr0.le)
  rw [mul_zero] at hmul
  rw [smul_eq_mul]
  exact hmul

/-- Parabolic comparison on `[0, b) × 𝕋²`: a scalar function continuous on the closed slab,
spatially `C²` and differentiable in time at interior times, with
`∂ₜ q - Δ q ≤ c q + d` there (`c, d ≥ 0`) and `q 0 ≤ M`, satisfies
`q t ≤ exp (c t) (M + d t)` for `0 ≤ t < b`. -/
theorem heatSubsolution_le_exp {b c d M : ℝ} {q q' : ℝ → Torus2 → ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcont : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Icc 0 b ×ˢ univ))
    (hsp : ∀ t ∈ Ioo 0 b, ContDiff ℝ 2 (q t ∘ torusProj))
    (hderiv : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (fun s => q s x) (q' t x) t)
    (hineq : ∀ t ∈ Ioo 0 b, ∀ x, q' t x - flatLap (q t) x ≤ c * q t x + d)
    (h0 : ∀ x, q 0 x ≤ M) :
    ∀ t ∈ Ico 0 b, ∀ x, q t x ≤ Real.exp (c * t) * (M + d * t) := by
  intro t ht x
  rcases ht.1.eq_or_lt with h | htpos
  · subst h
    simpa using h0 x
  have htb : t < b := ht.2
  have hQ : Continuous (fun p : Icc (0 : ℝ) b × Torus2 => q p.1 p.2) :=
    cmp_continuous_slab hcont
  have hkey : ∀ ε : ℝ, 0 < ε → Real.exp (-c * t) * q t x - (d + ε) * t ≤ M := by
    intro ε hε
    have : CompactSpace (Icc (0 : ℝ) b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let Φ : Icc (0 : ℝ) b × Torus2 → ℝ := fun p =>
      Real.exp (-c * (p.1 : ℝ)) * q p.1 p.2 - (d + ε) * (p.1 : ℝ)
    have hfst : Continuous (fun p : Icc (0 : ℝ) b × Torus2 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hΦ : Continuous Φ :=
      ((Real.continuous_exp.comp (continuous_const.mul hfst)).mul hQ).sub
        (continuous_const.mul hfst)
    let K : Set (Icc (0 : ℝ) b × Torus2) := {p | (p.1 : ℝ) ≤ t}
    have hK : IsCompact K := (isClosed_le hfst continuous_const).isCompact
    have ht0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, (htpos.trans htb).le⟩
    have hne : K.Nonempty := ⟨(⟨0, ht0⟩, x), show (0 : ℝ) ≤ t from htpos.le⟩
    obtain ⟨⟨⟨τ, hτI⟩, xs⟩, hpK, hpmax⟩ := hK.exists_isMaxOn hne hΦ.continuousOn
    have hτt : τ ≤ t := hpK
    rw [isMaxOn_iff] at hpmax
    have hbound : Φ (⟨τ, hτI⟩, xs) ≤ M := by
      rcases hτI.1.eq_or_lt with h | hτpos
      · subst h
        change Real.exp (-c * 0) * q 0 xs - (d + ε) * 0 ≤ M
        simp only [mul_zero, Real.exp_zero, one_mul, sub_zero]
        exact h0 xs
      · exfalso
        have hτ : τ ∈ Ioo (0 : ℝ) b := ⟨hτpos, lt_of_le_of_lt hτt htb⟩
        have hspmax : ∀ y, q τ y ≤ q τ xs := by
          intro y
          have h1 := hpmax (⟨τ, hτI⟩, y) hτt
          change Real.exp (-c * τ) * q τ y - (d + ε) * τ ≤
            Real.exp (-c * τ) * q τ xs - (d + ε) * τ at h1
          have h2 : Real.exp (-c * τ) * q τ y ≤ Real.exp (-c * τ) * q τ xs := by linarith
          exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
        have hlap : flatLap (q τ) xs ≤ 0 := flatLap_nonpos_of_forall_le (hsp τ hτ) hspmax
        have hg : HasDerivAt (fun s => Real.exp (-c * s) * q s xs - (d + ε) * s)
            (Real.exp (-c * τ) * (q' τ xs - c * q τ xs) - (d + ε)) τ := by
          have h := (((hasDerivAt_id' τ).const_mul (-c)).exp.mul (hderiv τ hτ xs)).sub
            ((hasDerivAt_id' τ).const_mul (d + ε))
          convert h using 1
          ring
        have hgmax : ∀ s ∈ Ioo 0 τ, Real.exp (-c * s) * q s xs - (d + ε) * s ≤
            Real.exp (-c * τ) * q τ xs - (d + ε) * τ := by
          intro s hs
          have hsI : s ∈ Icc (0 : ℝ) b := ⟨hs.1.le, by linarith [hs.2]⟩
          exact hpmax (⟨s, hsI⟩, xs) (show s ≤ t by linarith [hs.2])
        have hnonneg := cmp_deriv_nonneg_of_left_max hτpos hg hgmax
        have hin := hineq τ hτ xs
        have hE1 : Real.exp (-c * τ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hc hτpos.le])
        have hEpos := Real.exp_pos (-c * τ)
        have h3 : Real.exp (-c * τ) * (q' τ xs - c * q τ xs) ≤ Real.exp (-c * τ) * d :=
          mul_le_mul_of_nonneg_left (by linarith) hEpos.le
        have h4 : Real.exp (-c * τ) * d ≤ d := mul_le_of_le_one_left hd hE1
        linarith
    have htI : t ∈ Icc (0 : ℝ) b := ⟨htpos.le, htb.le⟩
    exact (hpmax (⟨t, htI⟩, x) (show t ≤ t from le_rfl)).trans hbound
  have hE : Real.exp (-c * t) * q t x ≤ M + d * t := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have h1 := hkey (δ / t) (div_pos hδ htpos)
    rw [add_mul, div_mul_cancel₀ δ htpos.ne'] at h1
    linarith
  have hEE : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]
  calc q t x = Real.exp (c * t) * (Real.exp (-c * t) * q t x) := by
        rw [← mul_assoc, hEE, one_mul]
    _ ≤ Real.exp (c * t) * (M + d * t) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le

/-- Parabolic comparison with a `C²` slab lift (the form used for the continuation bounds). -/
theorem heatSubsolution_le_exp_of_contDiffOn {b c d M : ℝ} {q q' : ℝ → Torus2 → ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Icc 0 b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (fun s => q s x) (q' t x) t)
    (hineq : ∀ t ∈ Ioo 0 b, ∀ x, q' t x - flatLap (q t) x ≤ c * q t x + d)
    (h0 : ∀ x, q 0 x ≤ M) :
    ∀ t ∈ Ico 0 b, ∀ x, q t x ≤ Real.exp (c * t) * (M + d * t) :=
  heatSubsolution_le_exp hc hd hq.continuousOn
    (fun _ ht => hq.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨Ioo_subset_Icc_self ht, mem_univ _⟩))
    hderiv hineq h0

/-- The comparison bound is monotone in time, so it is uniform over slabs of length `≤ H`. -/
theorem heatComparisonBound_mono {c d M t H : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (ht : 0 ≤ t) (htH : t ≤ H) :
    Real.exp (c * t) * (M + d * t) ≤ Real.exp (c * H) * (M + d * H) :=
  mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htH hc))
    (add_le_add_right (mul_le_mul_of_nonneg_left htH hd) M)
    (add_nonneg hM (mul_nonneg hd ht)) (Real.exp_pos _).le

end YangMillsGlobal

end
