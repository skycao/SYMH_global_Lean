/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.YMFlow.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Evolution estimates for the large Higgs field -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal pointwise parabolic Bochner identity for the large Higgs field (L6814–6817).
The skew-adjoint potential contributes zero. -/
theorem higgsDetLarge_hasDerivAt_norm_sq (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {d : Torus2 → 𝔤} {u : ℝ → Torus2 → V} {t : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj)) (x : Torus2)
    (hd : HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A (u t) x
        + S.ρStar (d x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) :
    HasDerivAt (fun s => ‖u s x‖ ^ 2)
      (flatLap (fun y => ‖u t y‖ ^ 2) x
        - 2 * ∑ j : Fin 2,
            ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u t) x‖ ^ 2
        - 2 * ‖u t x‖ ^ 4) t := by
  have hskew := S.inner_rhoStar_left (d x) (u t x) (u t x)
  have hzero : inner ℝ (u t x) (S.ρStar (d x) (u t x)) = 0 := by
    rw [real_inner_comm] at hskew
    change inner ℝ (u t x) (S.ρStar (d x) (u t x)) =
      -inner ℝ (u t x) (S.ρStar (d x) (u t x)) at hskew
    linarith
  convert hasDerivAt_norm_sq_covHeat_ρStar S hA hu x hd using 1
  rw [show ∀ (L P C : V), L + P - C - L = P - C from by intros; abel,
    inner_sub_right, hzero, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Internal restriction of a smooth space-time lift to a time slice
(L6997–6999, L7023–7027). -/
theorem contDiff_torus_slice_of_contDiffOn_lift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) : ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- Internal descent of joint continuity from the periodic lift to the torus slab
(L6997–6999, L7033–7035). -/
theorem continuous_torus_slab_of_continuousOn_lift {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    Continuous (fun q : I × Torus2 => f q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun q => ⟨q.1.property, mem_univ _⟩)

/-- Internal integrability of a continuous spatial density (L6997–6999, L7023–7027). -/
theorem integrable_torus_of_continuous {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal time continuity of the spatial integral of a jointly continuous density
(L6997–6999, L7023–7027, L7033–7035). -/
theorem continuousOn_torus_integral {f : ℝ → Torus2 → ℝ} {I : Set ℝ}
    (hf : Continuous (fun q : I × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun s => ∫ x, f s x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : I => ∫ x, f s x)
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (μ := (volume : Measure Torus2))
    (f := fun (s : I) x => f s x) (s := univ) (k := univ)
    isCompact_univ hf.continuousOn (fun _ x _ hx => (hx (mem_univ x)).elim)

/-- Internal time continuity of the integrated norm power of a field with a continuous lift
(L6997–6999, L7033–7035). -/
theorem continuousOn_torus_integral_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → Torus2 → E} {I : Set ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hu : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ p) I :=
  continuousOn_torus_integral
    ((continuous_torus_slab_of_continuousOn_lift hu).norm.rpow_const (fun _ => Or.inr hp))

private theorem higgs_hasDerivAt_torusIntegral {I : Set ℝ} [CompactSpace I]
    {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : I × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : I × Torus2 => df q.1 q.2))
    (hd : ∀ s ∈ interior I, ∀ x, HasDerivAt (fun v => f v x) (df s x) s)
    {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  have hslice (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp ((continuous_const (y := (⟨s, hs⟩ : I))).prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ interior I := isOpen_interior.mem_nhds ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hslice f hf s (interior_subset hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    (integrable_torus_of_continuous (hslice f hf t (interior_subset ht)))
    (hslice df hdf t (interior_subset ht)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

/-- Internal time derivative of the torus integral of a real power (L6997–6999, L7023–7027). -/
theorem hasDerivAt_torus_integral_rpow_of_contDiffOn {a b q : ℝ} (hq : 1 ≤ q)
    {f : ℝ → Torus2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Ioo a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x ^ q)
      (∫ x, q * f t x ^ (q - 1) * deriv (fun s => f s x) t) t := by
  -- Work on a compact time slab inside the open interval to bound the integrand's derivative.
  let I := Icc ((a + t) / 2) ((t + b) / 2)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hI : I ⊆ Ioo a b := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have htI : t ∈ interior I := by
    rw [show I = Icc ((a + t) / 2) ((t + b) / 2) from rfl, interior_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let lift (z : ℝ × (Fin 2 → ℝ)) := f z.1 (torusProj z.2)
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hfd := hf.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) (y : Fin 2 → ℝ) :
      HasDerivAt (fun v => f v (torusProj y)) (fderiv ℝ lift (s, y) (1, 0)) s := by
    have hd : DifferentiableAt ℝ lift (s, y) :=
      (hf.differentiableOn_one (s, y) ⟨hs, mem_univ _⟩).differentiableAt
        (hopen.mem_nhds ⟨hs, mem_univ _⟩)
    have hcurve : HasDerivAt (fun v : ℝ => (v, y)) (1, 0) s :=
      HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s y)
    exact hd.hasFDerivAt.comp_hasDerivAt s hcurve
  have hsubset : I ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioo a b ×ˢ univ :=
    fun _ hz => ⟨hI hz.1, hz.2⟩
  have hcf := continuous_torus_slab_of_continuousOn_lift (hf.continuousOn.mono hsubset)
  have hcd : Continuous (fun z : I × Torus2 => deriv (fun s => f s z.2) z.1) := by
    apply continuous_torus_slab_of_continuousOn_lift (f := fun s x => deriv (fun v => f v x) s)
    refine (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hfd).mono
      hsubset).congr ?_
    intro z hz
    exact (hderiv z.1 (hI hz.1) z.2).deriv
  apply higgs_hasDerivAt_torusIntegral (I := I)
    (hcf.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ q)))
    ((continuous_const.mul (hcf.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hq)))).mul hcd) ?_ htI
  intro s hs x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := hderiv s (hI (interior_subset hs)) y
  rw [hd.deriv]
  simpa only [mul_comm _ (fderiv ℝ lift (s, y) (1, 0)), mul_assoc] using
    hd.rpow_const (p := q) (Or.inr hq)

private theorem higgs_contDiff_partial {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  rw [torusPartial_lift_eq (hf.differentiable (by norm_num)) j]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem higgs_continuous_flatLap {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) : Continuous (flatLap f) := by
  change Continuous (fun x => flatLap f x)
  simp only [flatLap, Fin.sum_univ_two]
  exact
    (continuous_torusPartial (higgs_contDiff_partial hf 0) 0).add
      (continuous_torusPartial (higgs_contDiff_partial hf 1) 1)

private theorem higgs_integral_regularized_weight_mul_partial_nonpos {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hf₀ : ∀ x, 0 ≤ f x)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (j : Fin 2) :
    (∫ x, (f x + ε) ^ r * torusPartial j (torusPartial j f) x) ≤ 0 := by
  let w (x : Torus2) := (f x + ε) ^ r
  have hpos (x : Torus2) : 0 < f x + ε := add_pos_of_nonneg_of_pos (hf₀ x) hε
  have hw : ContDiff ℝ 1 (w ∘ torusProj) :=
    ((hf.of_le one_le_two).add contDiff_const).rpow_const_of_ne
      (fun y => (hpos (torusProj y)).ne')
  have hweight (x : Torus2) :
      torusPartial j w x = r * (f x + ε) ^ (r - 1) * torusPartial j f x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hd := hf.differentiable (by norm_num) y
    have hdw := (hd.hasFDerivAt.add_const ε).rpow_const (p := r)
      (Or.inl ((hpos (torusProj y)).ne'))
    change HasFDerivAt (w ∘ torusProj) _ y at hdw
    rw [torusPartial_torusProj hdw.differentiableAt j, hdw.fderiv, torusPartial_torusProj hd j]
    rfl
  have hibp := integral_torusPartial_smul_eq_neg hw (higgs_contDiff_partial hf j) j
  simp only [smul_eq_mul] at hibp
  change (∫ x, w x * torusPartial j (torusPartial j f) x) ≤ 0
  have hnn : 0 ≤ ∫ x, torusPartial j w x * torusPartial j f x := by
    apply integral_nonneg
    intro x
    change 0 ≤ torusPartial j w x * torusPartial j f x
    rw [hweight, mul_assoc, ← sq]
    exact mul_nonneg (mul_nonneg hr (Real.rpow_nonneg (hpos x).le _)) (sq_nonneg _)
  linarith

/-- Internal nonpositivity of the torus integral of the flat Laplacian with a real power weight
(L6997–6999, L7023–7027). -/
theorem integral_rpow_weight_mul_flatLap_nonpos {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hf₀ : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, f x ^ r * flatLap f x) ≤ 0 := by
  -- The positive shift permits differentiation of the weight where f vanishes.
  let J (ε : ℝ) := ∫ x, (f x + max 0 ε) ^ r * flatLap f x
  have hc := continuous_of_continuous_comp_torusProj hf.continuous
  have hJ : Continuous J := by
    have hcont : Continuous (fun q : ℝ × Torus2 => (f q.2 + max 0 q.1) ^ r * flatLap f q.2) :=
      (((hc.comp continuous_snd).add (continuous_const.max continuous_fst)).rpow_const
        (fun _ => Or.inr hr)).mul ((higgs_continuous_flatLap hf).comp continuous_snd)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
  have hle : J 0 ≤ 0 := by
    apply le_of_tendsto (hJ.continuousAt (x := 0)).continuousWithinAt
      (x := 𝓝[>] (0 : ℝ))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi (j : Fin 2) : Integrable (fun x => (f x + ε) ^ r *
        torusPartial j (torusPartial j f) x) volume :=
      integrable_torus_of_continuous
        (((hc.add continuous_const).rpow_const (fun _ => Or.inr hr)).mul
          (continuous_torusPartial (higgs_contDiff_partial hf j) j))
    dsimp [J]
    simp only [max_eq_right hε.le, flatLap, Fin.sum_univ_two, mul_add]
    rw [integral_add (hi 0) (hi 1)]
    exact add_nonpos (higgs_integral_regularized_weight_mul_partial_nonpos hf hf₀ hr hε 0)
      (higgs_integral_regularized_weight_mul_partial_nonpos hf hf₀ hr hε 1)
  simpa [J] using hle

private theorem higgs_sq_rpow {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ q = x ^ (2 * q) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Internal spatial continuity of the squared covariant gradient density for the Higgs
representation (L7023–7027, L7037–7044). -/
theorem continuous_covD_ρStar_norm_sq_sum (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {f : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) :
    Continuous (fun x => ∑ j : Fin 2,
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j f x‖ ^ 2) := by
  have hc (j : Fin 2) := continuous_of_continuous_comp_torusProj
    (contDiff_covD_comp_torusProj ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) hA
      (by simpa only [one_add_one_eq_two] using hf) j).continuous
  simp only [Fin.sum_univ_two]
  exact ((hc 0).norm.pow 2).add ((hc 1).norm.pow 2)

/-- Internal `L^p` dissipation inequality for the large Higgs field (L6997–6999, L7023–7027). -/
theorem higgsDetLarge_hasDerivAt_integral_rpow_le (S : YMHSetting n 𝔤 V) {a b p : ℝ}
    (hp : 2 ≤ p) {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤}
    {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) :
    ∀ t ∈ Ioo a b, ∃ D : ℝ, HasDerivAt (fun s => ∫ x, ‖u s x‖ ^ p) D t ∧
      D ≤ -p * ∫ x, (‖u t x‖ ^ (p - 2) *
          ∑ j : Fin 2,
            ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) j (u t) x‖ ^ 2
        + ‖u t x‖ ^ (p + 2)) := by
  intro t ht
  let f (s : ℝ) (x : Torus2) := ‖u s x‖ ^ 2
  let w (x : Torus2) := ‖u t x‖ ^ (p - 2)
  let g (x : Torus2) := ∑ j : Fin 2,
    ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) j (u t) x‖ ^ 2
  let diss (x : Torus2) := w x * g x + ‖u t x‖ ^ (p + 2)
  have hAt : ContDiff ℝ 1 (A t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) ht
  have hut : ContDiff ℝ 2 (u t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) ht
  have hft : ContDiff ℝ 2 (f t ∘ torusProj) := hut.norm_sq ℝ
  have hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ) := (hu.of_le (m := 1) (by simp)).norm_sq ℝ
  have hderiv := hasDerivAt_torus_integral_rpow_of_contDiffOn (q := p / 2) (by linarith) hf ht
  have hpow (s : ℝ) (x : Torus2) : f s x ^ (p / 2) = ‖u s x‖ ^ p := by
    change (‖u s x‖ ^ 2) ^ (p / 2) = _
    rw [higgs_sq_rpow (norm_nonneg _), show 2 * (p / 2) = p by ring]
  have hweight (x : Torus2) : f t x ^ (p / 2 - 1) = w x := by
    change (‖u t x‖ ^ 2) ^ (p / 2 - 1) = _
    rw [higgs_sq_rpow (norm_nonneg _), show 2 * (p / 2 - 1) = p - 2 by ring]
  have hrate (x : Torus2) :
      p / 2 * f t x ^ (p / 2 - 1) * deriv (fun s => f s x) t =
        p / 2 * (w x * flatLap (f t) x) - p * diss x := by
    rw [(higgsDetLarge_hasDerivAt_norm_sq S hAt hut x (heq t ht x)).deriv, hweight]
    have hreact : w x * ‖u t x‖ ^ 4 = ‖u t x‖ ^ (p + 2) := by
      change ‖u t x‖ ^ (p - 2) * ‖u t x‖ ^ 4 = _
      rw [show ‖u t x‖ ^ 4 = ‖u t x‖ ^ (4 : ℝ) from (Real.rpow_natCast _ 4).symm,
        ← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hp) (by positivity),
        show p - 2 + 4 = p + 2 by ring]
    change p / 2 * w x * (flatLap (f t) x - 2 * g x - 2 * ‖u t x‖ ^ 4) =
      p / 2 * (w x * flatLap (f t) x) - p * diss x
    dsimp only [diss]
    rw [← hreact]
    ring
  simp_rw [hpow, hrate] at hderiv
  refine ⟨_, hderiv, ?_⟩
  have hnorm := (continuous_of_continuous_comp_torusProj hut.continuous).norm
  have hw : Continuous w := hnorm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp))
  have hdiss : Continuous diss :=
    (hw.mul (continuous_covD_ρStar_norm_sq_sum S hAt hut)).add
      (hnorm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p + 2)))
  have hi : Integrable (fun x => p / 2 * (w x * flatLap (f t) x)) volume :=
    integrable_torus_of_continuous (continuous_const.mul (hw.mul (higgs_continuous_flatLap hft)))
  have hj : Integrable (fun x => p * diss x) volume :=
    integrable_torus_of_continuous (continuous_const.mul hdiss)
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul]
  have hsign := integral_rpow_weight_mul_flatLap_nonpos hft (fun x => sq_nonneg ‖u t x‖)
    (r := p / 2 - 1) (by linarith)
  simp_rw [hweight] at hsign
  change p / 2 * (∫ x, w x * flatLap (f t) x) - p * (∫ x, diss x) ≤ -p * (∫ x, diss x)
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p / 2 by linarith) hsign]

/-- Internal quartic dissipation inequality keeping only the gradient term (L7023–7027). -/
theorem higgsDetLarge_hasDerivAt_integral_pow_four_le (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) :
    ∀ t ∈ Ioo a b, ∃ D : ℝ, HasDerivAt (fun s => ∫ x, ‖u s x‖ ^ 4) D t ∧
      D ≤ -4 * ∫ x, ‖u t x‖ ^ 2 *
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) j (u t) x‖ ^ 2 := by
  intro t ht
  obtain ⟨D, hD, hle⟩ :=
    higgsDetLarge_hasDerivAt_integral_rpow_le S (p := 4) (by norm_num) hA hu heq t ht
  have hAt : ContDiff ℝ 1 (A t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) ht
  have hut : ContDiff ℝ 2 (u t ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) ht
  have hc := (continuous_of_continuous_comp_torusProj hut.continuous).norm
  have hi : Integrable (fun x => ‖u t x‖ ^ 2 *
      ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) j (u t) x‖ ^ 2)
      volume :=
    integrable_torus_of_continuous ((hc.pow 2).mul (continuous_covD_ρStar_norm_sq_sum S hAt hut))
  have hj : Integrable (fun x => ‖u t x‖ ^ 6) volume :=
    integrable_torus_of_continuous (hc.pow 6)
  simp only [show (4 : ℝ) = ↑(4 : ℕ) from rfl, Real.rpow_natCast] at hD
  simp only [show (4 : ℝ) - 2 = ↑(2 : ℕ) by norm_num,
    show (4 : ℝ) + 2 = ↑(6 : ℕ) by norm_num, Real.rpow_natCast] at hle
  rw [integral_add hi hj] at hle
  have hnonneg : 0 ≤ ∫ x, ‖u t x‖ ^ 6 :=
    integral_nonneg fun x => pow_nonneg (norm_nonneg (u t x)) 6
  exact ⟨D, hD, by linarith only [hle, hnonneg]⟩

/-- Internal antitonicity on a closed time interval from the nonpositive derivative at
interior times (L6997–6999, L7023–7027). -/
theorem antitoneOn_Icc_of_hasDerivAt_nonpos {T : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ D, HasDerivAt F D s ∧ D ≤ 0) :
    AntitoneOn F (Icc 0 T) := by
  have hderiv (s : ℝ) (hs : s ∈ interior (Icc (0 : ℝ) T)) :
      HasDerivAt F (deriv F s) s ∧ deriv F s ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨D, hD, hD₀⟩ := hd s hs
    rw [hD.deriv]
    exact ⟨hD, hD₀⟩
  exact antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF
    (fun s hs => (hderiv s hs).1.differentiableAt.differentiableWithinAt)
    (fun s hs => (hderiv s hs).2)

/-- Internal decrease estimate for the `L^p` Higgs energy (L6996–7019). -/
theorem rpow_drop_of_hasDerivAt_le {p κ Λ γ : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hΛ : 0 < Λ)
    (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (F : ℝ → ℝ), 0 ≤ T → ContinuousOn F (Icc 0 T) →
      (∀ s ∈ Icc 0 T, 0 ≤ F s) →
      (∀ s ∈ Ioo 0 T, ∃ D : ℝ, HasDerivAt F D s ∧ D ≤ -κ * F s ^ ((p + 2) / p)) →
      T * F 0 ^ (2 / p) ≤ Λ →
      ∀ t ∈ Icc 0 T, c * F 0 ^ ((γ + 2) / p) * t ≤ F 0 ^ (γ / p) - F t ^ (γ / p) := by
  let q := γ / p
  let r := 2 / p
  let k : ℝ := 1 / 2
  let c₁ := (1 - k ^ q) / Λ
  let c₂ := q * κ * k ^ (q + r)
  have hq : 0 < q := div_pos hγ hp
  have hr : 0 < r := div_pos (by norm_num) hp
  have hqr : 0 < q + r := add_pos hq hr
  have hk : 0 < k := by norm_num [k]
  have hkq : k ^ q < 1 := Real.rpow_lt_one hk.le (by norm_num [k]) hq
  have hc₁ : 0 < c₁ := div_pos (sub_pos.mpr hkq) hΛ
  have hc₂ : 0 < c₂ := mul_pos (mul_pos hq hκ) (Real.rpow_pos_of_pos hk _)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro T F hT hF hF₀ hd hsmall t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_Icc_of_hasDerivAt_nonpos hF
    intro s hs
    obtain ⟨D, hD, hle⟩ := hd s hs
    exact ⟨D, hD, hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
      (Real.rpow_nonneg (hF₀ s (Ioo_subset_Icc_self hs)) _))⟩
  rw [add_div γ 2 p]
  change min c₁ c₂ * F 0 ^ (q + r) * t ≤ F 0 ^ q - F t ^ q
  rcases (hF₀ 0 h0).eq_or_lt with hzero | hpos
  · have hFt : F t = 0 := le_antisymm ((hanti h0 ht ht.1).trans_eq hzero.symm) (hF₀ t ht)
    simp [← hzero, hFt, Real.zero_rpow hqr.ne', Real.zero_rpow hq.ne']
  by_cases hlarge : k * F 0 ≤ F t
  · let H : ℝ → ℝ := fun s => F s ^ q
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hH : ContinuousOn H (Icc 0 t) :=
      ((Real.continuous_rpow_const hq.le).comp_continuousOn hF).mono hsub
    have hrate (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
        HasDerivAt H (deriv H s) s ∧ deriv H s ≤ -(c₂ * F 0 ^ (q + r)) := by
      rw [interior_Icc] at hs
      have hsT : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
      have hsK := hlarge.trans (hanti hsT ht hs.2.le)
      have hFs : 0 < F s := (mul_pos hk hpos).trans_le hsK
      obtain ⟨D, hD, hle⟩ := hd s ⟨hs.1, hs.2.trans_le ht.2⟩
      have hHD : HasDerivAt H (q * F s ^ (q - 1) * D) s := by
        simpa only [mul_comm _ D, mul_assoc] using hD.rpow_const (p := q) (Or.inl hFs.ne')
      refine ⟨by rw [hHD.deriv]; exact hHD, ?_⟩
      rw [add_div p 2 p, div_self hp.ne'] at hle
      rw [hHD.deriv]
      calc
        q * F s ^ (q - 1) * D ≤ q * F s ^ (q - 1) * (-κ * F s ^ (1 + r)) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hq.le (Real.rpow_nonneg hFs.le _))
        _ = -(q * κ * (F s ^ (q - 1) * F s ^ (1 + r))) := by ring
        _ = -(q * κ * F s ^ (q + r)) := by
          rw [← Real.rpow_add hFs, show (q - 1) + (1 + r) = q + r by ring]
        _ ≤ -(c₂ * F 0 ^ (q + r)) := by
          have hw := Real.rpow_le_rpow (mul_nonneg hk.le hpos.le) hsK hqr.le
          rw [Real.mul_rpow hk.le hpos.le] at hw
          dsimp [c₂]
          nlinarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hq.le hκ.le)]
    have hdrop := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le hH
      (fun s hs => (hrate s hs).1.differentiableAt.differentiableWithinAt)
      (fun s hs => (hrate s hs).2) 0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
    change F t ^ q - F 0 ^ q ≤ _ at hdrop
    have hcoef := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Real.rpow_nonneg hpos.le (q + r))) ht.1
    linarith
  · have hFt := Real.rpow_le_rpow (hF₀ t ht) (le_of_not_ge hlarge) hq.le
    rw [Real.mul_rpow hk.le hpos.le] at hFt
    have htime : t * F 0 ^ r ≤ Λ :=
      (mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hpos.le _)).trans hsmall
    have hcoef := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂)
      (mul_nonneg (Real.rpow_nonneg hpos.le r) ht.1)
    have hcΛ : c₁ * Λ = 1 - k ^ q := div_mul_cancel₀ _ hΛ.ne'
    calc
      min c₁ c₂ * F 0 ^ (q + r) * t = F 0 ^ q * (min c₁ c₂ * (F 0 ^ r * t)) := by
        rw [Real.rpow_add hpos]
        ring
      _ ≤ F 0 ^ q * (c₁ * Λ) :=
        mul_le_mul_of_nonneg_left
          (hcoef.trans (mul_le_mul_of_nonneg_left (by rwa [mul_comm]) hc₁.le))
          (Real.rpow_nonneg hpos.le _)
      _ ≤ F 0 ^ q - F t ^ q := by rw [hcΛ]; nlinarith only [hFt]

/-- Internal `L^4` Higgs decrease estimate retaining the gradient term (L7020–7027). -/
theorem rpow_drop_of_hasDerivAt_le_four {γ T : ℝ} (hγ : 4 ≤ γ) {F G : ℝ → ℝ} (hT : 0 ≤ T)
    (hF : ContinuousOn F (Icc 0 T)) (hF0 : ∀ s ∈ Icc 0 T, 0 ≤ F s)
    (hG : ContinuousOn G (Ioc 0 T)) (hG0 : ∀ s ∈ Ioc 0 T, 0 ≤ G s)
    (hderiv : ∀ s ∈ Ioo 0 T, ∃ D : ℝ, HasDerivAt F D s ∧ D ≤ -4 * G s) :
    ∀ t ∈ Icc 0 T,
      γ * F t ^ ((γ - 4) / 4) * ∫ s in (0 : ℝ)..t, G s ≤ F 0 ^ (γ / 4) - F t ^ (γ / 4) := by
  intro t ht
  have hq : 1 ≤ γ / 4 := by linarith
  have he : 0 ≤ (γ - 4) / 4 := by linarith
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_Icc_of_hasDerivAt_nonpos hF
    intro s hs
    obtain ⟨D, hD, hle⟩ := hderiv s hs
    exact ⟨D, hD, hle.trans (by linarith [hG0 s ⟨hs.1, hs.2.le⟩])⟩
  by_cases hi : IntervalIntegrable G volume 0 t
  · let C := γ * F t ^ ((γ - 4) / 4)
    -- The primitive is continuous at zero and differentiable at interior times.
    let H (s : ℝ) := F s ^ (γ / 4) + C * ∫ v in (0 : ℝ)..s, G v
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hGcInt : ContinuousOn (fun s => ∫ v in (0 : ℝ)..s, G v) (Icc 0 t) := by
      simpa only [uIcc_of_le ht.1] using
        intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    have hH : ContinuousOn H (Icc 0 t) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ γ / 4)).comp_continuousOn
        (hF.mono hsub)).add (continuousOn_const.mul hGcInt)
    have hantiH : AntitoneOn H (Icc 0 t) := by
      apply antitoneOn_Icc_of_hasDerivAt_nonpos hH
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hsG : s ∈ Ioc 0 T := ⟨hsT.1, hsT.2.le⟩
      have hGc : ContinuousAt G s :=
        (hG s hsG).continuousAt (Filter.mem_of_superset
          (Ioo_mem_nhds hsT.1 hsT.2) Ioo_subset_Ioc_self)
      have hGi : IntervalIntegrable G volume 0 s :=
        hi.mono_set (by simpa only [uIcc_of_le hs.1.le, uIcc_of_le ht.1] using
          (Icc_subset_Icc_right hs.2.le : Icc (0 : ℝ) s ⊆ Icc 0 t))
      have hprimitive := intervalIntegral.integral_hasDerivAt_right hGi
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hG.mono Ioo_subset_Ioc_self) s hsT) hGc
      obtain ⟨D, hD, hDle⟩ := hderiv s hsT
      have hpower := hD.rpow_const (p := γ / 4) (Or.inr hq)
      rw [show γ / 4 - 1 = (γ - 4) / 4 by ring] at hpower
      refine ⟨_, hpower.add (hprimitive.const_mul C), ?_⟩
      have hFs := hF0 s (Ioo_subset_Icc_self hsT)
      have hweight := Real.rpow_le_rpow (hF0 t ht)
        (hanti (Ioo_subset_Icc_self hsT) ht hs.2.le) he
      have hDle' := mul_le_mul_of_nonneg_left hDle
        (mul_nonneg (show 0 ≤ γ / 4 by linarith) (Real.rpow_nonneg hFs ((γ - 4) / 4)))
      have hweight' := mul_le_mul_of_nonneg_right hweight
        (mul_nonneg (show 0 ≤ γ by linarith) (hG0 s hsG))
      dsimp [C]
      nlinarith only [hDle', hweight']
    have hdrop := hantiH (show 0 ∈ Icc (0 : ℝ) t from ⟨le_rfl, ht.1⟩)
      (show t ∈ Icc (0 : ℝ) t from ⟨ht.1, le_rfl⟩) ht.1
    dsimp [H, C] at hdrop
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hdrop
    linarith
  · rw [intervalIntegral.integral_undef hi, mul_zero, sub_nonneg]
    exact Real.rpow_le_rpow (hF0 t ht) (hanti h0 ht ht.1) (by linarith)

/-- Internal formula for the unnormalized torus volume used in the Hölder estimate (L7009). -/
theorem torus_volume_univ : volume (univ : Set Torus2) = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
  rw [show (volume : Measure Torus2) = Measure.pi (fun _ : Fin 2 =>
    (volume : Measure (AddCircle (2 * Real.pi)))) from volume_pi, Measure.pi_univ]
  simp only [Fin.prod_univ_two, AddCircle.measure_univ, pow_two,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]

/-- Internal Hölder estimate on the torus used in the proof of `pr:shiggsdet_decrease`
(L6997–6999, L7006–7009). -/
theorem torus_integral_rpow_rpow_le {f : Torus2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫ x, f x ^ p) ^ (1 / p) ≤
      ((2 * Real.pi) ^ 2) ^ (1 / p - 1 / q) * (∫ x, f x ^ q) ^ (1 / q) := by
  have hq := hp.trans_le hpq
  have hnorm (r : ℝ) (hr : 0 < r) :
      eLpNorm f (ENNReal.ofReal r) volume = ENNReal.ofReal ((∫ x, f x ^ r) ^ (1 / r)) := by
    have hmem : MemLp f (ENNReal.ofReal r) volume :=
      hf.memLp_of_hasCompactSupport (.of_compactSpace _)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le, one_div]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure Torus2))
    (ENNReal.ofReal_le_ofReal hpq) hf.aestronglyMeasurable
  have hq0 : 0 ≤ ∫ x, f x ^ q := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) q
  rw [hnorm p hp, hnorm q hq, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le,
    torus_volume_univ, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hq0 _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hq0 _) (by positivity))] at hle
  simpa only [mul_comm] using hle

/-- Internal time-smallness estimate used in the proof of `pr:shiggsdet_decrease` (L7006–7009).
The source's `‖h₀⁺‖_{L^r} ≥ 1` threshold is not used. -/
theorem torus_smallness_rpow_bound {f : Torus2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {T p r : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hp : 2 ≤ p) (hpr : p ≤ r)
    (hsmall : T ^ (1 / 2 - 1 / r) * (∫ x, f x ^ r) ^ (1 / r) ≤ 1) :
    T * ((∫ x, f x ^ p) ^ (1 / p)) ^ 2 ≤ ((2 * Real.pi) ^ 2) ^ (2 * (1 / p - 1 / r)) := by
  have hp' : 0 < p := by linarith
  have hr : 0 < r := hp'.trans_le hpr
  have hp0 : 0 ≤ ∫ x, f x ^ p := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p
  have hr0 : 0 ≤ ∫ x, f x ^ r := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) r
  let N := (∫ x, f x ^ r) ^ (1 / r)
  let C := ((2 * Real.pi) ^ 2) ^ (1 / p - 1 / r)
  have htime : T * N ^ 2 ≤ 1 := by
    rcases hT0.eq_or_lt with hzero | hpos
    · simp [← hzero]
    have hfactor : T = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hT0, ← Real.rpow_add hpos]
      rw [show 2 / r + (1 / 2 - 1 / r) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
    have hsmall_sq : (T ^ (1 / 2 - 1 / r) * N) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hT0 _) (Real.rpow_nonneg hr0 _)) hsmall 2
    have hTpow : T ^ (2 / r) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hT0 hT1
        (div_nonneg (by norm_num) hr.le : 0 ≤ 2 / r)
    calc
      T * N ^ 2 = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r) * N) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← hfactor]
      _ ≤ T ^ (2 / r) * 1 := mul_le_mul_of_nonneg_left hsmall_sq (Real.rpow_nonneg hT0 _)
      _ ≤ 1 := by simpa only [mul_one] using hTpow
  calc
    T * ((∫ x, f x ^ p) ^ (1 / p)) ^ 2 ≤ T * (C * N) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg hp0 _) (torus_integral_rpow_rpow_le hf hf0 hp' hpr) 2)
        hT0
    _ = C ^ 2 * (T * N ^ 2) := by rw [mul_pow]; ring
    _ ≤ C ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left htime (sq_nonneg C)
    _ = _ := by
      dsimp only [C]
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring

/-- Internal lower bound on the reaction term by the `L^p` norm, used in the proof of
`pr:shiggsdet_decrease` (L6997–6999). -/
theorem torus_integral_rpow_succ_le {f : Torus2 → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    ((2 * Real.pi) ^ 2) ^ (-(2 / p)) * (∫ x, f x ^ p) ^ ((p + 2) / p) ≤
      ∫ x, f x ^ (p + 2) := by
  have hq : 0 < p + 2 := by linarith
  have hp0 : 0 ≤ ∫ x, f x ^ p := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p
  have hq0 : 0 ≤ ∫ x, f x ^ (p + 2) :=
    integral_nonneg fun x => Real.rpow_nonneg (hf0 x) (p + 2)
  have hvol : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hp0 (1 / p))
    (torus_integral_rpow_rpow_le hf hf0 hp (show p ≤ p + 2 by linarith)) hq.le
  rw [← Real.rpow_mul hp0, Real.mul_rpow (Real.rpow_nonneg hvol.le _) (Real.rpow_nonneg hq0 _),
    one_div (p + 2), Real.rpow_inv_rpow hq0 hq.ne', ← Real.rpow_mul hvol.le,
    show 1 / p * (p + 2) = (p + 2) / p by ring,
    show (1 / p - (p + 2)⁻¹) * (p + 2) = 2 / p by field_simp; ring] at hle
  rw [Real.rpow_neg hvol.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hvol _)]
  simpa only [mul_comm] using hle

/-- Internal decrease of the `L^p` norm used in the proof of `pr:shiggsdet_decrease`
(L6763–6775, L6996–7019). -/
theorem higgsDetLarge_rpow_norm_drop (S : YMHSetting n 𝔤 V) {p Λ γ : ℝ} (hp : 2 ≤ p)
    (hΛ : 0 < Λ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (A : ℝ → Torus2 → OneFormVal 𝔤) (d : ℝ → Torus2 → 𝔤)
      (u : ℝ → Torus2 → V), 0 ≤ T →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
        (Ioo 0 T ×ˢ univ) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
        (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
        (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
          + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t) →
      ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ p) (Icc 0 T) →
      T * ((∫ x, ‖u 0 x‖ ^ p) ^ (1 / p)) ^ 2 ≤ Λ →
      ∀ t ∈ Icc 0 T,
        c * ((∫ x, ‖u 0 x‖ ^ p) ^ (1 / p)) ^ (γ + 2) * t ≤
          ((∫ x, ‖u 0 x‖ ^ p) ^ (1 / p)) ^ γ - ((∫ x, ‖u t x‖ ^ p) ^ (1 / p)) ^ γ := by
  have hp' : 0 < p := by linarith
  let C := ((2 * Real.pi) ^ 2) ^ (-(2 / p))
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨c, hc, hdrop⟩ := rpow_drop_of_hasDerivAt_le hp' (mul_pos hp' hC) hΛ hγ
  refine ⟨c, hc, ?_⟩
  intro T A d u hT hA hu heq hF hsmall t ht
  let F (s : ℝ) := ∫ x, ‖u s x‖ ^ p
  have hF0 (s : ℝ) : 0 ≤ F s := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ D, HasDerivAt F D s ∧ D ≤ -(p * C) * F s ^ ((p + 2) / p) := by
    obtain ⟨D, hD, hle⟩ := higgsDetLarge_hasDerivAt_integral_rpow_le S hp hA hu heq s hs
    have hAs : ContDiff ℝ 1 (A s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) hs
    have hus : ContDiff ℝ 2 (u s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) hs
    have hnorm := (continuous_of_continuous_comp_torusProj hus.continuous).norm
    let g (x : Torus2) := ‖u s x‖ ^ (p - 2) *
      ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2
    have hg : Integrable g volume := integrable_torus_of_continuous
      ((hnorm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp))).mul
        (continuous_covD_ρStar_norm_sq_sum S hAs hus))
    have hg0 : 0 ≤ ∫ x, g x := integral_nonneg fun x => by dsimp [g]; positivity
    have hreact := integrable_torus_of_continuous
      (hnorm.rpow_const (fun _ => Or.inr (show 0 ≤ p + 2 by linarith)))
    change D ≤ -p * ∫ x, g x + ‖u s x‖ ^ (p + 2) at hle
    rw [integral_add hg hreact] at hle
    have hholder : C * F s ^ ((p + 2) / p) ≤ ∫ x, ‖u s x‖ ^ (p + 2) :=
      torus_integral_rpow_succ_le hnorm (fun _ => norm_nonneg _) hp'
    refine ⟨D, hD, hle.trans ?_⟩
    calc
      -p * ((∫ x, g x) + ∫ x, ‖u s x‖ ^ (p + 2)) ≤ -p * (C * F s ^ ((p + 2) / p)) :=
        mul_le_mul_of_nonpos_left (hholder.trans (le_add_of_nonneg_left hg0))
          (neg_nonpos.mpr hp'.le)
      _ = _ := by ring
  have hpower (s a : ℝ) : (F s ^ (1 / p)) ^ a = F s ^ (a / p) := by
    rw [← Real.rpow_mul (hF0 s), show 1 / p * a = a / p by ring]
  change T * (F 0 ^ (1 / p)) ^ 2 ≤ Λ at hsmall
  rw [← Real.rpow_natCast, hpower] at hsmall
  change c * (F 0 ^ (1 / p)) ^ (γ + 2) * t ≤ (F 0 ^ (1 / p)) ^ γ - (F t ^ (1 / p)) ^ γ
  simpa only [hpower] using hdrop T F hT hF (fun s _ => hF0 s) hderiv hsmall t ht

/-- Internal quartic decrease with the gradient dissipation retained, used in the proof of
`e:shiggedet_decrease_L4` (L7020–7027). -/
theorem higgsDetLarge_four_norm_drop (S : YMHSetting n 𝔤 V) {γ T : ℝ} (hγ : 4 ≤ γ)
    (hT : 0 ≤ T) {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hF : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 4) (Icc 0 T))
    (hG : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 2 *
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      (Ioc 0 T)) :
    ∀ t ∈ Icc 0 T,
      γ * ((∫ x, ‖u t x‖ ^ 4) ^ (1 / 4 : ℝ)) ^ (γ - 4) *
          (∫ s in (0 : ℝ)..t, ∫ x, ‖u s x‖ ^ 2 *
            ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
        ≤ ((∫ x, ‖u 0 x‖ ^ 4) ^ (1 / 4 : ℝ)) ^ γ - ((∫ x, ‖u t x‖ ^ 4) ^ (1 / 4 : ℝ)) ^ γ := by
  let F (s : ℝ) := ∫ x, ‖u s x‖ ^ 4
  let G (s : ℝ) := ∫ x, ‖u s x‖ ^ 2 *
    ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2
  have hF0 (s : ℝ) : 0 ≤ F s := integral_nonneg fun _ => by positivity
  have hG0 (s : ℝ) : 0 ≤ G s := integral_nonneg fun _ => by positivity
  have hpower (s a : ℝ) : (F s ^ (1 / 4 : ℝ)) ^ a = F s ^ (a / 4) := by
    rw [← Real.rpow_mul (hF0 s), show 1 / 4 * a = a / 4 by ring]
  intro t ht
  change γ * (F t ^ (1 / 4 : ℝ)) ^ (γ - 4) * (∫ s in (0 : ℝ)..t, G s) ≤
    (F 0 ^ (1 / 4 : ℝ)) ^ γ - (F t ^ (1 / 4 : ℝ)) ^ γ
  simpa only [hpower] using rpow_drop_of_hasDerivAt_le_four hγ hT hF (fun s _ => hF0 s)
    hG (fun s _ => hG0 s) (higgsDetLarge_hasDerivAt_integral_pow_four_le S hA hu heq) t ht

/-- Internal `L^p` contraction for finite `p ≥ 2`, used in the proof of
`lemma:shiggsdet-L-infty` (L7033–7035). -/
theorem higgsDetLarge_integral_rpow_le_initial (S : YMHSetting n 𝔤 V) {p T : ℝ} (hp : 2 ≤ p)
    {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hF : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ p) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∫ x, ‖u t x‖ ^ p ≤ ∫ x, ‖u 0 x‖ ^ p := by
  have hanti := antitoneOn_Icc_of_hasDerivAt_nonpos hF (by
    intro s hs
    obtain ⟨D, hD, hle⟩ := higgsDetLarge_hasDerivAt_integral_rpow_le S hp hA hu heq s hs
    have hp0 : 0 ≤ p := by linarith
    exact ⟨D, hD, hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0)
      (integral_nonneg fun _ => by positivity))⟩)
  intro t ht
  exact hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- Internal pointwise Kato inequality used in the proof of `lemma:shiggsdet-L-infty` (L7043).
At a zero of the field, the norm has a local minimum along the coordinate line. -/
theorem abs_torusPartial_norm_le_norm_covD (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {u : Torus2 → V} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) (j : Fin 2) :
    |torusPartial j (fun y => ‖u y‖) x| ≤
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x‖ := by
  by_cases hx : u x = 0
  · have hmin : IsLocalMin (fun t : ℝ =>
        ‖u (x + Pi.single j (t : AddCircle (2 * Real.pi)))‖) 0 := by
      apply Eventually.of_forall
      intro t
      simp [hx]
    rw [torusPartial, hmin.deriv_eq_zero, abs_zero]
    exact norm_nonneg _
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let v := u (torusProj y)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hx
  have hd := hu.differentiable (by simp) y
  have hnorm := hd.hasFDerivAt.norm_sq.sqrt (show ‖v‖ ^ 2 ≠ 0 by positivity)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at hnorm
  change HasFDerivAt ((fun z => ‖u z‖) ∘ torusProj) _ y at hnorm
  have hpartial :
      torusPartial j (fun z => ‖u z‖) (torusProj y) =
        inner ℝ v (torusPartial j u (torusProj y)) / ‖v‖ := by
    rw [torusPartial_torusProj hnorm.differentiableAt j, hnorm.fderiv, torusPartial_torusProj hd j]
    simp only [two_nsmul, smul_apply, smul_eq_mul, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← two_mul]
    change (1 / (2 * ‖v‖)) * (2 * inner ℝ v _) = _
    rw [one_div, ← div_eq_inv_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hzero : inner ℝ v (S.ρStar (A (torusProj y) j) v) = 0 := by
    linarith only [S.inner_rhoStar_left (A (torusProj y) j) v v,
      real_inner_comm (S.ρStar (A (torusProj y) j) v) v]
  have hinner : inner ℝ v (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u (torusProj y)) =
      inner ℝ v (torusPartial j u (torusProj y)) := by
    rw [covD, inner_add_right]
    change _ + inner ℝ v (S.ρStar (A (torusProj y) j) v) = _
    rw [hzero, add_zero]
  rw [hpartial, ← hinner, abs_div, abs_of_nonneg hv.le, div_le_iff₀ hv, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- Internal integrated gradient bound from the quadratic dissipation inequality, used in the
proof of `lemma:shiggsdet-L-infty` (L7036–7038, L7045). -/
theorem higgsDetLarge_integral_gradient_sq_le (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hF : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 2) (Icc 0 T))
    (hG : ContinuousOn (fun s => ∫ x,
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      (Ioc 0 T)) :
    ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, ∫ x,
          ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
        ≤ 1 / 2 * ∫ x, ‖u 0 x‖ ^ 2 := by
  let F (s : ℝ) := 2 * ∫ x, ‖u s x‖ ^ 2
  let G (s : ℝ) := ∫ x, ∑ j : Fin 2,
    ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2
  have hFc : ContinuousOn F (Icc 0 T) := continuousOn_const.mul hF
  have hF0 (s : ℝ) : 0 ≤ F s := mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)
  have hG0 (s : ℝ) : 0 ≤ G s := integral_nonneg fun _ => by positivity
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 T) : ∃ D, HasDerivAt F D s ∧ D ≤ -4 * G s := by
    obtain ⟨D, hD, hle⟩ :=
      higgsDetLarge_hasDerivAt_integral_rpow_le S (p := 2) le_rfl hA hu heq s hs
    have hAs : ContDiff ℝ 1 (A s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) hs
    have hus : ContDiff ℝ 2 (u s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) hs
    have hg := integrable_torus_of_continuous (continuous_covD_ρStar_norm_sq_sum S hAs hus)
    have hreact : Integrable (fun x => ‖u s x‖ ^ 4) volume := integrable_torus_of_continuous
      ((continuous_of_continuous_comp_torusProj hus.continuous).norm.pow 4)
    simp only [show (2 : ℝ) = ↑(2 : ℕ) from rfl, Real.rpow_natCast] at hD
    simp only [sub_self, Real.rpow_zero, one_mul,
      show (2 : ℝ) + 2 = ↑(4 : ℕ) by norm_num, Real.rpow_natCast] at hle
    rw [integral_add hg hreact] at hle
    have hreact0 : 0 ≤ ∫ x, ‖u s x‖ ^ 4 := integral_nonneg fun _ => by positivity
    refine ⟨2 * D, hD.const_mul 2, ?_⟩
    dsimp only [G]
    linarith only [hle, hreact0]
  intro t ht
  have hdrop := rpow_drop_of_hasDerivAt_le_four (γ := 4) le_rfl hT hFc (fun s _ => hF0 s)
    hG (fun s _ => hG0 s) hderiv t ht
  norm_num only [sub_self, zero_div, Real.rpow_zero, mul_one, div_self (by norm_num : (4 : ℝ) ≠ 0),
    Real.rpow_one] at hdrop
  change (∫ s in (0 : ℝ)..t, G s) ≤ _
  have ht0 : 0 ≤ ∫ x, ‖u t x‖ ^ 2 := integral_nonneg fun _ => by positivity
  dsimp only [F] at hdrop
  linarith only [hdrop, ht0]

/-- Internal integrability criterion for a dissipation bounded by the negative energy derivative
(L7023–7027, L7036–7045). -/
private theorem intervalIntegrable_of_dissipation {c T : ℝ} {F G : ℝ → ℝ} (hc : 0 < c)
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (hG : ContinuousOn G (Ioc 0 T))
    (hG0 : ∀ s, 0 ≤ G s)
    (hderiv : ∀ s ∈ Ioo 0 T, ∃ D, HasDerivAt F D s ∧ D ≤ -c * G s) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable G volume 0 t := by
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => -F r / c) (-deriv F s / c) s ∧ G s ≤ -deriv F s / c := by
    obtain ⟨D, hD, hle⟩ := hderiv s hs
    rw [hD.deriv]
    refine ⟨hD.neg.div_const c, (le_div_iff₀ hc).2 ?_⟩
    linarith only [hle]
  have hmajorant : IntegrableOn (fun s => -deriv F s / c) (Ioc 0 T) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (hF.neg.div_const c)
      (fun s hs => (hbound s hs).1) (fun s hs => (hG0 s).trans (hbound s hs).2)
  have hi : IntervalIntegrable G volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine hmajorant.mono' (hG.aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
      simpa only [Real.norm_of_nonneg (hG0 s)] using (hbound s hs).2
  intro t ht
  apply hi.mono_set
  simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using
    (Icc_subset_Icc_right ht.2 : Icc (0 : ℝ) t ⊆ Icc 0 T)

/-- Internal integrability of the quartic dissipation up to the initial time (L7023–7027). -/
theorem higgsDetLarge_intervalIntegrable_dissipation_four (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 ≤ T) {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hF : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 4) (Icc 0 T))
    (hG : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 2 *
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      (Ioc 0 T)) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => ∫ x, ‖u s x‖ ^ 2 *
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      volume 0 t := by
  refine intervalIntegrable_of_dissipation (c := 4) (by norm_num) hT hF hG ?_ ?_
  · exact fun _ => integral_nonneg fun _ => by positivity
  · exact higgsDetLarge_hasDerivAt_integral_pow_four_le S hA hu heq

/-- Internal integrability of the quadratic dissipation up to the initial time (L7036–7045). -/
theorem higgsDetLarge_intervalIntegrable_dissipation_two (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 ≤ T) {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hF : ContinuousOn (fun s => ∫ x, ‖u s x‖ ^ 2) (Icc 0 T))
    (hG : ContinuousOn (fun s => ∫ x,
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      (Ioc 0 T)) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => ∫ x,
        ∑ j : Fin 2, ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A s) j (u s) x‖ ^ 2)
      volume 0 t := by
  refine intervalIntegrable_of_dissipation (c := 2) (by norm_num) hT hF hG ?_ ?_
  · exact fun _ => integral_nonneg fun _ => by positivity
  intro s hs
  obtain ⟨D, hD, hle⟩ :=
    higgsDetLarge_hasDerivAt_integral_rpow_le S (p := 2) le_rfl hA hu heq s hs
  have hAs : ContDiff ℝ 1 (A s ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) hs
  have hus : ContDiff ℝ 2 (u s ∘ torusProj) :=
    contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) hs
  have hg := integrable_torus_of_continuous (continuous_covD_ρStar_norm_sq_sum S hAs hus)
  have hreact : Integrable (fun x => ‖u s x‖ ^ 4) volume := integrable_torus_of_continuous
    ((continuous_of_continuous_comp_torusProj hus.continuous).norm.pow 4)
  simp only [show (2 : ℝ) = ↑(2 : ℕ) from rfl, Real.rpow_natCast] at hD
  simp only [sub_self, Real.rpow_zero, one_mul,
    show (2 : ℝ) + 2 = ↑(4 : ℕ) by norm_num, Real.rpow_natCast] at hle
  rw [integral_add hg hreact] at hle
  have hreact0 : 0 ≤ ∫ x, ‖u s x‖ ^ 4 := integral_nonneg fun _ => by positivity
  exact ⟨D, hD, by linarith only [hle, hreact0]⟩

/-- Internal pointwise comparison from high power integrals on the torus. -/
private theorem torus_le_iSup_of_integral_pow_le {f g : Torus2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hpow : ∀ p : ℕ, 2 ≤ p → (∫ x, f x ^ p) ≤ ∫ x, g x ^ p) :
    ∀ x, f x ≤ ⨆ y, g y := by
  let M := ⨆ y, g y
  have hgM (y : Torus2) : g y ≤ M := le_ciSup (isCompact_range hg).bddAbove y
  intro x
  change f x ≤ M
  by_contra! hx
  obtain ⟨a, hMa, hax⟩ := exists_between hx
  have hM₀ : 0 ≤ M := (hg₀ x).trans (hgM x)
  have ha : 0 < a := hM₀.trans_lt hMa
  let U : Set Torus2 := {y | a < f y}
  have hU : IsOpen U := isOpen_lt continuous_const hf
  have hUfin := measure_ne_top (volume : Measure Torus2) U
  have hUpos : 0 < (volume : Measure Torus2).real U :=
    ENNReal.toReal_pos (hU.measure_pos volume ⟨x, hax⟩).ne' hUfin
  have hscaled (p : ℕ) (hp : 2 ≤ p) :
      (volume : Measure Torus2).real U ≤ (volume : Measure Torus2).real univ * (M / a) ^ p := by
    have hfp := integrable_torus_of_continuous (hf.pow p)
    have hgp := integrable_torus_of_continuous (hg.pow p)
    have hbound : (volume : Measure Torus2).real U * a ^ p ≤
        (volume : Measure Torus2).real univ * M ^ p := calc
      _ ≤ ∫ y in U, f y ^ p := by
        simpa only [smul_eq_mul] using
          setIntegral_ge_of_const_le hU.measurableSet hUfin
            (fun y hy => pow_le_pow_left₀ ha.le (le_of_lt (show a < f y from hy)) p)
            hfp.integrableOn
      _ ≤ ∫ y, f y ^ p :=
        setIntegral_le_integral hfp (Eventually.of_forall fun y => pow_nonneg (hf₀ y) p)
      _ ≤ ∫ y, g y ^ p := hpow p hp
      _ ≤ (volume : Measure Torus2).real univ * M ^ p := by
        have hupper : (∫ y, g y ^ p) ≤ ∫ _y : Torus2, M ^ p :=
          integral_mono hgp (integrable_const _) fun y => pow_le_pow_left₀ (hg₀ y) (hgM y) p
        simpa only [integral_const, smul_eq_mul] using hupper
    have hdiv := (le_div_iff₀ (pow_pos ha p)).2 hbound
    simpa only [mul_div_assoc, ← div_pow] using hdiv
  have hlimit : Tendsto (fun p : ℕ => (volume : Measure Torus2).real univ * (M / a) ^ p)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hM₀ ha.le) ((div_lt_one ha).2 hMa)).const_mul
        ((volume : Measure Torus2).real univ)
  exact (not_le_of_gt hUpos) (le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    ((eventually_ge_atTop 2).mono fun p hp => hscaled p hp))

/-- Internal pointwise supremum contraction for the large Higgs field (L7033–7035). -/
theorem higgsDetLarge_norm_le_iSup_initial (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hc : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ)) :
    ∀ t ∈ Icc 0 T, ∀ x : Torus2, ‖u t x‖ ≤ ⨆ y : Torus2, ‖u 0 y‖ := by
  have hslice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : Continuous (fun x => ‖u s x‖) :=
    ((continuous_torus_slab_of_continuousOn_lift hc).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : Torus2 =>
        ((⟨s, hs⟩ : Icc (0 : ℝ) T), x)))).norm
  intro t ht
  refine torus_le_iSup_of_integral_pow_le (hslice t ht) (hslice 0 ⟨le_rfl, hT⟩)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ?_
  intro p hp
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  simpa only [Real.rpow_natCast] using
    higgsDetLarge_integral_rpow_le_initial S hp' hA hu heq
      (continuousOn_torus_integral_norm_rpow (by positivity) hc) t ht

/-- Internal weighted integration by parts for any real exponent and a positive shift. -/
theorem integral_shifted_rpow_mul_flatLap_eq {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hf₀ : ∀ x, 0 ≤ f x)
    {r δ : ℝ} (hδ : 0 < δ) :
    (∫ x, (f x + δ) ^ r * flatLap f x) =
      ∫ x, -r * (f x + δ) ^ (r - 1) * ∑ j : Fin 2, (torusPartial j f x) ^ 2 := by
  let w (x : Torus2) := (f x + δ) ^ r
  have hpos (x : Torus2) : 0 < f x + δ := add_pos_of_nonneg_of_pos (hf₀ x) hδ
  have hw : ContDiff ℝ 1 (w ∘ torusProj) :=
    ((hf.of_le one_le_two).add contDiff_const).rpow_const_of_ne
      (fun y => (hpos (torusProj y)).ne')
  have hweight (j : Fin 2) (x : Torus2) :
      torusPartial j w x = r * (f x + δ) ^ (r - 1) * torusPartial j f x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hd := hf.differentiable (by norm_num) y
    have hdw := (hd.hasFDerivAt.add_const δ).rpow_const (p := r)
      (Or.inl ((hpos (torusProj y)).ne'))
    change HasFDerivAt (w ∘ torusProj) _ y at hdw
    rw [torusPartial_torusProj hdw.differentiableAt j, hdw.fderiv, torusPartial_torusProj hd j]
    rfl
  have hibp (j : Fin 2) :
      (∫ x, w x * torusPartial j (torusPartial j f) x) =
        ∫ x, -r * (f x + δ) ^ (r - 1) * (torusPartial j f x) ^ 2 := by
    have h := integral_torusPartial_smul_eq_neg hw (higgs_contDiff_partial hf j) j
    simp only [smul_eq_mul] at h
    calc
      _ = -(∫ x, torusPartial j w x * torusPartial j f x) := by linarith only [h]
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        rw [hweight]
        ring
  have hwc := continuous_of_continuous_comp_torusProj hw.continuous
  have hshift := (continuous_of_continuous_comp_torusProj hf.continuous).add
    (continuous_const (y := δ))
  have hleft (j : Fin 2) : Integrable (fun x => w x * torusPartial j (torusPartial j f) x) :=
    integrable_torus_of_continuous
      (hwc.mul (continuous_torusPartial (higgs_contDiff_partial hf j) j))
  have hright (j : Fin 2) :
      Integrable (fun x => -r * (f x + δ) ^ (r - 1) * (torusPartial j f x) ^ 2) :=
    integrable_torus_of_continuous ((continuous_const.mul
      (hshift.rpow_const (fun x => Or.inl (hpos x).ne'))).mul
      ((continuous_torusPartial (hf.of_le one_le_two) j).pow 2))
  change (∫ x, w x * flatLap f x) = _
  simp only [flatLap, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hleft j), integral_finsetSum _ (fun j _ => hright j)]
  exact Finset.sum_congr rfl fun j _ => hibp j

/-- Internal bound for the squared spatial derivative of the squared Higgs norm. -/
theorem sq_torusPartial_norm_sq_le_covD (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    (torusPartial j (fun y => ‖u y‖ ^ 2) x) ^ 2 ≤
      4 * ‖u x‖ ^ 2 * ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x‖ ^ 2 := by
  let v := covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x
  have hpartial : torusPartial j (fun y => ‖u y‖ ^ 2) x = 2 * inner ℝ (u x) v := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [torusPartial_inner_eq_covD_of_skew ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      S.inner_rhoStar_left A hu hu, real_inner_comm v (u x), ← two_mul]
  rw [hpartial]
  calc
    (2 * inner ℝ (u x) v) ^ 2 ≤ (2 * (‖u x‖ * ‖v‖)) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by positivity :
        0 ≤ 2 * (‖u x‖ * ‖v‖))]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ = _ := by change _ = 4 * ‖u x‖ ^ 2 * ‖v‖ ^ 2; ring

private theorem hasDerivAt_torus_integral_shifted_rpow {p T δ t : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (ht : t ∈ Ioo 0 T)
    {f : ℝ → Torus2 → ℝ} {df : Torus2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hf₀ : ∀ s x, 0 ≤ f s x) (hdf : ∀ x, HasDerivAt (fun s => f s x) (df x) t) :
    HasDerivAt (fun s => ∫ x, (f s x + δ) ^ (p / 2))
      (∫ x, p / 2 * ((f t x + δ) ^ (p / 2 - 1) * df x)) t := by
  let g (s : ℝ) (x : Torus2) := √(f s x + δ)
  have hpos (s : ℝ) (x : Torus2) : 0 < f s x + δ :=
    add_pos_of_nonneg_of_pos (hf₀ s x) hδ
  have hg : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => g q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ) :=
    (hf.add contDiffOn_const).sqrt (fun q _ => (hpos q.1 (torusProj q.2)).ne')
  have hpow (s : ℝ) (x : Torus2) : g s x ^ p = (f s x + δ) ^ (p / 2) := by
    change (√(f s x + δ)) ^ p = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hpos s x).le, show 1 / 2 * p = p / 2 by ring]
  have hrate (x : Torus2) :
      p * g t x ^ (p - 1) * deriv (fun s => g s x) t =
        p / 2 * ((f t x + δ) ^ (p / 2 - 1) * df x) := by
    have hshift := (hdf x).add_const δ
    have hroot : DifferentiableAt ℝ (fun s => g s x) t :=
      (hshift.sqrt (hpos t x).ne').differentiableAt
    have hleft := hroot.hasDerivAt.rpow_const (p := p) (Or.inr hp)
    have hright := hshift.rpow_const (p := p / 2) (Or.inl (hpos t x).ne')
    change HasDerivAt (fun s => (f s x + δ) ^ (p / 2)) _ t at hright
    simp_rw [hpow] at hleft
    rw [show p * g t x ^ (p - 1) * deriv (fun s => g s x) t =
      deriv (fun s => g s x) t * p * g t x ^ (p - 1) by ring, hleft.unique hright]
    ring
  have hd := hasDerivAt_torus_integral_rpow_of_contDiffOn hp hg ht
  simpa only [hpow, hrate] using hd

private theorem higgs_shifted_rpow_gradient_nonpos {p δ f G H : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hδ : 0 < δ) (hf : 0 ≤ f) (hG : 0 ≤ G)
    (hH : H ≤ 4 * f * G) :
    -(p / 2 - 1) * (f + δ) ^ (p / 2 - 1 - 1) * H -
      (f + δ) ^ (p / 2 - 1) * (2 * G + 2 * f ^ 2) ≤ 0 := by
  have hpos : 0 < f + δ := add_pos_of_nonneg_of_pos hf hδ
  have hw : 0 ≤ (f + δ) ^ (p / 2 - 1 - 1) := Real.rpow_nonneg hpos.le _
  have hcoeff : 0 ≤ -(p / 2 - 1) := by linarith
  have hreact : 0 ≤ (f + δ) ^ (p / 2 - 1) * (2 * f ^ 2) := by positivity
  calc
    _ ≤ -(p / 2 - 1) * (f + δ) ^ (p / 2 - 1 - 1) * (4 * f * G) -
        (f + δ) ^ (p / 2 - 1) * (2 * G) := by
      have h := mul_le_mul_of_nonneg_left hH (mul_nonneg hcoeff hw)
      rw [mul_add]
      linarith only [h, hreact]
    _ = -(2 * (f + δ) ^ (p / 2 - 1 - 1) * G * (δ + (p - 1) * f)) := by
      have hwstep : (f + δ) ^ (p / 2 - 1) = (f + δ) ^ (p / 2 - 1 - 1) * (f + δ) := by
        rw [← Real.rpow_add_one hpos.ne', show p / 2 - 1 - 1 + 1 = p / 2 - 1 by ring]
      rw [hwstep]
      ring
    _ ≤ 0 := neg_nonpos.mpr
      (mul_nonneg (mul_nonneg (by positivity) hG)
        (add_nonneg hδ.le (mul_nonneg (sub_nonneg.mpr hp) hf)))

private theorem higgs_integral_shifted_rpow_bochner_nonpos (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V} {p δ : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hδ : 0 < δ)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
    let f (x : Torus2) := ‖u x‖ ^ 2
    let g (x : Torus2) := ∑ j : Fin 2,
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x‖ ^ 2
    (∫ x, p / 2 * ((f x + δ) ^ (p / 2 - 1) *
      (flatLap f x - 2 * g x - 2 * ‖u x‖ ^ 4))) ≤ 0 := by
  intro f g
  let w (x : Torus2) := (f x + δ) ^ (p / 2 - 1)
  let H (x : Torus2) := ∑ j : Fin 2, (torusPartial j f x) ^ 2
  let K (x : Torus2) := -(p / 2 - 1) * (f x + δ) ^ (p / 2 - 1 - 1) * H x
  let R (x : Torus2) := w x * (2 * g x + 2 * f x ^ 2)
  have hf : ContDiff ℝ 2 (f ∘ torusProj) := hu.norm_sq ℝ
  have hfc := continuous_of_continuous_comp_torusProj hf.continuous
  have hweight (r : ℝ) : Continuous (fun x => (f x + δ) ^ r) :=
    (hfc.add continuous_const).rpow_const (fun x =>
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖u x‖) hδ).ne')
  have hH : Continuous H := by
    simp only [H, Fin.sum_univ_two]
    exact ((continuous_torusPartial (hf.of_le one_le_two) 0).pow 2).add
      ((continuous_torusPartial (hf.of_le one_le_two) 1).pow 2)
  have hK : Integrable K := integrable_torus_of_continuous
    ((continuous_const.mul (hweight _)).mul hH)
  have hR : Integrable R := integrable_torus_of_continuous
    ((hweight _).mul ((continuous_const.mul (continuous_covD_ρStar_norm_sq_sum S hA hu)).add
      (continuous_const.mul (hfc.pow 2))))
  have hL : Integrable (fun x => w x * flatLap f x) :=
    integrable_torus_of_continuous ((hweight _).mul (higgs_continuous_flatLap hf))
  have hbound (x : Torus2) : H x ≤ 4 * f x * g x := by
    change (∑ j : Fin 2, (torusPartial j f x) ^ 2) ≤ 4 * f x * g x
    simp only [g, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sq_torusPartial_norm_sq_le_covD S
      (hu.of_le one_le_two) j x
  have hsign (x : Torus2) : K x - R x ≤ 0 :=
    higgs_shifted_rpow_gradient_nonpos hp hp₂ hδ (sq_nonneg ‖u x‖)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hbound x)
  calc
    _ = p / 2 * (∫ x, w x * flatLap f x - R x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [R, f, w]; ring
    _ = p / 2 * (∫ x, K x - R x) := by
      have hibp : (∫ x, w x * flatLap f x) = ∫ x, K x :=
        integral_shifted_rpow_mul_flatLap_eq hf (fun x => sq_nonneg ‖u x‖) hδ
      rw [integral_sub hL hR, integral_sub hK hR, hibp]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (integral_nonpos hsign)

/-- Internal `L^p` contraction for every finite `p ≥ 1`, for a solution whose lift is continuous
on `[0, T] × 𝕋²`, used in the proof of `lemma:shiggsdet-L-infty` (L7033–7035). For `p ≥ 2` it
follows from `higgsDetLarge_integral_rpow_le_initial`; for `1 ≤ p < 2` the regularised functional
`∫ (‖u‖² + ε²) ^ (p / 2)` is non-increasing, since by the pointwise bound
`|∂ⱼ‖u‖²|² ≤ 4 ‖u‖² ‖covD j u‖²` the gradient coefficient becomes
`(‖u‖² + ε²) ^ (p / 2 - 2) * (ε² + (p - 1) ‖u‖²) ≥ 0`, and then `ε → 0`. -/
theorem higgsDetLarge_integral_rpow_le_initial_of_one_le (S : YMHSetting n 𝔤 V) {p T : ℝ}
    (hp : 1 ≤ p) {A : ℝ → Torus2 → OneFormVal 𝔤} {d : ℝ → Torus2 → 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : Torus2, HasDerivAt (fun s => u s x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t) (u t) x
        + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t)
    (hc : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ)) :
    ∀ t ∈ Icc 0 T, ∫ x, ‖u t x‖ ^ p ≤ ∫ x, ‖u 0 x‖ ^ p := by
  by_cases hp₂ : 2 ≤ p
  · exact higgsDetLarge_integral_rpow_le_initial S hp₂ hA hu heq
      (continuousOn_torus_integral_norm_rpow (by linarith) hc)
  have huc := continuous_torus_slab_of_continuousOn_lift hc
  let F (ε s : ℝ) := ∫ x, (‖u s x‖ ^ 2 + ε ^ 2) ^ (p / 2)
  have hanti (ε : ℝ) (hε : 0 < ε) : AntitoneOn (F ε) (Icc 0 T) := by
    have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
    apply antitoneOn_Icc_of_hasDerivAt_nonpos
    · exact continuousOn_torus_integral
        ((huc.norm.pow 2 |>.add continuous_const).rpow_const (fun _ => Or.inr (by linarith)))
    intro s hs
    have hAs : ContDiff ℝ 1 (A s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hA.of_le (by simp)) hs
    have hus : ContDiff ℝ 2 (u s ∘ torusProj) :=
      contDiff_torus_slice_of_contDiffOn_lift (hu.of_le (by simp)) hs
    exact ⟨_, hasDerivAt_torus_integral_shifted_rpow hp hδ hs
      ((hu.of_le (m := 1) (by simp)).norm_sq ℝ) (fun _ _ => sq_nonneg _)
      (fun x => higgsDetLarge_hasDerivAt_norm_sq S hAs hus x (heq s hs x)),
      higgs_integral_shifted_rpow_bochner_nonpos S hp (le_of_lt (lt_of_not_ge hp₂)) hδ hAs hus⟩
  have hparam (s : ℝ) (hs : s ∈ Icc 0 T) : Continuous (fun ε => F ε s) := by
    have hslice : Continuous (u s) :=
      huc.comp (continuous_const.prodMk continuous_id : Continuous (fun x : Torus2 =>
        ((⟨s, hs⟩ : Icc (0 : ℝ) T), x)))
    have hcont : Continuous (fun q : ℝ × Torus2 => (‖u s q.2‖ ^ 2 + q.1 ^ 2) ^ (p / 2)) :=
      (((hslice.comp continuous_snd).norm.pow 2).add (continuous_fst.pow 2)).rpow_const
        (fun _ => Or.inr (by linarith))
    simpa only [F, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hcont isCompact_univ
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : F 0 t ≤ F 0 0 :=
    le_of_tendsto_of_tendsto ((hparam t ht).continuousAt (x := 0)).continuousWithinAt
      ((hparam 0 h0).continuousAt (x := 0)).continuousWithinAt (by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
        exact hanti ε hε h0 ht ht.1)
  simpa only [F, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    higgs_sq_rpow (norm_nonneg _), show 2 * (p / 2) = p by ring] using hle

end YangMillsGlobal

end
