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

private theorem higgs_hasDerivAt_integral_rpow {a b q : ℝ} (hq : 1 ≤ q)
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

private theorem higgs_integral_weight_mul_flatLap_nonpos {f : Torus2 → ℝ}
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
  have hderiv := higgs_hasDerivAt_integral_rpow (q := p / 2) (by linarith) hf ht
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
  have hsign := higgs_integral_weight_mul_flatLap_nonpos hft (fun x => sq_nonneg ‖u t x‖)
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

end YangMillsGlobal

end
