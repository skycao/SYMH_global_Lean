/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Frozen.Heat.CovLap
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# The curvature energy identity for smooth Yang–Mills flows

For a smooth Yang–Mills flow `B` on `[a, b] × 𝕋²`,
‖F_{B(b)}‖²_{L²} + 2 ∫_a^b ‖∇_B^* F_B‖²_{L²} ds = ‖F_{B(a)}‖²_{L²},
with the two-form norm `twoFormNorm` (L2606), for which |F_B| = |F_{B,01}| in two dimensions,
and the one-form norm of ∇_B^* F_B (L2601). This is the smooth-flow energy identity used in
`Yang-Mills_Global.tex` L1965–1998 (`main:def-time-scales`).

The `L²` energy has the normalization of the frozen `covEnergy`: `eLpNorm` of
`twoFormNorm ∘ F` with respect to `volume` on `Torus2`.

Internal lemmas only; no source-facing statement is proved here.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def energyId_lift {E : Type*} (f : ℝ → Torus2 → E)
    (q : ℝ × (Fin 2 → ℝ)) : E :=
  f q.1 (torusProj q.2)

private theorem energyId_continuous_slab {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (energyId_lift f) (I ×ˢ univ)) :
    Continuous (fun q : I × Torus2 => f q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun q => ⟨q.1.property, mem_univ _⟩)

private theorem energyId_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (energyId_lift f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem energyId_partial_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (energyId_lift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (energyId_lift (fun t => torusPartial j (f t))) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ (energyId_lift f) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (energyId_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [show energyId_lift (fun s => torusPartial j (f s)) (t, y) =
    torusPartial j (f t) (torusProj y) from rfl, torusPartial_torusProj hs, hsp.fderiv]
  rfl

private theorem energyId_comp_lift {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → Torus2 → E} {m : ℕ∞ω} {I : Set ℝ}
    (hf : ContDiffOn ℝ m (energyId_lift f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (energyId_lift (fun t x => L (f t x))) (I ×ˢ univ) :=
  L.contDiff.comp_contDiffOn hf

private theorem energyId_bracket_lift (S : YMHSetting n 𝔤 V) {f g : ℝ → Torus2 → 𝔤}
    {m : ℕ∞ω} {I : Set ℝ}
    (hf : ContDiffOn ℝ m (energyId_lift f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ m (energyId_lift g) (I ×ˢ univ)) :
    ContDiffOn ℝ m (energyId_lift (fun t x => S.bracket (f t x) (g t x))) (I ×ˢ univ) :=
  (energyId_comp_lift S.bracket.toContinuousBilinearMap hf).clm_apply hg

private theorem energyId_curvature_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (energyId_lift B) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (energyId_lift (fun t x => curvature S (B t) x 0 1))
      (Icc a b ×ˢ univ) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hcomp (j : Fin 2) := energyId_comp_lift (p j) hB
  exact ((energyId_partial_lift hab (hcomp 1) 0).sub
    (energyId_partial_lift hab (hcomp 0) 1)).add
    (energyId_bracket_lift S ((hcomp 0).of_le (by simp)) ((hcomp 1).of_le (by simp)))

private theorem energyId_covD_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (energyId_lift B) (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ (m + 1) (energyId_lift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (energyId_lift (fun t x => covD S.bracket (B t) j (f t) x))
      (Icc a b ×ˢ univ) := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  exact (energyId_partial_lift hab hf j).add
    (energyId_bracket_lift S (energyId_comp_lift p hB)
      (hf.of_le (by simp)))

private theorem energyId_integrable {f : Torus2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem energyId_continuous_integral {I : Set ℝ} [LocallyCompactSpace I]
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun q : I × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (t : I) x => f t x) hf isCompact_univ

private theorem energyId_integral_derivative {I : Set ℝ} [CompactSpace I]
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
    (energyId_integrable (hcont f hf t htI)) (hcont df hdf t htI).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Filter.Eventually.of_forall fun x s hs => hd s hs x)).2

/-- In two dimensions the two-form norm (L2606) of the curvature is |F_{01}|. -/
theorem twoFormNorm_curvature_eq_norm (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) : twoFormNorm (curvature S A x) = ‖curvature S A x 0 1‖ := by
  unfold twoFormNorm
  simp only [Fin.sum_univ_two, curvature_self, norm_zero, curvature_swap S A x 0 1, norm_neg]
  rw [show (1 / 2 : ℝ) * (0 ^ 2 + ‖curvature S A x 0 1‖ ^ 2 +
      (‖curvature S A x 0 1‖ ^ 2 + 0 ^ 2)) = ‖curvature S A x 0 1‖ ^ 2 by ring]
  exact Real.sqrt_sq (norm_nonneg _)

/-- The one-form norm (L2601) of ∇_A^* F_A in terms of ∇_{A,j} F_{A,01}. -/
theorem norm_covDivCurvature_sq (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    ‖covDivCurvature S A x‖ ^ 2 =
      ‖covD S.bracket A 0 (fun y => curvature S A y 0 1) x‖ ^ 2 +
        ‖covD S.bracket A 1 (fun y => curvature S A y 0 1) x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, covDivCurvature_apply_zero,
    covDivCurvature_apply_one, norm_neg, add_comm]

/-- On a compact slab `[a, b] × 𝕋²` of a smooth Yang–Mills flow, the squared curvature and the
squared dissipation density are jointly continuous. -/
theorem IsYMFlowOn.continuous_energy_densities (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B) :
    Continuous (fun q : Icc a b × Torus2 => ‖curvature S (B q.1) q.2 0 1‖ ^ 2) ∧
      Continuous (fun q : Icc a b × Torus2 => ‖covDivCurvature S (B q.1) q.2‖ ^ 2) := by
  have hB0 : ContDiffOn ℝ 0 (energyId_lift B) (Icc a b ×ˢ univ) := hB.1.of_le (by simp)
  have hf : ContDiffOn ℝ (0 + 1) (energyId_lift (fun t x => curvature S (B t) x 0 1))
      (Icc a b ×ˢ univ) :=
    energyId_curvature_lift S hab (hB.1.of_le (by simp))
  have hg (j : Fin 2) := energyId_covD_lift S hab hB0 hf j
  have hcf := energyId_continuous_slab hf.continuousOn
  have hcg (j : Fin 2) := energyId_continuous_slab (hg j).continuousOn
  refine ⟨hcf.norm.pow 2, ?_⟩
  simp_rw [norm_covDivCurvature_sq]
  exact ((hcg 0).norm.pow 2).add ((hcg 1).norm.pow 2)

/-- **Energy identity** for a smooth Yang–Mills flow on `[a, b] × 𝕋²` (real form):
‖F_{B(b)}‖² + 2 ∫_a^b ‖∇_B^* F_B‖² = ‖F_{B(a)}‖², with |F| = |F_{01}| in two dimensions. -/
theorem IsYMFlowOn.curvature_energy_identity (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B) :
    (∫ x, ‖curvature S (B b) x 0 1‖ ^ 2) +
        2 * ∫ s in a..b, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2 =
      ∫ x, ‖curvature S (B a) x 0 1‖ ^ 2 := by
  rcases hab.lt_or_eq with hab | rfl
  swap
  · simp
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  let g (j : Fin 2) (t : ℝ) (x : Torus2) := covD S.bracket (B t) j (f t) x
  let g' (j : Fin 2) (t : ℝ) (x : Torus2) := covD S.bracket (B t) j (g j t) x
  let density (t : ℝ) (x : Torus2) := ‖f t x‖ ^ 2
  let rate (t : ℝ) (x : Torus2) :=
    2 * (inner ℝ (f t x) (g' 0 t x) + inner ℝ (f t x) (g' 1 t x))
  let diss (t : ℝ) (x : Torus2) := ‖covDivCurvature S (B t) x‖ ^ 2
  let E (t : ℝ) := ∫ x, density t x
  let E' (t : ℝ) := ∫ x, rate t x
  let h (t : ℝ) := ∫ x, diss t x
  have hB₁ : ContDiffOn ℝ 1 (energyId_lift B) (I ×ˢ univ) := hB.1.of_le (by simp)
  have hf : ContDiffOn ℝ (1 + 1) (energyId_lift f) (I ×ˢ univ) :=
    energyId_curvature_lift S hab (hB.1.of_le (by simp))
  have hg (j : Fin 2) : ContDiffOn ℝ 1 (energyId_lift (g j)) (I ×ˢ univ) :=
    energyId_covD_lift S hab (hB.1.of_le (by simp)) hf j
  have hg' (j : Fin 2) : ContDiffOn ℝ 0 (energyId_lift (g' j)) (I ×ˢ univ) :=
    energyId_covD_lift S hab (m := 0) (hB.1.of_le (by simp)) (by simpa using hg j) j
  have hcf := energyId_continuous_slab hf.continuousOn
  have hcg' (j : Fin 2) := energyId_continuous_slab (hg' j).continuousOn
  have hcd : Continuous (fun q : I × Torus2 => density q.1 q.2) := hcf.norm.pow 2
  have hcr : Continuous (fun q : I × Torus2 => rate q.1 q.2) :=
    continuous_const.mul ((hcf.inner (hcg' 0)).add (hcf.inner (hcg' 1)))
  -- Pointwise time derivative of |F_{01}|², from ∂_t F_{01} = Δ_B F_{01}.
  have hpoint (t : ℝ) (ht : t ∈ interior I) (x : Torus2) :
      HasDerivAt (fun s => density s x) (rate t x) t := by
    have hd := (hB.hasDerivAt_curvature ht x).norm_sq
    have hlap : covLap S.bracket (B t) (fun y => curvature S (B t) y 0 1) x =
        g' 0 t x + g' 1 t x := by
      unfold covLap
      exact Fin.sum_univ_two _
    rw [hlap, inner_add_right] at hd
    exact hd
  have hEDeriv (t : ℝ) (ht : t ∈ interior I) : HasDerivAt E (E' t) t :=
    energyId_integral_derivative hcd hcr hpoint ht
  -- Integration by parts: ∫ ⟨F, Δ_B F⟩ = -Σ_j ∫ |∇_{B,j} F|² = -∫ |∇_B^* F|².
  have hE' (t : ℝ) (ht : t ∈ I) : E' t = -2 * h t := by
    have hBt := energyId_slice hB₁ ht
    have hft : ContDiff ℝ 1 (f t ∘ torusProj) := (energyId_slice hf ht).one_of_succ
    have hgt (j : Fin 2) : ContDiff ℝ 1 (g j t ∘ torusProj) := energyId_slice (hg j) ht
    have hcft := continuous_of_continuous_comp_torusProj hft.continuous
    have hcgt (j : Fin 2) := continuous_of_continuous_comp_torusProj (hgt j).continuous
    have hcg't (j : Fin 2) : Continuous (g' j t) := continuous_covD_bracket S hBt (hgt j) j
    have hibp (j : Fin 2) :
        ∫ x, inner ℝ (f t x) (g' j t x) = -∫ x, ‖g j t x‖ ^ 2 := by
      have hby := integral_inner_covD_eq_neg S hBt (hgt j) hft j
      have h1 : (∫ x, inner ℝ (f t x) (g' j t x)) =
          ∫ x, inner ℝ (covD S.bracket (B t) j (g j t) x) (f t x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
      have h2 : (∫ x, inner ℝ (g j t x) (covD S.bracket (B t) j (f t) x)) =
          ∫ x, ‖g j t x‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
      rw [h1, hby, h2]
    have hi (j : Fin 2) : Integrable (fun x => inner ℝ (f t x) (g' j t x)) volume :=
      energyId_integrable (hcft.inner (hcg't j))
    have hn (j : Fin 2) : Integrable (fun x => ‖g j t x‖ ^ 2) volume :=
      energyId_integrable ((hcgt j).norm.pow 2)
    have hdiss (x : Torus2) : diss t x = ‖g 0 t x‖ ^ 2 + ‖g 1 t x‖ ^ 2 :=
      norm_covDivCurvature_sq S (B t) x
    change (∫ x, 2 * (inner ℝ (f t x) (g' 0 t x) + inner ℝ (f t x) (g' 1 t x))) =
      -2 * ∫ x, diss t x
    simp_rw [hdiss]
    rw [integral_const_mul, integral_add (hi 0) (hi 1), hibp 0, hibp 1,
      integral_add (hn 0) (hn 1)]
    ring
  have hcE : ContinuousOn E (Icc a b) := energyId_continuous_integral hcd
  have hcE' : ContinuousOn E' (Icc a b) := energyId_continuous_integral hcr
  have hint : IntervalIntegrable E' volume a b :=
    (hcE'.mono (uIcc_of_le hab.le).subset).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcE
    (fun t ht => hEDeriv t (by simpa only [I, interior_Icc] using ht)) hint
  have hcongr : (∫ s in a..b, E' s) = ∫ s in a..b, -2 * h s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab.le] at hs
    exact hE' s hs
  rw [hcongr, intervalIntegral.integral_const_mul] at hftc
  change E b + 2 * (∫ s in a..b, h s) = E a
  linarith only [hftc]

private theorem energyId_lintegral_sq {E : Type*} [NormedAddCommGroup E] {u : Torus2 → E}
    (hu : Continuous (fun x => ‖u x‖ ^ 2)) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (energyId_integrable hu)
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  congr 1
  funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The squared `L²` curvature energy of the frozen `covEnergy`, as a real integral of |F_{01}|². -/
theorem eLpNorm_twoFormNorm_curvature_sq (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    (hA : Continuous (fun x => ‖curvature S A x 0 1‖ ^ 2)) :
    eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, ‖curvature S A x 0 1‖ ^ 2) := by
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Torus2))
    (f := fun x => twoFormNorm (curvature S A x)) (p := 2) two_ne_zero
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hp
  have hc : Continuous (fun x => twoFormNorm (curvature S A x)) := by
    simp_rw [twoFormNorm_curvature_eq_norm]
    convert Real.continuous_sqrt.comp hA using 1
    funext x
    simp [Function.comp_apply]
  rw [hp hc.aestronglyMeasurable]
  simp_rw [twoFormNorm_curvature_eq_norm]
  simp only [enorm_norm]
  exact energyId_lintegral_sq (u := fun x => curvature S A x 0 1) hA

/-- **Energy identity** for the smooth Yang–Mills flow from `A`, in the normalization of the frozen
`covEnergy`/`timeScale2`: for `0 ≤ t`,
‖F_{B(t)}‖²_{L²} + 2 ∫_0^t ‖∇_B^* F_B‖²_{L²_{s,x}} = ‖F_A‖²_{L²}. -/
theorem IsSmoothYMFlowFrom.energy_identity (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x => twoFormNorm (curvature S (B t) x)) 2 volume ^ 2 +
        2 * ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 =
      eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 := by
  rw [← hB.2]
  rcases ht.lt_or_eq with ht | rfl
  swap
  · rw [Icc_self, Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure,
      mul_zero, add_zero]
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  have hBI : IsYMFlowOn S (Icc 0 t) B :=
    ⟨hB.1.1.mono (prod_mono hsub Subset.rfl), fun s hs => hB.1.2 s (interior_mono hsub hs)⟩
  obtain ⟨hcf, hcd⟩ := IsYMFlowOn.continuous_energy_densities S ht hBI
  let : CompactSpace (Icc (0 : ℝ) t) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hslice (u : ℝ → Torus2 → ℝ)
      (hu : Continuous (fun q : Icc (0 : ℝ) t × Torus2 => u q.1 q.2))
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : Continuous (u s) :=
    hu.comp (continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) t)) |>.prodMk continuous_id)
  have hh : ContinuousOn (fun s => ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) (Icc (0 : ℝ) t) :=
    energyId_continuous_integral hcd
  have hinner : ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 =
      ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact energyId_lintegral_sq (hslice (fun s x => ‖covDivCurvature S (B s) x‖ ^ 2) hcd s hs)
  have hhi : IntegrableOn (fun s => ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) (Icc (0 : ℝ) t)
      volume := hh.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) t)]
      (fun s => ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) :=
    Filter.Eventually.of_forall fun s => integral_nonneg fun x => sq_nonneg _
  have hlint : ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hhi hnn]
  have hid := IsYMFlowOn.curvature_energy_identity S ht.le hBI
  have hE0 := eLpNorm_twoFormNorm_curvature_sq S (A := B 0)
    (hslice (fun s x => ‖curvature S (B s) x 0 1‖ ^ 2) hcf 0 ⟨le_rfl, ht.le⟩)
  have hEt := eLpNorm_twoFormNorm_curvature_sq S (A := B t)
    (hslice (fun s x => ‖curvature S (B s) x 0 1‖ ^ 2) hcf t ⟨ht.le, le_rfl⟩)
  have hEt0 : 0 ≤ ∫ x, ‖curvature S (B t) x 0 1‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hh0 : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.le fun s _ => integral_nonneg fun x => sq_nonneg _
  calc
    _ = ENNReal.ofReal (∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) +
          2 * ENNReal.ofReal (∫ s in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) := by
      rw [hEt, hinner, hlint]
    _ = ENNReal.ofReal ((∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..t, ∫ x, ‖covDivCurvature S (B s) x‖ ^ 2) := by
      rw [ENNReal.ofReal_add hEt0 (mul_nonneg zero_le_two hh0),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (∫ x, ‖curvature S (B 0) x 0 1‖ ^ 2) := by rw [hid]
    _ = _ := hE0.symm

end YangMillsGlobal

end
