/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.BackwardCurvatureKernelEquation
import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Weighted source-derivative energy of curvature-coupled heat kernel rows -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev rowLift {F : Type*} (u : ℝ → Torus2 → F)
    (q : ℝ × (Fin 2 → ℝ)) :=
  u q.1 (torusProj q.2)

private theorem continuousOn_rowIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc a b => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc a b) x => f t x)
    hf isCompact_univ

private theorem hasDerivAt_rowIntegral {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : Icc a b × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, Ioo_subset_Icc_self hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem continuous_rowFlatLap {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 (rowLift f) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => flatLap (f q.1) q.2) := by
  unfold flatLap
  refine continuous_finsetSum _ (fun j _ => ?_)
  have h₁ := contDiffOn_torusPartial_lift (f := f) hab (m := 1)
    (by simpa only [one_add_one_eq_two] using hf) j
  have h₂ := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (f r)) hab (m := 0)
    (by simpa only [zero_add] using h₁) j
  exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (f r)))
    h₂.continuousOn

private theorem integral_flatLap_mul_comm {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) :
    (∫ x, flatLap f x * g x) = ∫ x, f x * flatLap g x := by
  have hpart {u : Torus2 → ℝ} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
    rw [show (torusPartial j u ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
      funext fun x => torusPartial_torusProj (hu.differentiable (by simp) x) j]
    exact h
  have hleft (j : Fin 2) : Integrable (fun x => torusPartial j (torusPartial j f) x * g x)
      volume := ((continuous_torusPartial (hpart hf j) j).mul
        (continuous_of_continuous_comp_torusProj hg.continuous))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hright (j : Fin 2) : Integrable (fun x => f x * torusPartial j (torusPartial j g) x)
      volume := ((continuous_of_continuous_comp_torusProj hf.continuous).mul
        (continuous_torusPartial (hpart hg j) j))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [flatLap, Fin.sum_univ_two, add_mul, mul_add]
  rw [integral_add (hleft 0) (hleft 1), integral_add (hright 0) (hright 1)]
  exact congrArg₂ (· + ·)
    (by simpa only [Real.inner_apply] using integral_inner_torusPartial_torusPartial_eq hf hg 0)
    (by simpa only [Real.inner_apply] using integral_inner_torusPartial_torusPartial_eq hf hg 1)

private theorem continuous_rowCovD (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (rowLift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (rowLift u) (Icc a b ×ˢ univ)) (j : Fin 2) :
    Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2) := by
  have hBproj : Continuous (fun q : Icc a b × Torus2 => B q.1 q.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp
      (continuous_torusLift_slab (f := B) hB.continuousOn)
  have hAct := act.toContinuousBilinearMap.continuous.comp hBproj
  have hPart := contDiffOn_torusPartial_lift (f := u) hab (m := 0)
    (by simpa only [zero_add] using hu) j
  exact (continuous_torusLift_slab (f := fun r => torusPartial j (u r)) hPart.continuousOn).add
    (hAct.clm_apply (continuous_torusLift_slab (f := u) hu.continuousOn))

private theorem rowFlatLap_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => f y + g y) x = flatLap f x + flatLap g x := by
  have hpart {u : Torus2 → ℝ} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (torusPartial j u ∘ torusProj) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
    rw [show (torusPartial j u ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
      funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j]
    exact h.differentiable (by simp)
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show torusPartial j (fun y => f y + g y) =
    fun y => torusPartial j f y + torusPartial j g y from
      funext fun y => torusPartial_add_lift (hf.differentiable (by simp))
        (hg.differentiable (by simp)) j y]
  exact torusPartial_add_lift (hpart hf j) (hpart hg j) j x

private theorem hasDerivAt_oneForm_norm_sq_of_potential
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → OneFormVal E} {r : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u r ∘ torusProj))
    (x : Torus2) {v : OneFormVal E}
    (hd : HasDerivAt (fun t => u t x) (covLapOneForm act A (u r) x + v) r) :
    HasDerivAt (fun t => ‖u t x‖ ^ 2)
      (flatLap (fun y => ‖u r y‖ ^ 2) x + 2 * inner ℝ (u r x) v -
        2 * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD act A j (fun y => u r y i) x‖ ^ 2) r := by
  let U (i : Fin 2) (t : ℝ) (y : Torus2) := u t y i
  let F (i : Fin 2) (y : Torus2) := ‖U i r y‖ ^ 2
  let G (i : Fin 2) := ∑ j : Fin 2, ‖covD act A j (U i r) x‖ ^ 2
  have hUi (i : Fin 2) : ContDiff ℝ 2 (U i r ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hu
  have hF (i : Fin 2) : ContDiff ℝ 2 (F i ∘ torusProj) := by
    change ContDiff ℝ 2 (fun y : Fin 2 → ℝ => ‖U i r (torusProj y)‖ ^ 2)
    simpa only [Function.comp_apply, real_inner_self_eq_norm_sq] using
      (hUi i).inner ℝ (hUi i)
  have hcomp (i : Fin 2) : HasDerivAt (fun t => ‖U i t x‖ ^ 2)
      (flatLap (F i) x + 2 * inner ℝ (U i r x) (v i) - 2 * G i) r := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
    have hP := P.hasFDerivAt.comp_hasDerivAt r hd
    rw [map_add] at hP
    change HasDerivAt (fun t => U i t x) (covLap act A (U i r) x + v i) r at hP
    simpa only [F, G, add_sub_cancel_left] using
      hasDerivAt_norm_sq_covHeat_of_skew act hskew hA (hUi i) x hP
  have hsplit (t : ℝ) (y : Torus2) : ‖u t y‖ ^ 2 =
      ‖U 0 t y‖ ^ 2 + ‖U 1 t y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [show (fun t => ‖u t x‖ ^ 2) = fun t => ‖U 0 t x‖ ^ 2 + ‖U 1 t x‖ ^ 2 from
    funext (fun t => hsplit t x),
    show (fun y => ‖u r y‖ ^ 2) = fun y => F 0 y + F 1 y from funext (hsplit r),
    rowFlatLap_add (hF 0) (hF 1)]
  convert (hcomp 0).add (hcomp 1) using 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, G, U]
  ring

private theorem hasDerivAt_slabPrimitive {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ v in a..t, f v) (f r) r := by
  let F : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let g := IccExtend hab F
  have hgc : Continuous g := F.continuous.Icc_extend'
  have hg (v : ℝ) (hv : v ∈ Icc a b) : g v = f v := by
    rw [show g = IccExtend hab F from rfl, IccExtend_of_mem _ _ hv]
    rfl
  have hpre := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a r)
    hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  rw [hg r (Ioo_subset_Icc_self hr)] at hpre
  refine hpre.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1.le] at hv
  exact (hg v ⟨hv.1, hv.2.trans ht.2.le⟩).symm

private theorem rowEnergy_integratingFactor {a b : ℝ} (hab : a < b)
    {E G J α : ℝ → ℝ} (hE : ContinuousOn E (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hα : ContinuousOn α (Icc a b))
    (hGn : ∀ r ∈ Icc a b, 0 ≤ G r) (hαn : ∀ r ∈ Icc a b, 0 ≤ α r)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt E (2 * J r - 2 * G r) r)
    (hJ : ∀ r ∈ Ioo a b, J r ≤ α r * E r) :
    E b + 2 * (∫ r in a..b, G r) ≤ Real.exp (2 * ∫ r in a..b, α r) * E a := by
  let P (r : ℝ) := E r + 2 * ∫ v in a..r, G v
  let M (r : ℝ) := Real.exp (-(2 * ∫ v in a..r, α v))
  have hPrimitive (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
      ContinuousOn (fun t => ∫ v in a..t, f v) (Icc a b) := by
    have hI : IntegrableOn f (uIcc a b) volume := by
      rw [uIcc_of_le hab.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
        (hf.intervalIntegrable_of_Icc hab.le)
    simpa only [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hI
  have hPc : ContinuousOn P (Icc a b) :=
    hE.add ((hPrimitive G hG).const_mul 2)
  have hMc : ContinuousOn M (Icc a b) :=
    Real.continuous_exp.comp_continuousOn ((hPrimitive α hα).const_mul 2).neg
  have hProd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun v => M v * P v) (M r * (2 * J r - 2 * α r * P r)) r := by
    have hPd : HasDerivAt P ((2 * J r - 2 * G r) + 2 * G r) r :=
      (hd r hr).add ((hasDerivAt_slabPrimitive hab.le hG hr).const_mul 2)
    have hMd : HasDerivAt M (M r * -(2 * α r)) r :=
      (((hasDerivAt_slabPrimitive hab.le hα hr).const_mul 2).neg).exp
    convert hMd.mul hPd using 1
    ring
  have hAnti : AntitoneOn (fun r => M r * P r) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hMc.mul hPc)
    · intro r hr
      rw [interior_Icc] at hr
      exact (hProd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      change deriv (fun v => M v * P v) r ≤ 0
      rw [(hProd r hr).deriv]
      have hGi : 0 ≤ ∫ v in a..r, G v :=
        intervalIntegral.integral_nonneg hr.1.le (fun v hv =>
          hGn v (Icc_subset_Icc_right hr.2.le hv))
      have heP : E r ≤ P r := by dsimp [P]; linarith
      have hJp := (hJ r hr).trans
        (mul_le_mul_of_nonneg_left heP (hαn r (Ioo_subset_Icc_self hr)))
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hb := hAnti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have ha : M a * P a = E a := by simp [M, P]
  change M b * P b ≤ M a * P a at hb
  rw [ha] at hb
  calc
    E b + 2 * (∫ r in a..b, G r) = P b := rfl
    _ = Real.exp (2 * ∫ r in a..b, α r) * (M b * P b) := by
      rw [← mul_assoc, show M b = Real.exp (-(2 * ∫ r in a..b, α r)) from rfl,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)

/-- Weighted energy and first covariant derivative dissipation for a one-form
solution with an endomorphism potential. The exponential uses the actual
spatial supremum of that potential's operator norm. -/
theorem integral_weighted_oneForm_norm_sq_add_covD_sq_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hu : IsClassicalSolOn (fun r f y => covLapOneForm act (B r) f y + R r y (f y)) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) :
    (∫ y, K b y * ‖u b y‖ ^ 2) +
      2 * (∫ r in a..b, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      Real.exp (2 * ∫ r in a..b, ⨆ z : Torus2, ‖R r z‖) * (∫ y, K a y * ‖u a y‖ ^ 2) := by
  let I := Icc a b
  let Q (r : ℝ) (y : Torus2) := ‖u r y‖ ^ 2
  let U (i : Fin 2) (r : ℝ) (y : Torus2) := u r y i
  let G (r : ℝ) (y : Torus2) := ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (U i r) y‖ ^ 2
  let F (r : ℝ) (y : Torus2) := K r y * Q r y
  let P (r : ℝ) (y : Torus2) := K r y * inner ℝ (u r y) (R r y (u r y))
  let D₀ (r : ℝ) (y : Torus2) :=
    -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y - 2 * (K r y * G r y)
  let D (r : ℝ) (y : Torus2) := D₀ r y + 2 * P r y
  let α (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let Rmap : C(I × Torus2, OneFormVal E →L[ℝ] OneFormVal E) := ⟨_, hR⟩
  have hαEq (r : ℝ) (hr : r ∈ I) : α r = ‖Rmap.curry ⟨r, hr⟩‖ :=
    (ContinuousMap.norm_eq_iSup_norm (Rmap.curry ⟨r, hr⟩)).symm
  have hαc : ContinuousOn α I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : I => α r)
    rw [show (fun r : I => α r) = fun r : I => ‖Rmap.curry r‖ from
      funext (fun r => hαEq r r.property)]
    exact Rmap.curry.continuous.norm
  have hu₂ : ContDiffOn ℝ 2 (rowLift u) (I ×ˢ univ) := hu.1.of_le (by simp)
  have huC : Continuous (fun q : I × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hQ : ContDiffOn ℝ 2 (rowLift Q) (I ×ˢ univ) := by
    simpa only [rowLift, Q, real_inner_self_eq_norm_sq] using hu₂.inner ℝ hu₂
  have hQc : Continuous (fun q : I × Torus2 => Q q.1 q.2) :=
    continuous_torusLift_slab (f := Q) hQ.continuousOn
  have hKc : Continuous (fun q : I × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hPc : Continuous (fun q : I × Torus2 => P q.1 q.2) :=
    hKc.mul (huC.inner (hR.clm_apply huC))
  have hU₁ (i : Fin 2) : ContDiffOn ℝ 1 (rowLift (U i)) (I ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn
      (hu₂.of_le one_le_two)
  have hGc : Continuous (fun q : I × Torus2 => G q.1 q.2) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => (continuous_rowCovD act hab hB (hU₁ i) j).norm.pow 2))
  have hLK := continuous_rowFlatLap hab (f := K) hK
  have hLQ := continuous_rowFlatLap hab (f := Q) hQ
  have hD₀ : Continuous (fun q : I × Torus2 => D₀ q.1 q.2) :=
    ((hLK.mul hQc).neg.add (hKc.mul hLQ)).sub ((hKc.mul hGc).const_mul 2)
  have hD : Continuous (fun q : I × Torus2 => D q.1 q.2) := hD₀.add (hPc.const_mul 2)
  have hPoint (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun p => F p y) (D r y) r := by
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    have hA := contDiff_torusLift_slice hB hrI
    have hU := contDiff_torusLift_slice hu₂ hrI
    have huD := hu.2 r (by rwa [interior_Icc]) y
    have hQD := hasDerivAt_oneForm_norm_sq_of_potential act hskew hA hU y huD
    have hD' := (hKb r hr y).mul hQD
    simp only [F, D, D₀, Q, G, U, P] at hD' ⊢
    convert hD' using 1
    ring
  have hSlice (H : ℝ → Torus2 → ℝ) (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (r : ℝ) (hr : r ∈ I) : Continuous (H r) := hh.comp
    (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
  have hCancel (r : ℝ) (hr : r ∈ I) :
      (∫ y, D r y) = 2 * (∫ y, P r y) - 2 * ∫ y, K r y * G r y := by
    have h₁ : Integrable (fun y => flatLap (K r) y * Q r y) volume :=
      ((hSlice (fun v => flatLap (K v)) hLK r hr).mul (hSlice Q hQc r hr))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun y => K r y * flatLap (Q r) y) volume :=
      ((hSlice K hKc r hr).mul (hSlice (fun v => flatLap (Q v)) hLQ r hr))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₃ : Integrable (fun y => K r y * G r y) volume :=
      (hSlice (fun v y => K v y * G v y) (hKc.mul hGc) r hr)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hNeg : Integrable (fun y => -(flatLap (K r) y * Q r y)) volume := h₁.neg
    have hSum : Integrable
        (fun y => -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y) volume :=
      hNeg.add h₂
    have hTwice : Integrable (fun y => 2 * (K r y * G r y)) volume := h₃.const_mul 2
    have hForce : Integrable (fun y => 2 * P r y) volume :=
      ((hSlice P hPc r hr).const_mul 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hDint : Integrable (fun y => D₀ r y) volume := hSum.sub hTwice
    change (∫ y, D₀ r y + 2 * P r y) = _
    rw [integral_add hDint hForce, integral_const_mul]
    change (∫ y, -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y -
      2 * (K r y * G r y)) + 2 * (∫ y, P r y) = _
    rw [integral_sub hSum hTwice, integral_add hNeg h₂, integral_neg,
      integral_const_mul, integral_flatLap_mul_comm
        (contDiff_torusLift_slice hK hr) (contDiff_torusLift_slice hQ hr)]
    ring
  have hPbound (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, P r y) ≤ α r * ∫ y, F r y := by
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    rw [← integral_const_mul]
    refine integral_mono
      ((hSlice P hPc r hrI).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hSlice F (hKc.mul hQc) r hrI).const_mul (α r)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_
    intro y
    have hOp : ‖R r y‖ ≤ α r := by
      rw [hαEq r hrI]
      exact ContinuousMap.norm_coe_le_norm (Rmap.curry ⟨r, hrI⟩) y
    have hInner : inner ℝ (u r y) (R r y (u r y)) ≤ α r * Q r y := calc
      _ ≤ ‖u r y‖ * ‖R r y (u r y)‖ := real_inner_le_norm _ _
      _ ≤ ‖u r y‖ * (α r * ‖u r y‖) :=
        mul_le_mul_of_nonneg_left (((R r y).le_opNorm (u r y)).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by dsimp [Q]; ring
    have hmul := mul_le_mul_of_nonneg_left hInner (hKn r hrI y)
    simpa only [P, F, mul_left_comm] using hmul
  exact rowEnergy_integratingFactor hab
    (continuousOn_rowIntegral (f := F) (hKc.mul hQc))
    (continuousOn_rowIntegral (f := fun r y => K r y * G r y) (hKc.mul hGc))
    hαc (fun r hr => integral_nonneg (fun y => by
      exact mul_nonneg (hKn r hr y) (Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sq_nonneg _)))))
    (fun r hr => (norm_nonneg _).trans_eq (hαEq r hr).symm)
    (fun r hr => (hasDerivAt_rowIntegral (f := F) (df := D) (hKc.mul hQc) hD hPoint hr)
      |>.congr_deriv (hCancel r (Ioo_subset_Icc_self hr))) hPbound

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuous_curvature_slab (S : YMHSetting n 𝔨 V) {s t : ℝ} (hst : s < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ)) :
    Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2) := by
  have hF (i j : Fin 2) : Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) :
        ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k)
          (Icc s t ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (j k : Fin 2) := contDiffOn_torusPartial_lift
      (f := fun r x => B r x k) hst (m := 0) (by simpa only [zero_add] using hc k) j
    have hb := (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hc i).continuousOn).clm_apply (hc j).continuousOn
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add hb
  exact continuous_pi fun i => continuous_pi (hF i)

private theorem continuous_curvatureHeatPotential_slab (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s t : ℝ} (hst : s < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ)) :
    Continuous (fun q : Icc s t × Torus2 => curvatureHeatPotential S act (B q.1) q.2) := by
  change Continuous (fun q : Icc s t × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B q.1) q.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_curvature_slab S hst hB)).const_smul (2 : ℝ)

private theorem integral_weighted_curvature_row_initial_le
    (S : YMHSetting n 𝔨 V) {T r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (rowLift B) (Ioc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    {K : Torus2 → ℝ} (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y) (x : Torus2) (w : OneFormVal 𝔨)
    (hU : Continuous (fun y => (q r y t x).adjoint w)) :
    (∫ y, K y * ‖(q r y t x).adjoint w‖ ^ 2) ≤
      (Real.exp (∫ v in r..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B v) z‖)) ^ 2 *
        ‖w‖ ^ 2 * ∫ y, K y * torusHeatKernel (t - r) (x - y) ^ 2 := by
  let J := Real.exp (∫ v in r..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B v) z‖)
  have hFlat : Continuous (fun y => torusHeatKernel (t - r) (x - y)) :=
    (continuous_torusHeatKernel (sub_pos.mpr hrt)).comp (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ y, (J ^ 2 * ‖w‖ ^ 2) * (K y * torusHeatKernel (t - r) (x - y) ^ 2) := by
      refine integral_mono
        ((hK.mul (hU.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hK.mul (hFlat.pow 2)).const_mul (J ^ 2 * ‖w‖ ^ 2)).integrable_of_hasCompactSupport
          (.of_compactSpace _)) ?_
      intro y
      have hPt : ‖q r y t x‖ ≤ J * torusHeatKernel (t - r) (x - y) :=
        norm_isCovHeatKernelCurv_le_torusHeatKernel S S.bracket S.inner_bracket_left
          hB hq hr hrt ht y x
      have hUw : ‖(q r y t x).adjoint w‖ ≤ (J * torusHeatKernel (t - r) (x - y)) * ‖w‖ :=
        ((q r y t x).adjoint.le_opNorm w).trans (mul_le_mul_of_nonneg_right
          (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (q r y t x)).trans_le hPt)
          (norm_nonneg _))
      calc
        _ ≤ K y * ((J * torusHeatKernel (t - r) (x - y)) * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUw 2) (hKn y)
        _ = _ := by simp only [mul_pow]; ring
    _ = _ := integral_const_mul _ _

private theorem continuousOn_curvatureHeatPotential_sup (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s t : ℝ} (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (rowLift B) (Icc s t ×ˢ univ)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc s t) := by
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let H : C(Icc s t × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
    ⟨_, continuous_curvatureHeatPotential_slab S act hst hB⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc s t => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  rw [show (fun r : Icc s t => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) =
    fun r => ‖H.curry r‖ from
      funext (fun r => (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm)]
  exact H.curry.continuous.norm

private theorem exp_integral_mul_sq {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s t)) :
    Real.exp (2 * ∫ v in s..r, f v) * (Real.exp (∫ v in r..t, f v)) ^ 2 =
      Real.exp (2 * ∫ v in s..t, f v) := by
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hrt)).intervalIntegrable_of_Icc (μ := volume) hsr)
    ((hf.mono (Icc_subset_Icc_left hsr)).intervalIntegrable_of_Icc (μ := volume) hrt)
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith

omit [FiniteDimensional ℝ 𝔨] in
private theorem reverse_row_connection_contDiff {T s r : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (rowLift B) (Ioc 0 T ×ˢ univ)) (hs : 0 < s) (hrT : r ≤ T) :
    ContDiffOn ℝ 1 (rowLift (fun η => B (r - η))) (Icc 0 (r - s) ×ˢ univ) := by
  have hQ : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => (r - p.1, p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine hB.comp hQ.contDiffOn ?_
  intro p hp
  have hlow : s ≤ r - p.1 := by linarith [hp.1.2]
  exact ⟨⟨hs.trans_le hlow, (sub_le_self r hp.1.1).trans hrT⟩, hp.2⟩

private theorem covLapOneForm_add_curvatureHeatPotential_eq (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) :
    (fun r (f : Torus2 → OneFormVal E) y =>
      covLapOneForm act (B r) f y + curvatureHeatPotential S act (B r) y (f y)) =
      fun r => covLapCurv S act (B r) := by
  funext r f y
  rw [curvatureHeatPotential_apply, covLapCurv]

private theorem bracket_row_reverse_with_potential
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hrt : r < t) (ht : t ≤ T) (x : Torus2) (w : OneFormVal 𝔨) :
    IsClassicalSolOn (fun η f y => covLapOneForm S.bracket (B (r - η)) f y +
      curvatureHeatPotential S S.bracket (B (r - η)) y (f y))
      (Icc 0 (r - s)) (fun η y => (q (r - η) y t x).adjoint w) := by
  rw [covLapOneForm_add_curvatureHeatPotential_eq S S.bracket (fun η => B (r - η))]
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (rowLift B) (Icc (r - (r - s)) T ×ˢ univ) := by
    rw [sub_sub_cancel]
    exact hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  exact isClassicalSolOn_isCovHeatKernelCurv_adjoint_reverse S S.bracket S.inner_bracket_left
    (a := 0) (b := r - s) (σ := r) hBs hq (by simpa only [sub_sub_cancel] using hs)
      (by simpa only [sub_zero] using hrt) ht x w

private theorem reversed_curvature_row_dissipation
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 (r - s) ×ˢ univ))
    (hKb : ∀ η ∈ Ioo 0 (r - s), ∀ y,
      HasDerivAt (fun v => K v y) (-flatLap (K η) y) η)
    (hKn : ∀ η ∈ Icc 0 (r - s), ∀ y, 0 ≤ K η y) (x : Torus2) (w : OneFormVal 𝔨) :
    (∫ y, K (r - s) y * ‖(q (r - (r - s)) y t x).adjoint w‖ ^ 2) +
      2 * (∫ η in 0..(r - s), ∫ y, K η y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B (r - η)) j (fun z => (q (r - η) z t x).adjoint w i) y‖ ^ 2) ≤
      Real.exp (2 * ∫ η in 0..(r - s), ⨆ z : Torus2,
        ‖curvatureHeatPotential S S.bracket (B (r - η)) z‖) *
          (∫ y, K 0 y * ‖(q (r - 0) y t x).adjoint w‖ ^ 2) := by
  let B' (η : ℝ) := B (r - η)
  let u (η : ℝ) (y : Torus2) := (q (r - η) y t x).adjoint w
  let R (η : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B' η) y
  have hpos : 0 < r - s := sub_pos.mpr hsr
  have hBrev : ContDiffOn ℝ 1 (rowLift B') (Icc 0 (r - s) ×ˢ univ) :=
    reverse_row_connection_contDiff (hB.1.of_le (by simp)) hs (hrt.le.trans ht)
  have hR : Continuous (fun p : Icc 0 (r - s) × Torus2 => R p.1 p.2) :=
    continuous_curvatureHeatPotential_slab (E := 𝔨) S S.bracket hpos (B := B') hBrev
  have hc : IsClassicalSolOn (fun η f y => covLapOneForm S.bracket (B' η) f y + R η y (f y))
      (Icc 0 (r - s)) u :=
    bracket_row_reverse_with_potential (s := s) S hB hq hs hrt ht x w
  exact integral_weighted_oneForm_norm_sq_add_covD_sq_le (𝔨 := 𝔨) (E := 𝔨)
    S.bracket S.inner_bracket_left hpos (B := B') (u := u) (R := R)
      hBrev hR hc hK hKb hKn

private theorem continuous_curvature_adjoint_row
    (S : YMHSetting n 𝔨 V) {T r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hr : 0 < r) (hrt : r < t) (ht : t ≤ T) (x : Torus2) (w : OneFormVal 𝔨) :
    Continuous (fun y => (q r y t x).adjoint w) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hqcont : Continuous (fun y => q r y t (torusProj ξ)) := by
    apply continuous_of_continuous_comp_torusProj
    let Q (y : Fin 2 → ℝ) := (r, y, t, ξ)
    have hQ : Continuous Q :=
      continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    exact continuousOn_univ.mp (hq.1.continuousOn.comp hQ.continuousOn
      (fun _ _ => ⟨hr, hrt, ht⟩))
  exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hqcont).clm_apply continuous_const

/-- First source-derivative energy of the actual adjoint one-form kernel row.
The two curvature losses combine over the full interval from source to terminal time. -/
theorem integral_weighted_covD_sq_isCovHeatKernelCurv_bracket_adjoint_le
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 (r - s) ×ˢ univ))
    (hKb : ∀ η ∈ Ioo 0 (r - s), ∀ y,
      HasDerivAt (fun v => K v y) (-flatLap (K η) y) η)
    (hKn : ∀ η ∈ Icc 0 (r - s), ∀ y, 0 ≤ K η y) (x : Torus2) (w : OneFormVal 𝔨) :
    (∫ y, K (r - s) y * ‖(q s y t x).adjoint w‖ ^ 2) +
      2 * (∫ η in 0..(r - s), ∫ y, K η y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B (r - η)) j (fun z => (q (r - η) z t x).adjoint w i) y‖ ^ 2) ≤
      Real.exp (2 * ∫ v in s..t, ⨆ z : Torus2,
        ‖curvatureHeatPotential S S.bracket (B v) z‖) *
          (‖w‖ ^ 2 * ∫ y, K 0 y * torusHeatKernel (t - r) (x - y) ^ 2) := by
  let C (v : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B v) y
  let κ (v : ℝ) := ⨆ z : Torus2, ‖C v z‖
  have hpos : 0 < r - s := sub_pos.mpr hsr
  have hB₁ : ContDiffOn ℝ 1 (rowLift B) (Ioc 0 T ×ˢ univ) := hB.1.of_le (by simp)
  have hE := reversed_curvature_row_dissipation S hB hq hs hsr hrt ht hK hKb hKn x w
  have hRev : (∫ η in 0..(r - s), κ (r - η)) = ∫ v in s..r, κ v := by
    rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero]
  simp only [sub_sub_cancel, sub_zero] at hE
  rw [show (∫ η in 0..(r - s), ⨆ z : Torus2,
    ‖curvatureHeatPotential S S.bracket (B (r - η)) z‖) = _ from hRev] at hE
  let J := Real.exp (∫ v in r..t, κ v)
  let I₀ := ∫ y, K 0 y * torusHeatKernel (t - r) (x - y) ^ 2
  have h₀ : (0 : ℝ) ∈ Icc 0 (r - s) := ⟨le_rfl, hpos.le⟩
  have hK₀ : Continuous (K 0) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hK h₀).continuous
  have hU₀ := continuous_curvature_adjoint_row S hq (hs.trans hsr) hrt ht x w
  have hI : (∫ y, K 0 y * ‖(q r y t x).adjoint w‖ ^ 2) ≤ J ^ 2 * ‖w‖ ^ 2 * I₀ :=
    integral_weighted_curvature_row_initial_le S hB₁ hq (hs.trans hsr) hrt ht
      hK₀ (hKn 0 h₀) x w hU₀
  have hκ : ContinuousOn κ (Icc s t) :=
    continuousOn_curvatureHeatPotential_sup S S.bracket (hsr.trans hrt)
      (hB₁.mono (fun _ p => ⟨⟨hs.trans_le p.1.1, p.1.2.trans ht⟩, p.2⟩))
  have hFactor : Real.exp (2 * ∫ v in s..r, κ v) * J ^ 2 =
      Real.exp (2 * ∫ v in s..t, κ v) :=
    exp_integral_mul_sq hsr.le hrt.le hκ
  have hRhs : Real.exp (2 * ∫ v in s..r, κ v) * (J ^ 2 * ‖w‖ ^ 2 * I₀) =
      Real.exp (2 * ∫ v in s..t, κ v) * (‖w‖ ^ 2 * I₀) := by
    rw [← mul_assoc, ← mul_assoc, hFactor, mul_assoc]
  have hh := hE.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))
  rw [hRhs] at hh
  simpa only [C, κ, I₀] using hh

/-- The actual adjoint curved-kernel row with unit spatial weight, controlled
by the flat diagonal at twice the lag and the full curvature exponential. -/
theorem integral_covD_sq_isCovHeatKernelCurv_bracket_adjoint_le
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (x : Torus2) (w : OneFormVal 𝔨) :
    (∫ y, ‖(q s y t x).adjoint w‖ ^ 2) +
      2 * (∫ η in 0..(r - s), ∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B (r - η)) j (fun z => (q (r - η) z t x).adjoint w i) y‖ ^ 2) ≤
      Real.exp (2 * ∫ v in s..t, ⨆ z : Torus2,
        ‖curvatureHeatPotential S S.bracket (B v) z‖) *
          (‖w‖ ^ 2 * torusHeatKernel (2 * (t - r)) 0) := by
  have hK : ∀ η ∈ Ioo 0 (r - s), ∀ y,
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-flatLap (fun _ : Torus2 => (1 : ℝ)) y) η := by
    intro η _ y
    have hzero : flatLap (fun _ : Torus2 => (1 : ℝ)) y = 0 := by
      simp [flatLap, torusPartial]
    rw [hzero, neg_zero]
    exact hasDerivAt_const η 1
  simpa only [one_mul, integral_torusHeatKernel_sub_sq (sub_pos.mpr hrt)] using
    integral_weighted_covD_sq_isCovHeatKernelCurv_bracket_adjoint_le S hB hq hs hsr hrt ht
      (K := fun _ _ => 1) contDiffOn_const hK (fun _ _ _ => zero_le_one) x w

end YangMillsGlobal.Proofs
