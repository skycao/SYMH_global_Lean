/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Weighted energy for the forced one-form heat equation with a potential

A scoped smooth-slab `k = 0` estimate for `∂_t u = Δ_B u + R u + G` (with `R`
a continuous endomorphism potential, e.g. `2F`), related to
`Yang-Mills_Global.tex` L4656–4682 (the `k = 0` remark in the proof of
Corollary `cor:higher-regularity-with-curvature`). It uses the explicit weighted
energy `∫ K |u|²`, the first-order covariant dissipation `∫∫ K |∇_B u|²` and the
loss `exp (∫ sup_x ‖R‖)`.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev forcedLift {F : Type*} (u : ℝ → Torus2 → F)
    (q : ℝ × (Fin 2 → ℝ)) :=
  u q.1 (torusProj q.2)

private theorem forced_continuousOn_rowIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc a b => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc a b) x => f t x)
    hf isCompact_univ

private theorem forced_hasDerivAt_rowIntegral {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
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

private theorem forced_continuous_rowFlatLap {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 (forcedLift f) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => flatLap (f q.1) q.2) := by
  unfold flatLap
  refine continuous_finsetSum _ (fun j _ => ?_)
  have h₁ := contDiffOn_torusPartial_lift (f := f) hab (m := 1)
    (by simpa only [one_add_one_eq_two] using hf) j
  have h₂ := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (f r)) hab (m := 0)
    (by simpa only [zero_add] using h₁) j
  exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (f r)))
    h₂.continuousOn

private theorem forced_integral_flatLap_mul_comm {f g : Torus2 → ℝ}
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

private theorem forced_continuous_rowCovD (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (forcedLift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (forcedLift u) (Icc a b ×ˢ univ)) (j : Fin 2) :
    Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2) := by
  have hBproj : Continuous (fun q : Icc a b × Torus2 => B q.1 q.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp
      (continuous_torusLift_slab (f := B) hB.continuousOn)
  have hAct := act.toContinuousBilinearMap.continuous.comp hBproj
  have hPart := contDiffOn_torusPartial_lift (f := u) hab (m := 0)
    (by simpa only [zero_add] using hu) j
  exact (continuous_torusLift_slab (f := fun r => torusPartial j (u r)) hPart.continuousOn).add
    (hAct.clm_apply (continuous_torusLift_slab (f := u) hu.continuousOn))

private theorem forced_rowFlatLap_add {f g : Torus2 → ℝ}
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

private theorem forced_hasDerivAt_oneForm_norm_sq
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
    forced_rowFlatLap_add (hF 0) (hF 1)]
  convert (hcomp 0).add (hcomp 1) using 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, G, U]
  ring

private theorem forced_hasDerivAt_slabPrimitive {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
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

private theorem forced_primitive_continuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ v in a..t, f v) (Icc a b) := by
  have hI : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hf.intervalIntegrable_of_Icc hab)
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hI

/-! ### Scalar square-root Gronwall with dissipation -/

private theorem forced_sqrt_energy_eps {a b : ℝ} (hab : a < b)
    {En D J L α f : ℝ → ℝ} (hE : ContinuousOn En (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hEn : ∀ r ∈ Icc a b, 0 ≤ En r) (hDn : ∀ r ∈ Icc a b, 0 ≤ D r)
    (hαn : ∀ r ∈ Icc a b, 0 ≤ α r) (hfn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt En (2 * J r + 2 * L r - 2 * D r) r)
    (hJ : ∀ r ∈ Ioo a b, J r ≤ α r * En r)
    (hL : ∀ r ∈ Ioo a b, L r ≤ Real.sqrt (En r) * f r)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (Real.exp (-(∫ v in a..t, α v)) ^ 2 * (En t + 2 * ∫ v in a..t, D v) + ε ^ 2) ≤
      Real.sqrt (En a + ε ^ 2) + ∫ v in a..t, Real.exp (-(∫ w in a..v, α w)) * f v := by
  let P (r : ℝ) := En r + 2 * ∫ v in a..r, D v
  let M (r : ℝ) := Real.exp (-(∫ v in a..r, α v))
  let Y (r : ℝ) := M r ^ 2 * P r
  let W (r : ℝ) := Real.sqrt (Y r + ε ^ 2) - ∫ v in a..r, M v * f v
  have hPc : ContinuousOn P (Icc a b) :=
    hE.add ((forced_primitive_continuousOn hab.le hD).const_mul 2)
  have hMc : ContinuousOn M (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (forced_primitive_continuousOn hab.le hα).neg
  have hMf : ContinuousOn (fun v => M v * f v) (Icc a b) := hMc.mul hf
  have hWc : ContinuousOn W (Icc a b) :=
    (Real.continuous_sqrt.comp_continuousOn (((hMc.pow 2).mul hPc).add continuousOn_const)).sub
      (forced_primitive_continuousOn hab.le hMf)
  have hDi (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ ∫ v in a..r, D v :=
    intervalIntegral.integral_nonneg hr.1 (fun v hv => hDn v ⟨hv.1, hv.2.trans hr.2⟩)
  have hEP (r : ℝ) (hr : r ∈ Icc a b) : En r ≤ P r := by
    have := hDi r hr
    change En r ≤ En r + 2 * ∫ v in a..r, D v
    linarith
  have hpos (r : ℝ) (hr : r ∈ Icc a b) : 0 < Y r + ε ^ 2 := by
    have hY : 0 ≤ Y r := mul_nonneg (sq_nonneg _) ((hEn r hr).trans (hEP r hr))
    have hε2 := pow_pos hε 2
    linarith
  have hWd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt W
      (M r ^ 2 * (2 * J r + 2 * L r - 2 * α r * P r) / (2 * Real.sqrt (Y r + ε ^ 2)) -
        M r * f r) r := by
    have hPd : HasDerivAt P ((2 * J r + 2 * L r - 2 * D r) + 2 * D r) r :=
      (hd r hr).add ((forced_hasDerivAt_slabPrimitive hab.le hD hr).const_mul 2)
    have hMd : HasDerivAt M (Real.exp (-(∫ v in a..r, α v)) * -(α r)) r :=
      (forced_hasDerivAt_slabPrimitive hab.le hα hr).neg.exp
    have hYd : HasDerivAt Y (M r ^ 2 * (2 * J r + 2 * L r - 2 * α r * P r)) r := by
      convert (hMd.pow 2).mul hPd using 1
      simp only [M, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    exact ((hYd.add_const (ε ^ 2)).sqrt (hpos r (Ioo_subset_Icc_self hr)).ne').sub
      (forced_hasDerivAt_slabPrimitive hab.le hMf hr)
  have hAnti : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hWc
    · intro r hr
      rw [interior_Icc] at hr
      exact (hWd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hWd r hr).deriv]
      have hrI := Ioo_subset_Icc_self hr
      have hS : 0 < Real.sqrt (Y r + ε ^ 2) := Real.sqrt_pos.mpr (hpos r hrI)
      have hM : 0 ≤ M r := (Real.exp_pos _).le
      have hME : M r * Real.sqrt (En r) ≤ Real.sqrt (Y r + ε ^ 2) := by
        have h₁ : M r ^ 2 * En r ≤ M r ^ 2 * P r :=
          mul_le_mul_of_nonneg_left (hEP r hrI) (sq_nonneg _)
        have h₂ : 0 ≤ ε ^ 2 := sq_nonneg ε
        calc
          M r * Real.sqrt (En r) = Real.sqrt (M r ^ 2 * En r) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]
          _ ≤ Real.sqrt (Y r + ε ^ 2) := by
            apply Real.sqrt_le_sqrt
            change M r ^ 2 * En r ≤ M r ^ 2 * P r + ε ^ 2
            linarith
      have h₁ : M r ^ 2 * J r ≤ M r ^ 2 * (α r * P r) :=
        mul_le_mul_of_nonneg_left ((hJ r hr).trans
          (mul_le_mul_of_nonneg_left (hEP r hrI) (hαn r hrI))) (sq_nonneg _)
      have h₂ : M r ^ 2 * L r ≤ M r * f r * Real.sqrt (Y r + ε ^ 2) := calc
        M r ^ 2 * L r ≤ M r ^ 2 * (Real.sqrt (En r) * f r) :=
          mul_le_mul_of_nonneg_left (hL r hr) (sq_nonneg _)
        _ = M r * f r * (M r * Real.sqrt (En r)) := by ring
        _ ≤ M r * f r * Real.sqrt (Y r + ε ^ 2) :=
          mul_le_mul_of_nonneg_left hME (mul_nonneg hM (hfn r hrI))
      rw [sub_nonpos, div_le_iff₀ (mul_pos two_pos hS)]
      linear_combination 2 * h₁ + 2 * h₂
  have hb := hAnti (left_mem_Icc.mpr hab.le) ht ht.1
  have ha : W a = Real.sqrt (En a + ε ^ 2) := by
    simp [W, Y, M, P]
  rw [ha] at hb
  change Real.sqrt (Y t + ε ^ 2) - (∫ v in a..t, M v * f v) ≤ _ at hb
  change Real.sqrt (Y t + ε ^ 2) ≤ Real.sqrt (En a + ε ^ 2) + ∫ v in a..t, M v * f v
  linarith

/-- Square-root Gronwall with dissipation: if `E' = 2J + 2L - 2D` with `J ≤ α E`
and `L ≤ √E f` on a slab, then `√(E t + 2 ∫ₐᵗ D) ≤ exp (∫ₐᵗ α) (√(E a) + ∫ₐᵗ f)`. -/
private theorem forced_sqrt_energy_le {a b : ℝ} (hab : a < b)
    {En D J L α f : ℝ → ℝ} (hE : ContinuousOn En (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hEn : ∀ r ∈ Icc a b, 0 ≤ En r) (hDn : ∀ r ∈ Icc a b, 0 ≤ D r)
    (hαn : ∀ r ∈ Icc a b, 0 ≤ α r) (hfn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt En (2 * J r + 2 * L r - 2 * D r) r)
    (hJ : ∀ r ∈ Ioo a b, J r ≤ α r * En r)
    (hL : ∀ r ∈ Ioo a b, L r ≤ Real.sqrt (En r) * f r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (En t + 2 * ∫ v in a..t, D v) ≤
      Real.exp (∫ v in a..t, α v) * (Real.sqrt (En a) + ∫ v in a..t, f v) := by
  let M := Real.exp (-(∫ v in a..t, α v))
  have hM : 0 < M := Real.exp_pos _
  have hMc : ContinuousOn (fun v => Real.exp (-(∫ w in a..v, α w)) * f v) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn
      (forced_primitive_continuousOn hab.le hα).neg).mul hf
  have hMf : (∫ v in a..t, Real.exp (-(∫ w in a..v, α w)) * f v) ≤ ∫ v in a..t, f v := by
    apply intervalIntegral.integral_mono_on ht.1
      ((hMc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    intro v hv
    have hvI : v ∈ Icc a b := ⟨hv.1, hv.2.trans ht.2⟩
    have hle : Real.exp (-(∫ w in a..v, α w)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg hv.1
        (fun w hw => hαn w ⟨hw.1, hw.2.trans hvI.2⟩)))
    exact mul_le_of_le_one_left (hfn v hvI) hle
  have hY : M * Real.sqrt (En t + 2 * ∫ v in a..t, D v) ≤
      Real.sqrt (En a) + ∫ v in a..t, f v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := forced_sqrt_energy_eps hab hE hD hα hf hEn hDn hαn hfn hd hJ hL hε ht
    have hsq : Real.sqrt (En a + ε ^ 2) ≤ Real.sqrt (En a) + ε := by
      have hEa := hEn a (left_mem_Icc.mpr hab.le)
      rw [show Real.sqrt (En a) + ε = Real.sqrt ((Real.sqrt (En a) + ε) ^ 2) from
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hε.le)).symm]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt hEa, mul_nonneg (Real.sqrt_nonneg (En a)) hε.le]
    calc
      M * Real.sqrt (En t + 2 * ∫ v in a..t, D v) =
          Real.sqrt (M ^ 2 * (En t + 2 * ∫ v in a..t, D v)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le]
      _ ≤ Real.sqrt (M ^ 2 * (En t + 2 * ∫ v in a..t, D v) + ε ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
      _ ≤ Real.sqrt (En a + ε ^ 2) +
          ∫ v in a..t, Real.exp (-(∫ w in a..v, α w)) * f v := h
      _ ≤ Real.sqrt (En a) + ε + ∫ v in a..t, f v := add_le_add hsq hMf
      _ = Real.sqrt (En a) + (∫ v in a..t, f v) + ε := by ring
  calc
    Real.sqrt (En t + 2 * ∫ v in a..t, D v) =
        Real.exp (∫ v in a..t, α v) * (M * Real.sqrt (En t + 2 * ∫ v in a..t, D v)) := by
      rw [← mul_assoc, show M = Real.exp (-(∫ v in a..t, α v)) from rfl, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hY (Real.exp_nonneg _)

/-! ### Weighted Cauchy–Schwarz on the torus -/

omit [FiniteDimensional ℝ E] in
private theorem forced_integral_weighted_inner_le {K : Torus2 → ℝ}
    {u g : Torus2 → OneFormVal E}
    (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y) (hu : Continuous u) (hg : Continuous g) :
    (∫ y, K y * inner ℝ (u y) (g y)) ≤
      Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) * Real.sqrt (∫ y, K y * ‖g y‖ ^ 2) := by
  let p (y : Torus2) := Real.sqrt (K y) * ‖u y‖
  let q (y : Torus2) := Real.sqrt (K y) * ‖g y‖
  have hp : Continuous p := (Real.continuous_sqrt.comp hK).mul hu.norm
  have hq : Continuous q := (Real.continuous_sqrt.comp hK).mul hg.norm
  have hmem (h : Torus2 → ℝ) (hh : Continuous h) : MemLp h (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
      ((hh.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun y => mul_nonneg (Real.sqrt_nonneg (K y)) (norm_nonneg (u y))))
    (Eventually.of_forall (fun y => mul_nonneg (Real.sqrt_nonneg (K y)) (norm_nonneg (g y))))
    (hmem p hp) (hmem q hq)
  have hp2 : (fun y => p y ^ (2 : ℝ)) = fun y => K y * ‖u y‖ ^ 2 := by
    funext y
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hKn y)]
  have hq2 : (fun y => q y ^ (2 : ℝ)) = fun y => K y * ‖g y‖ ^ 2 := by
    funext y
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hKn y)]
  rw [hp2, hq2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  refine le_trans (integral_mono ?_ ?_ ?_) hH
  · exact (hK.mul (hu.inner hg)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (hp.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro y
    calc
      K y * inner ℝ (u y) (g y) ≤ K y * (‖u y‖ * ‖g y‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hKn y)
      _ = p y * q y := by
        simp only [p, q]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hKn y)]

/-! ### The forced weighted energy identity -/

/-- Weighted energy identity for a forced one-form solution of
`∂_t u = Δ_B u + R u + G`: for a backward heat weight `K`, the time derivative of
`∫ K |u|²` is the potential term plus the forcing term minus twice the first-order
covariant dissipation. -/
theorem hasDerivAt_integral_weighted_oneForm_norm_sq_forced
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun p => ∫ y, K p y * ‖u p y‖ ^ 2)
      (2 * (∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) +
        2 * (∫ y, K r y * inner ℝ (u r y) (G r y)) -
        2 * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) r := by
  let I := Icc a b
  let Q (s : ℝ) (y : Torus2) := ‖u s y‖ ^ 2
  let U (i : Fin 2) (s : ℝ) (y : Torus2) := u s y i
  let Gd (s : ℝ) (y : Torus2) := ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B s) j (U i s) y‖ ^ 2
  let F (s : ℝ) (y : Torus2) := K s y * Q s y
  let P (s : ℝ) (y : Torus2) := K s y * inner ℝ (u s y) (R s y (u s y))
  let Lg (s : ℝ) (y : Torus2) := K s y * inner ℝ (u s y) (G s y)
  let D₀ (s : ℝ) (y : Torus2) :=
    -(flatLap (K s) y * Q s y) + K s y * flatLap (Q s) y - 2 * (K s y * Gd s y)
  let D (s : ℝ) (y : Torus2) := D₀ s y + 2 * P s y + 2 * Lg s y
  have hu₂ : ContDiffOn ℝ 2 (forcedLift u) (I ×ˢ univ) := hu.1.of_le (by simp)
  have huC : Continuous (fun q : I × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hQ : ContDiffOn ℝ 2 (forcedLift Q) (I ×ˢ univ) := by
    simpa only [forcedLift, Q, real_inner_self_eq_norm_sq] using hu₂.inner ℝ hu₂
  have hQc : Continuous (fun q : I × Torus2 => Q q.1 q.2) :=
    continuous_torusLift_slab (f := Q) hQ.continuousOn
  have hKc : Continuous (fun q : I × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hPc : Continuous (fun q : I × Torus2 => P q.1 q.2) :=
    hKc.mul (huC.inner (hR.clm_apply huC))
  have hLc : Continuous (fun q : I × Torus2 => Lg q.1 q.2) :=
    hKc.mul (huC.inner hG)
  have hU₁ (i : Fin 2) : ContDiffOn ℝ 1 (forcedLift (U i)) (I ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn
      (hu₂.of_le one_le_two)
  have hGc : Continuous (fun q : I × Torus2 => Gd q.1 q.2) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ =>
        (forced_continuous_rowCovD act hab hB (hU₁ i) j).norm.pow 2))
  have hLK := forced_continuous_rowFlatLap hab (f := K) hK
  have hLQ := forced_continuous_rowFlatLap hab (f := Q) hQ
  have hD₀ : Continuous (fun q : I × Torus2 => D₀ q.1 q.2) :=
    ((hLK.mul hQc).neg.add (hKc.mul hLQ)).sub ((hKc.mul hGc).const_mul 2)
  have hD : Continuous (fun q : I × Torus2 => D q.1 q.2) :=
    (hD₀.add (hPc.const_mul 2)).add (hLc.const_mul 2)
  have hPoint (s : ℝ) (hs : s ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun p => F p y) (D s y) s := by
    have hsI : s ∈ I := Ioo_subset_Icc_self hs
    have hA := contDiff_torusLift_slice hB hsI
    have hU := contDiff_torusLift_slice hu₂ hsI
    have huD : HasDerivAt (fun p => u p y)
        (covLapOneForm act (B s) (u s) y + (R s y (u s y) + G s y)) s := by
      have h := hu.2 s (by rwa [interior_Icc]) y
      simpa only [add_assoc] using h
    have hQD := forced_hasDerivAt_oneForm_norm_sq act hskew hA hU y huD
    have hD' := (hKb s hs y).mul hQD
    simp only [F, D, D₀, Q, Gd, U, P, Lg] at hD' ⊢
    convert hD' using 1
    rw [inner_add_right]
    ring
  have hInt (H : ℝ → Torus2 → ℝ) (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Integrable (H s) volume :=
    (hh.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrI : r ∈ I := Ioo_subset_Icc_self hr
  have hCancel : (∫ y, D r y) = 2 * (∫ y, P r y) + 2 * (∫ y, Lg r y) -
      2 * ∫ y, K r y * Gd r y := by
    have h₁ : Integrable (fun y => flatLap (K r) y * Q r y) volume :=
      hInt (fun v y => flatLap (K v) y * Q v y) (hLK.mul hQc) r hrI
    have h₂ : Integrable (fun y => K r y * flatLap (Q r) y) volume :=
      hInt (fun v y => K v y * flatLap (Q v) y) (hKc.mul hLQ) r hrI
    have h₃ : Integrable (fun y => K r y * Gd r y) volume :=
      hInt (fun v y => K v y * Gd v y) (hKc.mul hGc) r hrI
    have hNeg : Integrable (fun y => -(flatLap (K r) y * Q r y)) volume := h₁.neg
    have hSum : Integrable
        (fun y => -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y) volume :=
      hNeg.add h₂
    have hTwice : Integrable (fun y => 2 * (K r y * Gd r y)) volume := h₃.const_mul 2
    have hP2 : Integrable (fun y => 2 * P r y) volume := (hInt P hPc r hrI).const_mul 2
    have hL2 : Integrable (fun y => 2 * Lg r y) volume := (hInt Lg hLc r hrI).const_mul 2
    have hDint : Integrable (fun y => D₀ r y) volume := hSum.sub hTwice
    have hDP : Integrable (fun y => D₀ r y + 2 * P r y) volume := hDint.add hP2
    change (∫ y, D₀ r y + 2 * P r y + 2 * Lg r y) = _
    rw [integral_add hDP hL2, integral_add hDint hP2, integral_const_mul,
      integral_const_mul]
    change (∫ y, -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y -
      2 * (K r y * Gd r y)) + 2 * (∫ y, P r y) + 2 * (∫ y, Lg r y) = _
    rw [integral_sub hSum hTwice, integral_add hNeg h₂, integral_neg,
      integral_const_mul, forced_integral_flatLap_mul_comm
        (contDiff_torusLift_slice hK hrI) (contDiff_torusLift_slice hQ hrI)]
    ring
  exact (forced_hasDerivAt_rowIntegral (f := F) (df := D) (hKc.mul hQc) hD hPoint hr)
    |>.congr_deriv hCancel

/-! ### The forced weighted energy estimate -/

/-- Weighted energy and first covariant dissipation for a forced one-form solution
of `∂_t u = Δ_B u + R u + G` on a smooth slab, against a nonnegative backward heat
weight `K`: for every `t ∈ [a, b]`,
`√(∫ K(t)|u(t)|² + 2 ∫ₐᵗ ∫ K |∇_B u|²) ≤
  exp (∫ₐᵗ sup ‖R‖) (√(∫ K(a)|u(a)|²) + ∫ₐᵗ √(∫ K |G|²))`. -/
theorem sqrt_integral_weighted_oneForm_forced_energy_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt ((∫ y, K t y * ‖u t y‖ ^ 2) +
      2 * ∫ r in a..t, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      Real.exp (∫ r in a..t, ⨆ z : Torus2, ‖R r z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..t, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) := by
  let I := Icc a b
  let Gd (r : ℝ) (y : Torus2) :=
    ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2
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
  have hu₂ : ContDiffOn ℝ 2 (forcedLift u) (I ×ˢ univ) := hu.1.of_le (by simp)
  have huC : Continuous (fun q : I × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hKc : Continuous (fun q : I × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hU₁ (i : Fin 2) : ContDiffOn ℝ 1 (forcedLift (fun r y => u r y i)) (I ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn
      (hu₂.of_le one_le_two)
  have hGdc : Continuous (fun q : I × Torus2 => Gd q.1 q.2) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ =>
        (forced_continuous_rowCovD act hab hB (hU₁ i) j).norm.pow 2))
  have hSliceR (H : ℝ → Torus2 → ℝ) (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (r : ℝ) (hr : r ∈ I) : Continuous (H r) := hh.comp
    (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
  have hSliceE (H : ℝ → Torus2 → OneFormVal E)
      (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (r : ℝ) (hr : r ∈ I) : Continuous (H r) := hh.comp
    (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
  refine forced_sqrt_energy_le
    (En := fun r => ∫ y, K r y * ‖u r y‖ ^ 2)
    (D := fun r => ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2)
    (J := fun r => ∫ y, K r y * inner ℝ (u r y) (R r y (u r y)))
    (L := fun r => ∫ y, K r y * inner ℝ (u r y) (G r y))
    (α := α) (f := fun r => Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) hab
    (forced_continuousOn_rowIntegral (f := fun r y => K r y * ‖u r y‖ ^ 2)
      (hKc.mul (huC.norm.pow 2)))
    (forced_continuousOn_rowIntegral (f := fun r y => K r y * Gd r y) (hKc.mul hGdc))
    hαc
    (Real.continuous_sqrt.comp_continuousOn (forced_continuousOn_rowIntegral
      (f := fun r y => K r y * ‖G r y‖ ^ 2) (hKc.mul (hG.norm.pow 2))))
    (fun r hr => integral_nonneg fun y => mul_nonneg (hKn r hr y) (sq_nonneg _))
    (fun r hr => integral_nonneg fun y => mul_nonneg (hKn r hr y)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))
    (fun r hr => (norm_nonneg _).trans_eq (hαEq r hr).symm)
    (fun r _ => Real.sqrt_nonneg _)
    (fun r hr => hasDerivAt_integral_weighted_oneForm_norm_sq_forced act hskew hab hB hR hG
      hu hK hKb hr) ?_ ?_ ht
  · intro r hr
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    change (∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) ≤
      α r * ∫ y, K r y * ‖u r y‖ ^ 2
    rw [← integral_const_mul]
    refine integral_mono
      ((hSliceR (fun v y => K v y * inner ℝ (u v y) (R v y (u v y)))
        (hKc.mul (huC.inner (hR.clm_apply huC))) r hrI).integrable_of_hasCompactSupport
          (.of_compactSpace _))
      (((hSliceR (fun v y => K v y * ‖u v y‖ ^ 2) (hKc.mul (huC.norm.pow 2)) r hrI).const_mul
        (α r)).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro y
    have hOp : ‖R r y‖ ≤ α r := by
      rw [hαEq r hrI]
      exact ContinuousMap.norm_coe_le_norm (Rmap.curry ⟨r, hrI⟩) y
    have hInner : inner ℝ (u r y) (R r y (u r y)) ≤ α r * ‖u r y‖ ^ 2 := calc
      _ ≤ ‖u r y‖ * ‖R r y (u r y)‖ := real_inner_le_norm _ _
      _ ≤ ‖u r y‖ * (α r * ‖u r y‖) :=
        mul_le_mul_of_nonneg_left (((R r y).le_opNorm (u r y)).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    calc
      K r y * inner ℝ (u r y) (R r y (u r y)) ≤ K r y * (α r * ‖u r y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hInner (hKn r hrI y)
      _ = α r * (K r y * ‖u r y‖ ^ 2) := by ring
  · intro r hr
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    exact forced_integral_weighted_inner_le (hSliceR K hKc r hrI) (hKn r hrI)
      (hSliceE u huC r hrI) (hSliceE G hG r hrI)

/-! ### Sup-in-time energy and total dissipation (order zero, smooth slab) -/

omit [FiniteDimensional ℝ E] in
private theorem forced_continuousOn_iSup_norm {a b : ℝ}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖R r z‖) (Icc a b) := by
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let Rmap : C(Icc a b × Torus2, OneFormVal E →L[ℝ] OneFormVal E) := ⟨_, hR⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a b => ⨆ z : Torus2, ‖R r z‖)
  rw [show (fun r : Icc a b => ⨆ z : Torus2, ‖R r z‖) = fun r => ‖Rmap.curry r‖ from
    funext (fun r => (ContinuousMap.norm_eq_iSup_norm (Rmap.curry r)).symm)]
  exact Rmap.curry.continuous.norm

private theorem forced_intervalIntegral_mono_upper {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc a b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ r ∈ Icc a b, 0 ≤ g r) :
    (∫ r in a..t, g r) ≤ ∫ r in a..b, g r :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun v hv => hgn v (Ioc_subset_Icc_self hv)))
    (hg.intervalIntegrable_of_Icc hab)

/-- Order-zero smooth-slab corollary of
`sqrt_integral_weighted_oneForm_forced_energy_le`: for every `t ∈ [a, b]`, the
square root of the weighted energy at `t` plus the square root of the total first
covariant dissipation on `[a, b]` is at most twice
`exp (∫ₐᵇ sup ‖R‖) (√(∫ K(a)|u(a)|²) + ∫ₐᵇ √(∫ K |G|²))`. -/
theorem sqrt_weighted_oneForm_forced_sup_add_sqrt_dissipation_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (∫ y, K t y * ‖u t y‖ ^ 2) +
      Real.sqrt (2 * ∫ r in a..b, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      2 * (Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖R r z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..b, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2))) := by
  have hbI : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hgen := sqrt_integral_weighted_oneForm_forced_energy_le act hskew hab hB hR hG hu
    hK hKb hKn ht
  have hgenb := sqrt_integral_weighted_oneForm_forced_energy_le act hskew hab hB hR hG hu
    hK hKb hKn hbI
  have hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hαc := forced_continuousOn_iSup_norm hR
  have hfc : ContinuousOn (fun r => Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn (forced_continuousOn_rowIntegral
      (f := fun r y => K r y * ‖G r y‖ ^ 2) (hKc.mul (hG.norm.pow 2)))
  have hDt : 0 ≤ ∫ r in a..t, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun r hr => integral_nonneg fun y =>
      mul_nonneg (hKn r ⟨hr.1, hr.2.trans ht.2⟩ y)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hEb : 0 ≤ ∫ y, K b y * ‖u b y‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hKn b hbI y) (sq_nonneg _)
  have hfi : 0 ≤ ∫ r in a..t, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2) :=
    intervalIntegral.integral_nonneg ht.1 (fun r _ => Real.sqrt_nonneg _)
  have hX : Real.exp (∫ r in a..t, ⨆ z : Torus2, ‖R r z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..t, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) ≤
      Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖R r z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..b, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) :=
    mul_le_mul
      (Real.exp_le_exp.mpr (forced_intervalIntegral_mono_upper hab.le ht hαc
        (fun r _ => Real.iSup_nonneg fun z => norm_nonneg _)))
      (add_le_add le_rfl (forced_intervalIntegral_mono_upper hab.le ht hfc
        (fun r _ => Real.sqrt_nonneg _)))
      (add_nonneg (Real.sqrt_nonneg _) hfi) (Real.exp_nonneg _)
  have h₁ := (Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg zero_le_two hDt))).trans (hgen.trans hX)
  have h₂ := (Real.sqrt_le_sqrt (le_add_of_nonneg_left hEb)).trans hgenb
  linarith

/-! ### Time-weighted energy with a nonnegative source (order one, smooth slab) -/

/-- Square-root Gronwall with an extra nonnegative source `β`: if
`E' = 2J + 2L - 2D + β`, then the integrating-factor bound holds with the
initial energy augmented by `∫ₐᵇ β`. -/
private theorem forced_sqrt_energy_tail_le {a b : ℝ} (hab : a < b)
    {En D J L α f β : ℝ → ℝ} (hE : ContinuousOn En (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hβ : ContinuousOn β (Icc a b))
    (hEn : ∀ r ∈ Icc a b, 0 ≤ En r) (hDn : ∀ r ∈ Icc a b, 0 ≤ D r)
    (hαn : ∀ r ∈ Icc a b, 0 ≤ α r) (hfn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (hβn : ∀ r ∈ Icc a b, 0 ≤ β r)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt En (2 * J r + 2 * L r - 2 * D r + β r) r)
    (hJ : ∀ r ∈ Ioo a b, J r ≤ α r * En r)
    (hL : ∀ r ∈ Ioo a b, L r ≤ Real.sqrt (En r) * f r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (En t + 2 * ∫ v in a..t, D v) ≤
      Real.exp (∫ v in a..t, α v) *
        (Real.sqrt (En a + ∫ v in a..b, β v) + ∫ v in a..t, f v) := by
  have hTn (r : ℝ) (hr : r ∈ Icc a b) :
      0 ≤ (∫ v in a..b, β v) - ∫ v in a..r, β v :=
    sub_nonneg.mpr (forced_intervalIntegral_mono_upper hab.le hr hβ hβn)
  have hTc : ContinuousOn (fun r => (∫ v in a..b, β v) - ∫ v in a..r, β v) (Icc a b) :=
    continuousOn_const.sub (forced_primitive_continuousOn hab.le hβ)
  have h := forced_sqrt_energy_le
    (En := fun r => En r + ((∫ v in a..b, β v) - ∫ v in a..r, β v))
    (D := D) (J := J) (L := L) (α := α) (f := f) hab (hE.add hTc) hD hα hf
    (fun r hr => add_nonneg (hEn r hr) (hTn r hr)) hDn hαn hfn
    (fun r hr => by
      have h1 := (hd r hr).add ((forced_hasDerivAt_slabPrimitive hab.le hβ hr).const_sub
        (∫ v in a..b, β v))
      convert h1 using 1
      ring)
    (fun r hr => (hJ r hr).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hTn r (Ioo_subset_Icc_self hr)))
      (hαn r (Ioo_subset_Icc_self hr))))
    (fun r hr => (hL r hr).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hTn r (Ioo_subset_Icc_self hr))))
      (hfn r (Ioo_subset_Icc_self hr))))
    ht
  simp only [intervalIntegral.integral_same, sub_zero] at h
  calc
    Real.sqrt (En t + 2 * ∫ v in a..t, D v) ≤
        Real.sqrt (En t + ((∫ v in a..b, β v) - ∫ v in a..t, β v) +
          2 * ∫ v in a..t, D v) :=
      Real.sqrt_le_sqrt (by linarith [hTn t ht])
    _ ≤ _ := h

/-- Time-weighted (`r - a`) weighted energy for a forced one-form solution of
`∂_t u = Δ_B u + R u + G` on a smooth slab. The time-weight derivative yields the
nonnegative source `∫ K |u|²`, whose slab integral replaces the initial energy.
Generic internal helper (applied at order one with `u := ∇_B ψ`); not a source
result. -/
theorem sqrt_integral_timeWeighted_oneForm_forced_energy_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt ((t - a) * (∫ y, K t y * ‖u t y‖ ^ 2) +
      2 * ∫ r in a..t, (r - a) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      Real.exp (∫ r in a..t, ⨆ z : Torus2, ‖R r z‖) *
        (Real.sqrt (∫ r in a..b, ∫ y, K r y * ‖u r y‖ ^ 2) +
          ∫ r in a..t, Real.sqrt (r - a) * Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) := by
  let I := Icc a b
  let Gd (r : ℝ) (y : Torus2) :=
    ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let Rmap : C(I × Torus2, OneFormVal E →L[ℝ] OneFormVal E) := ⟨_, hR⟩
  have hαEq (r : ℝ) (hr : r ∈ I) : (⨆ z : Torus2, ‖R r z‖) = ‖Rmap.curry ⟨r, hr⟩‖ :=
    (ContinuousMap.norm_eq_iSup_norm (Rmap.curry ⟨r, hr⟩)).symm
  have hu₂ : ContDiffOn ℝ 2 (forcedLift u) (I ×ˢ univ) := hu.1.of_le (by simp)
  have huC : Continuous (fun q : I × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hKc : Continuous (fun q : I × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hU₁ (i : Fin 2) : ContDiffOn ℝ 1 (forcedLift (fun r y => u r y i)) (I ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn
      (hu₂.of_le one_le_two)
  have hGdc : Continuous (fun q : I × Torus2 => Gd q.1 q.2) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ =>
        (forced_continuous_rowCovD act hab hB (hU₁ i) j).norm.pow 2))
  have hSliceR (H : ℝ → Torus2 → ℝ) (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (r : ℝ) (hr : r ∈ I) : Continuous (H r) := hh.comp
    (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
  have hSliceE (H : ℝ → Torus2 → OneFormVal E)
      (hh : Continuous (fun q : I × Torus2 => H q.1 q.2))
      (r : ℝ) (hr : r ∈ I) : Continuous (H r) := hh.comp
    (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
  have hXc : ContinuousOn (fun r => ∫ y, K r y * ‖u r y‖ ^ 2) I :=
    forced_continuousOn_rowIntegral (f := fun r y => K r y * ‖u r y‖ ^ 2)
      (hKc.mul (huC.norm.pow 2))
  have hXn (r : ℝ) (hr : r ∈ I) : 0 ≤ ∫ y, K r y * ‖u r y‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hKn r hr y) (sq_nonneg _)
  have hτc : ContinuousOn (fun r : ℝ => r - a) I := (continuous_sub_right a).continuousOn
  have hJ₀ (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) ≤
        (⨆ z : Torus2, ‖R r z‖) * ∫ y, K r y * ‖u r y‖ ^ 2 := by
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    rw [← integral_const_mul]
    refine integral_mono
      ((hSliceR (fun v y => K v y * inner ℝ (u v y) (R v y (u v y)))
        (hKc.mul (huC.inner (hR.clm_apply huC))) r hrI).integrable_of_hasCompactSupport
          (.of_compactSpace _))
      (((hSliceR (fun v y => K v y * ‖u v y‖ ^ 2) (hKc.mul (huC.norm.pow 2)) r hrI).const_mul
        (⨆ z : Torus2, ‖R r z‖)).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro y
    have hOp : ‖R r y‖ ≤ ⨆ z : Torus2, ‖R r z‖ := by
      rw [hαEq r hrI]
      exact ContinuousMap.norm_coe_le_norm (Rmap.curry ⟨r, hrI⟩) y
    have hInner : inner ℝ (u r y) (R r y (u r y)) ≤
        (⨆ z : Torus2, ‖R r z‖) * ‖u r y‖ ^ 2 := calc
      _ ≤ ‖u r y‖ * ‖R r y (u r y)‖ := real_inner_le_norm _ _
      _ ≤ ‖u r y‖ * ((⨆ z : Torus2, ‖R r z‖) * ‖u r y‖) :=
        mul_le_mul_of_nonneg_left (((R r y).le_opNorm (u r y)).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    calc
      K r y * inner ℝ (u r y) (R r y (u r y)) ≤
          K r y * ((⨆ z : Torus2, ‖R r z‖) * ‖u r y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hInner (hKn r hrI y)
      _ = (⨆ z : Torus2, ‖R r z‖) * (K r y * ‖u r y‖ ^ 2) := by ring
  have hL₀ (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, K r y * inner ℝ (u r y) (G r y)) ≤
        Real.sqrt (∫ y, K r y * ‖u r y‖ ^ 2) * Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2) := by
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    exact forced_integral_weighted_inner_le (hSliceR K hKc r hrI) (hKn r hrI)
      (hSliceE u huC r hrI) (hSliceE G hG r hrI)
  have h := forced_sqrt_energy_tail_le
    (En := fun r => (r - a) * ∫ y, K r y * ‖u r y‖ ^ 2)
    (D := fun r => (r - a) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2)
    (J := fun r => (r - a) * ∫ y, K r y * inner ℝ (u r y) (R r y (u r y)))
    (L := fun r => (r - a) * ∫ y, K r y * inner ℝ (u r y) (G r y))
    (α := fun r => ⨆ z : Torus2, ‖R r z‖)
    (f := fun r => Real.sqrt (r - a) * Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2))
    (β := fun r => ∫ y, K r y * ‖u r y‖ ^ 2) hab
    (hτc.mul hXc)
    (hτc.mul (forced_continuousOn_rowIntegral (f := fun r y => K r y * Gd r y)
      (hKc.mul hGdc)))
    (forced_continuousOn_iSup_norm hR)
    ((Real.continuous_sqrt.comp_continuousOn hτc).mul
      (Real.continuous_sqrt.comp_continuousOn (forced_continuousOn_rowIntegral
        (f := fun r y => K r y * ‖G r y‖ ^ 2) (hKc.mul (hG.norm.pow 2)))))
    hXc
    (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (hXn r hr))
    (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (integral_nonneg fun y => mul_nonneg
      (hKn r hr y) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)))
    (fun r _ => Real.iSup_nonneg fun z => ContinuousLinearMap.opNorm_nonneg (R r z))
    (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hXn
    (fun r hr => by
      have h1 := ((hasDerivAt_id' r).sub_const a).mul
        (hasDerivAt_integral_weighted_oneForm_norm_sq_forced act hskew hab hB hR hG hu hK
          hKb hr)
      convert h1 using 1
      beta_reduce
      ring)
    (fun r hr => by
      beta_reduce
      have hτ : 0 ≤ r - a := sub_nonneg.mpr hr.1.le
      calc
        (r - a) * (∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) ≤
            (r - a) * ((⨆ z : Torus2, ‖R r z‖) * ∫ y, K r y * ‖u r y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hJ₀ r hr) hτ
        _ = (⨆ z : Torus2, ‖R r z‖) * ((r - a) * ∫ y, K r y * ‖u r y‖ ^ 2) := by ring)
    (fun r hr => by
      have hτ : 0 ≤ r - a := sub_nonneg.mpr hr.1.le
      calc
        (r - a) * (∫ y, K r y * inner ℝ (u r y) (G r y)) ≤
            (r - a) * (Real.sqrt (∫ y, K r y * ‖u r y‖ ^ 2) *
              Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hL₀ r hr) hτ
        _ = Real.sqrt ((r - a) * ∫ y, K r y * ‖u r y‖ ^ 2) *
            (Real.sqrt (r - a) * Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) := by
          rw [Real.sqrt_mul hτ]
          linear_combination (-(Real.sqrt (∫ y, K r y * ‖u r y‖ ^ 2) *
            Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2))) * Real.mul_self_sqrt hτ)
    ht
  simp only [sub_self, zero_mul, zero_add] at h
  exact h

/-! ### The actual curvature potential `2F_B` (order zero, smooth slab) -/

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem forced_continuous_curvature_slab (S : YMHSetting n 𝔨 V) {a b : ℝ}
    (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2) := by
  have hF (i j : Fin 2) :
      Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) :
        ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k)
          (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (j k : Fin 2) := contDiffOn_torusPartial_lift
      (f := fun r x => B r x k) hab (m := 0) (by simpa only [zero_add] using hc k) j
    have hb := (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hc i).continuousOn).clm_apply (hc j).continuousOn
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add hb
  exact continuous_pi fun i => continuous_pi (hF i)

private theorem forced_continuous_curvatureHeatPotential_slab (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => curvatureHeatPotential S act (B q.1) q.2) := by
  change Continuous (fun q : Icc a b × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B q.1) q.2))
  exact ((curvatureHeatAction act).continuous.comp
    (forced_continuous_curvature_slab S hab hB)).const_smul (2 : ℝ)

private theorem forced_covLapCurv_add_forcing_eq (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨)
    (G : ℝ → Torus2 → OneFormVal E) :
    (fun r (f : Torus2 → OneFormVal E) y => covLapCurv S act (B r) f y + G r y) =
      fun r f y => covLapOneForm act (B r) f y +
        curvatureHeatPotential S act (B r) y (f y) + G r y := by
  funext r f y
  rw [curvatureHeatPotential_apply, covLapCurv]

/-- Order-zero smooth-slab weighted energy estimate for the actual forced
curvature-coupled one-form equation `(∂_t - Δ^F_B) u = G` (`covLapCurv`, i.e.
`Δ_B + 2F_B`), against a nonnegative backward heat weight. The loss is
`exp (∫ₐᵗ sup ‖2F_B‖)` with the actual curvature potential. This is the `k = 0`
energy step behind `Yang-Mills_Global.tex` L4656–4682, not the all-orders
corollary. -/
theorem sqrt_integral_weighted_covLapCurv_forced_energy_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt ((∫ y, K t y * ‖u t y‖ ^ 2) +
      2 * ∫ r in a..t, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      Real.exp (∫ r in a..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..t, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) := by
  rw [forced_covLapCurv_add_forcing_eq S act B G] at hu
  exact sqrt_integral_weighted_oneForm_forced_energy_le
    (R := fun r y => curvatureHeatPotential S act (B r) y) act hskew hab hB
    (forced_continuous_curvatureHeatPotential_slab S act hab hB) hG hu hK hKb hKn ht

/-- Order-zero smooth-slab sup-energy plus total-dissipation bound for the actual
forced curvature-coupled one-form equation `(∂_t - Δ_B - 2F_B) u = G`
(`k = 0` energy step behind `Yang-Mills_Global.tex` L4656–4682; not the
all-orders corollary). -/
theorem sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (∫ y, K t y * ‖u t y‖ ^ 2) +
      Real.sqrt (2 * ∫ r in a..b, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      2 * (Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..b, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2))) := by
  rw [forced_covLapCurv_add_forcing_eq S act B G] at hu
  exact sqrt_weighted_oneForm_forced_sup_add_sqrt_dissipation_le
    (R := fun r y => curvatureHeatPotential S act (B r) y) act hskew hab hB
    (forced_continuous_curvatureHeatPotential_slab S act hab hB) hG hu hK hKb hKn ht

/-- The same order-zero bound on a closed slab `[a, b] ⊆ (0, T]` of an actual
Yang–Mills flow; the slab regularity of `B` is the flow's own smoothness. -/
theorem sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B) {u G : ℝ → Torus2 → OneFormVal E}
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (∫ y, K t y * ‖u t y‖ ^ 2) +
      Real.sqrt (2 * ∫ r in a..b, ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) ≤
      2 * (Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (Real.sqrt (∫ y, K a y * ‖u a y‖ ^ 2) +
          ∫ r in a..b, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2))) := by
  have hB₁ : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono fun q hq =>
      ⟨⟨ha.trans_le hq.1.1, hq.1.2.trans hbT⟩, hq.2⟩
  exact sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le S act hskew hab hB₁ hG hu
    hK hKb hKn ht

section MixedWorkEnergy

/-- TeX L4197–4210 and L6980–6985. Integrate the weighted energy inequality and
use Cauchy–Schwarz on the mixed term. Absorb the square root of the maximal
energy by Young. The dissipation at the right endpoint uses the same bound. -/
theorem sqrt_energy_sup_add_dissipation_of_mixed_work_internal
    {a b : ℝ} (hab : a < b) {e d q f h : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hh : ContinuousOn h (Icc a b))
    (hen : ∀ r ∈ Icc a b, 0 ≤ e r) (hdn : ∀ r ∈ Icc a b, 0 ≤ d r)
    (hqn : ∀ r ∈ Icc a b, 0 ≤ q r) (hfn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (hhn : ∀ r ∈ Icc a b, 0 ≤ h r)
    (hbal : ∀ r ∈ Ioo a b, ∃ e' : ℝ, HasDerivAt e e' r ∧
      e' + d r ≤ q r + 2 * f r * Real.sqrt (e r) * Real.sqrt (q r) + h r) :
    ∀ t ∈ Icc a b,
      Real.sqrt (e t) + Real.sqrt (∫ r in a..b, d r) ≤
        8 * (Real.sqrt (e a) +
          (1 + Real.sqrt (∫ r in a..b, f r ^ 2)) * Real.sqrt (∫ r in a..b, q r) +
          Real.sqrt (∫ r in a..b, h r)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ he
  let M := Real.sqrt (e m)
  let g (r : ℝ) := f r * Real.sqrt (q r)
  let R (r : ℝ) := q r + (2 * M) * g r + h r
  have hgc : ContinuousOn g (Icc a b) :=
    hf.mul (Real.continuous_sqrt.comp_continuousOn hq)
  have hRc : ContinuousOn R (Icc a b) := (hq.add (hgc.const_mul _)).add hh
  have hRn (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ R r :=
    add_nonneg (add_nonneg (hqn r hr) (mul_nonneg (by dsimp [M]; positivity)
      (mul_nonneg (hfn r hr) (Real.sqrt_nonneg _)))) (hhn r hr)
  have hM (r : ℝ) (hr : r ∈ Icc a b) : Real.sqrt (e r) ≤ M :=
    Real.sqrt_le_sqrt (hmax hr)
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      e t + (∫ r in a..t, d r) ≤ e a + ∫ r in a..b, R r := by
    let W (t : ℝ) := e t + (∫ r in a..t, d r) - ∫ r in a..t, R r
    have hWc : ContinuousOn W (Icc a b) :=
      (he.add (forced_primitive_continuousOn hab.le hd)).sub
        (forced_primitive_continuousOn hab.le hRc)
    have hWd (r : ℝ) (hr : r ∈ Ioo a b) :
        ∃ p : ℝ, HasDerivAt W p r ∧ p ≤ 0 := by
      obtain ⟨p, hp, hpd⟩ := hbal r hr
      have hr' := Ioo_subset_Icc_self hr
      refine ⟨p + d r - R r,
        (hp.add (forced_hasDerivAt_slabPrimitive hab.le hd hr)).sub
          (forced_hasDerivAt_slabPrimitive hab.le hRc hr), sub_nonpos.mpr ?_⟩
      refine hpd.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
      calc
        2 * f r * Real.sqrt (e r) * Real.sqrt (q r) =
            (2 * g r) * Real.sqrt (e r) := by dsimp [g]; ring
        _ ≤ (2 * g r) * M := mul_le_mul_of_nonneg_left (hM r hr')
          (mul_nonneg zero_le_two (mul_nonneg (hfn r hr') (Real.sqrt_nonneg _)))
        _ = (2 * M) * g r := by ring
    have hAnti : AntitoneOn W (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hWc
      · intro r hr
        rw [interior_Icc] at hr
        exact (hWd r hr).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        obtain ⟨p, hp, hp₀⟩ := hWd r hr
        rwa [hp.deriv]
    have hle := hAnti ha ht ht.1
    have hRle := forced_intervalIntegral_mono_upper hab.le ht hRc hRn
    simp only [W, intervalIntegral.integral_same, add_zero, sub_zero] at hle
    linarith
  have hgCS : (∫ r in a..b, g r) ≤ Real.sqrt (∫ r in a..b, f r ^ 2) *
      Real.sqrt (∫ r in a..b, q r) := by
    have hmem (p : ℝ → ℝ) (hp : ContinuousOn p (Icc a b)) :
        MemLp p (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      have hi := hp.intervalIntegrable_of_Icc (μ := volume) hab.le
      have hi₂ := (hp.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
      exact (memLp_two_iff_integrable_sq hi.1.aestronglyMeasurable).mpr hi₂.1
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr => hfn r (Ioc_subset_Icc_self hr)))
      (Eventually.of_forall fun r => Real.sqrt_nonneg (q r))
      (hmem f hf) (hmem (fun r => Real.sqrt (q r))
        (Real.continuous_sqrt.comp_continuousOn hq))
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
    rw [show (∫ r in Ioc a b, Real.sqrt (q r) ^ 2) = ∫ r in Ioc a b, q r by
      exact setIntegral_congr_fun measurableSet_Ioc
        (fun r hr => Real.sq_sqrt (hqn r (Ioc_subset_Icc_self hr)))] at hCS
    simpa only [intervalIntegral.integral_of_le hab.le, g] using hCS
  let F := Real.sqrt (∫ r in a..b, f r ^ 2)
  let Q := Real.sqrt (∫ r in a..b, q r)
  let H := Real.sqrt (∫ r in a..b, h r)
  let X := Real.sqrt (e a) + (1 + F) * Q + H
  have hX : 0 ≤ X := by dsimp [X, F, Q, H]; positivity
  have hX₁ : F * Q ≤ X := by
    dsimp [X, F, Q, H]
    linarith [Real.sqrt_nonneg (e a), Real.sqrt_nonneg (∫ r in a..b, q r),
      Real.sqrt_nonneg (∫ r in a..b, h r)]
  have hX₂ : e a + (∫ r in a..b, q r) + (∫ r in a..b, h r) ≤ X ^ 2 := by
    have hs : Real.sqrt (e a) + Q + H ≤ X := by
      dsimp only [X]
      nlinarith only [mul_nonneg (Real.sqrt_nonneg (∫ r in a..b, f r ^ 2))
        (Real.sqrt_nonneg (∫ r in a..b, q r)), show 0 ≤ F * Q by
          dsimp [F, Q]; positivity]
    have hp : (Real.sqrt (e a) + Q + H) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ (by dsimp [Q, H]; positivity) hs 2
    have hsum : e a + (∫ r in a..b, q r) + (∫ r in a..b, h r) ≤
        (Real.sqrt (e a) + Q + H) ^ 2 := by
      dsimp only [Q, H]
      nlinarith only [Real.sq_sqrt (hen a ha),
        Real.sq_sqrt (intervalIntegral.integral_nonneg (μ := volume) hab.le hqn),
        Real.sq_sqrt (intervalIntegral.integral_nonneg (μ := volume) hab.le hhn),
        mul_nonneg (Real.sqrt_nonneg (e a)) (Real.sqrt_nonneg (∫ r in a..b, q r)),
        mul_nonneg (Real.sqrt_nonneg (e a)) (Real.sqrt_nonneg (∫ r in a..b, h r)),
        mul_nonneg (Real.sqrt_nonneg (∫ r in a..b, q r))
          (Real.sqrt_nonneg (∫ r in a..b, h r))]
    exact hsum.trans hp
  have hR : e a + (∫ r in a..b, R r) ≤ X ^ 2 + 2 * M * X := by
    have hg := mul_le_mul_of_nonneg_left (hgCS.trans hX₁) (show 0 ≤ 2 * M by
      dsimp [M]; positivity)
    have hi : (∫ r in a..b, R r) = (∫ r in a..b, q r) +
        (2 * M) * (∫ r in a..b, g r) + ∫ r in a..b, h r := calc
      _ = (∫ r in a..b, q r + (2 * M) * g r) + ∫ r in a..b, h r :=
        intervalIntegral.integral_add
          ((hq.add (hgc.const_mul (2 * M))).intervalIntegrable_of_Icc hab.le)
          (hh.intervalIntegrable_of_Icc hab.le)
      _ = _ := by
        congr 1
        calc
          _ = (∫ r in a..b, q r) + ∫ r in a..b, (2 * M) * g r :=
            intervalIntegral.integral_add (hq.intervalIntegrable_of_Icc hab.le)
              ((hgc.const_mul (2 * M)).intervalIntegrable_of_Icc hab.le)
          _ = _ := by rw [intervalIntegral.integral_const_mul]
    linarith only [hg, hX₂, hi]
  have hM₀ : 0 ≤ M := Real.sqrt_nonneg _
  have hMle : M ≤ 3 * X := by
    have h := (hbound m hm).trans hR
    have hdi : 0 ≤ ∫ r in a..m, d r := intervalIntegral.integral_nonneg hm.1
      (fun r hr => hdn r ⟨hr.1, hr.2.trans hm.2⟩)
    have hsq : M ^ 2 = e m := Real.sq_sqrt (hen m hm)
    by_contra! hlt
    have hp : 0 < (M + X) * (M - 3 * X) :=
      mul_pos (by linarith only [hX, hlt]) (sub_pos.mpr hlt)
    nlinarith only [h, hdi, hsq, hp, mul_nonneg hX hX]
  have hD : Real.sqrt (∫ r in a..b, d r) ≤ 3 * X := by
    have h := (hbound b hb).trans hR
    have hmx := mul_le_mul_of_nonneg_right hMle hX
    rw [← Real.sqrt_sq (show 0 ≤ 3 * X by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith only [h, hen b hb, hmx, mul_nonneg hX hX]
  intro t ht
  change Real.sqrt (e t) + Real.sqrt (∫ r in a..b, d r) ≤ 8 * X
  linarith only [(hM t ht).trans hMle, hD, hX]

end MixedWorkEnergy

end YangMillsGlobal.Proofs
