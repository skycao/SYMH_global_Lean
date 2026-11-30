/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.TemporalGauge
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Banach

import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.CompactOpen

/-!
# Dependence of linear evolution on its coefficient

The Volterra operator on continuous curves depends continuously and linearly on
its coefficient. Its resolvent exists on arbitrary compact time slabs, without
a smallness condition. Inverting this operator gives smooth dependence on the
coefficient in the uniform norm.
-/

public section

universe u

namespace YangMillsGlobal.TemporalGauge

open Set Function MeasureTheory intervalIntegral
open scoped Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- Constant extension past the two time endpoints. -/
@[expose] noncomputable def extendCurve (hab : a ≤ b) (u : C(Icc a b, E)) : ℝ → E :=
  fun t => u (projIcc a b hab t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_extendCurve (hab : a ≤ b) (u : C(Icc a b, E)) :
    Continuous (extendCurve hab u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem extendCurve_of_mem (hab : a ≤ b) (u : C(Icc a b, E))
    {t : ℝ} (ht : t ∈ Icc a b) : extendCurve hab u t = u ⟨t, ht⟩ := by
  simp [extendCurve, projIcc_of_mem hab ht]

@[expose] noncomputable def primitiveCurve (hab : a ≤ b) (u : C(Icc a b, E)) :
    C(Icc a b, E) where
  toFun t := ∫ s in a..t.1, extendCurve hab u s
  continuous_toFun :=
    (continuous_primitive (fun c d => (continuous_extendCurve hab u).intervalIntegrable c d) a).comp
      continuous_subtype_val

omit [CompleteSpace E] in
theorem norm_primitiveCurve_le (hab : a ≤ b) (u : C(Icc a b, E)) :
    ‖primitiveCurve hab u‖ ≤ (b - a) * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ s in a..t.1, extendCurve hab u s‖ ≤ _
  calc
    _ ≤ ‖u‖ * |t.1 - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => u.norm_coe_le_norm (projIcc a b hab s))
    _ ≤ (b - a) * ‖u‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1), mul_comm ‖u‖]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 a) (norm_nonneg _)

/-- Time integration on the Banach space of continuous curves. -/
@[expose] noncomputable def primitiveCLM (hab : a ≤ b) :
    C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := primitiveCurve hab
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add
          ((continuous_extendCurve hab u).intervalIntegrable a t.1)
          ((continuous_extendCurve hab v).intervalIntegrable a t.1)
      map_smul' := by
        intro c u
        ext t
        exact intervalIntegral.integral_smul c (extendCurve hab u) }
    (b - a) (norm_primitiveCurve_le hab)

omit [CompleteSpace E] in
@[simp] theorem primitiveCLM_apply (hab : a ≤ b) (u : C(Icc a b, E)) (t : Icc a b) :
    primitiveCLM hab u t = ∫ s in a..t.1, extendCurve hab u s := rfl

/-- Pointwise application of a continuous family of operators to a continuous
curve, as a continuous bilinear map. -/
@[expose] noncomputable def curveApply :
    C(Icc a b, E →L[ℝ] E) →L[ℝ] C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  (LinearMap.mk₂ ℝ
    (fun (A : C(Icc a b, E →L[ℝ] E)) (u : C(Icc a b, E)) =>
      (⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩ : C(Icc a b, E)))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)).mkContinuous₂ 1 (by
      intro A u
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      calc
        ‖A t (u t)‖ ≤ ‖A t‖ * ‖u t‖ := (A t).le_opNorm _
        _ ≤ 1 * ‖A‖ * ‖u‖ := by
          rw [one_mul]
          exact mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t)
            (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace E] in
@[simp] theorem curveApply_apply (A : C(Icc a b, E →L[ℝ] E))
    (u : C(Icc a b, E)) (t : Icc a b) : curveApply A u t = A t (u t) := rfl

/-- The Volterra operator `u ↦ ∫ A(s)u(s) ds`, continuous and linear also in `A`. -/
@[expose] noncomputable def volterraCLM (hab : a ≤ b) :
    C(Icc a b, E →L[ℝ] E) →L[ℝ] C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  ((ContinuousLinearMap.compL ℝ _ _ _) (primitiveCLM hab)).comp curveApply

omit [CompleteSpace E] in
@[simp] theorem volterraCLM_apply (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E))
    (u : C(Icc a b, E)) (t : Icc a b) :
    volterraCLM hab A u t = ∫ s in a..t.1,
      A (projIcc a b hab s) (u (projIcc a b hab s)) := rfl

/-- Differentiating an integral curve includes the endpoint within derivatives. -/
theorem hasDerivWithinAt_primitiveCLM (hab : a ≤ b) (u : C(Icc a b, E))
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (extendCurve hab (primitiveCLM hab u)) (u ⟨t, ht⟩) (Icc a b) t := by
  have hd := ODE.hasDerivWithinAt_picard_Icc (f := fun s (_ : E) => extendCurve hab u s)
    (α := fun _ => (0 : E)) (u := univ) ⟨le_rfl, hab⟩
    (by exact ((continuous_extendCurve hab u).comp continuous_fst).continuousOn)
    continuousOn_const (fun _ _ => mem_univ _) 0 ht
  rw [extendCurve_of_mem hab u ht] at hd
  apply hd.congr_of_mem _ ht
  intro s hs
  simp [extendCurve_of_mem hab _ hs, ODE.picard]

theorem hasDerivWithinAt_volterraCLM (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E))
    (u : C(Icc a b, E)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (extendCurve hab (volterraCLM hab A u))
      (A ⟨t, ht⟩ (u ⟨t, ht⟩)) (Icc a b) t :=
  hasDerivWithinAt_primitiveCLM hab (curveApply A u) t ht

private theorem eq_zero_of_eq_volterra (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E))
    (u : C(Icc a b, E)) (hu : u = volterraCLM hab A u) : u = 0 := by
  have hdu (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (extendCurve hab u)
        (extendCurve hab A t (extendCurve hab u t)) (Icc a b) t := by
    have hd := hasDerivWithinAt_volterraCLM hab A u t ht
    rw [← hu] at hd
    simpa only [extendCurve_of_mem hab A ht, extendCurve_of_mem hab u ht] using hd
  have ha : extendCurve hab u a = 0 := by
    rw [extendCurve_of_mem hab u ⟨le_rfl, hab⟩]
    have h := congrArg (fun v : C(Icc a b, E) => v ⟨a, le_rfl, hab⟩) hu
    simpa only [volterraCLM_apply, integral_same] using h
  have heq := linearODE_Icc_unique (extendCurve hab A)
    (continuous_extendCurve hab A).continuousOn (extendCurve hab u) (fun _ => 0) hdu
    (by simpa using fun t (_ : t ∈ Icc a b) => hasDerivWithinAt_const t (Icc a b) (0 : E)) ha
  ext t
  simpa only [extendCurve_of_mem hab u t.2, ContinuousMap.zero_apply] using heq t.2

private theorem one_sub_volterra_injective (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) :
    Function.Injective ((1 : C(Icc a b, E) →L[ℝ] C(Icc a b, E)) - volterraCLM hab A) := by
  intro u v huv
  have hdiff : ((1 : C(Icc a b, E) →L[ℝ] C(Icc a b, E)) - volterraCLM hab A) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have heq : u - v = volterraCLM hab A (u - v) := by
    exact sub_eq_zero.mp hdiff
  exact sub_eq_zero.mp (eq_zero_of_eq_volterra hab A (u - v) heq)

private theorem one_sub_volterra_surjective (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) :
    Function.Surjective ((1 : C(Icc a b, E) →L[ℝ] C(Icc a b, E)) - volterraCLM hab A) := by
  intro v
  let f := curveApply A v
  obtain ⟨y, hya, hy⟩ := exists_forcedLinearODE_Icc hab (extendCurve hab A)
    (continuous_extendCurve hab A).continuousOn (extendCurve hab f)
    (continuous_extendCurve hab f).continuousOn 0
  let yc : C(Icc a b, E) := ⟨fun t => y t.1, (HasDerivWithinAt.continuousOn hy).domRestrict⟩
  have hprimitive (t : Icc a b) : volterraCLM hab A (yc + v) t = y t.1 := by
    rw [volterraCLM_apply]
    have hint : IntervalIntegrable
        (fun s => extendCurve hab A s (y s) + extendCurve hab f s) volume a t.1 :=
      ((((continuous_extendCurve hab A).continuousOn.clm_apply
        (HasDerivWithinAt.continuousOn hy)).add
        (continuous_extendCurve hab f).continuousOn).mono
        (uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
      ((HasDerivWithinAt.continuousOn hy).mono (Icc_subset_Icc_right t.2.2))
      (fun s hs => (hy s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) t.2.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 t.2.2))) hint
    rw [hya, sub_zero] at hftc
    rw [← hftc]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2 hs
    simp only [projIcc_of_mem hab hs', ContinuousMap.add_apply, yc,
      extendCurve_of_mem hab A hs', extendCurve_of_mem hab f hs', f,
      curveApply_apply, map_add]
    rfl
  refine ⟨yc + v, ?_⟩
  ext t
  change (yc + v) t - volterraCLM hab A (yc + v) t = v t
  rw [hprimitive]
  change y t.1 + v t - y t.1 = v t
  exact add_sub_cancel_left _ _

/-- Every Volterra resolvent on a compact slab exists, regardless of the norm of
the coefficient or the length of the slab. -/
theorem isUnit_one_sub_volterraCLM (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) :
    IsUnit (1 - volterraCLM hab A) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨one_sub_volterra_injective hab A, one_sub_volterra_surjective hab A⟩

/-- Resolvent of the Volterra operator. -/
@[expose] noncomputable def volterraResolvent (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  Ring.inverse (1 - volterraCLM hab A)

/-- The resolvent depends analytically on the continuous coefficient in the
uniform norm, on an arbitrary fixed compact slab. -/
theorem analyticAt_volterraResolvent (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) :
    AnalyticAt ℝ (volterraResolvent hab) A := by
  have hinv : AnalyticAt ℝ Ring.inverse (1 - volterraCLM hab A) := by
    simpa only [IsUnit.unit_spec] using
      (analyticAt_inverse (𝕜 := ℝ) (isUnit_one_sub_volterraCLM hab A).unit)
  have hlin : AnalyticAt ℝ (fun B : C(Icc a b, E →L[ℝ] E) => 1 - volterraCLM hab B) A :=
    analyticAt_const.sub ((volterraCLM hab).analyticAt A)
  exact hinv.comp (f := fun B : C(Icc a b, E →L[ℝ] E) => 1 - volterraCLM hab B) hlin

theorem contDiff_volterraResolvent (hab : a ≤ b) {m : WithTop ℕ∞} :
    ContDiff ℝ m (volterraResolvent (E := E) hab) :=
  contDiff_iff_contDiffAt.mpr fun A => (analyticAt_volterraResolvent hab A).contDiffAt

/-- Solution of a Volterra equation with an arbitrary continuous right-hand
side. -/
@[expose] noncomputable def solveVolterra (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) (v : C(Icc a b, E)) : C(Icc a b, E) :=
  volterraResolvent hab A v

theorem one_sub_volterra_solveVolterra (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) (v : C(Icc a b, E)) :
    (1 - volterraCLM hab A) (solveVolterra hab A v) = v := by
  have h := Ring.mul_inverse_cancel (1 - volterraCLM hab A) (isUnit_one_sub_volterraCLM hab A)
  exact congrArg (fun L : C(Icc a b, E) →L[ℝ] C(Icc a b, E) => L v) h

theorem solveVolterra_eq (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) (v : C(Icc a b, E)) :
    solveVolterra hab A v = v + volterraCLM hab A (solveVolterra hab A v) := by
  have h := one_sub_volterra_solveVolterra hab A v
  exact sub_eq_iff_eq_add.mp h

/-- The solution path is smooth jointly in the coefficient path and the
continuous right-hand side. -/
theorem contDiff_solveVolterra (hab : a ≤ b) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z : C(Icc a b, E →L[ℝ] E) × C(Icc a b, E) =>
      solveVolterra hab z.1 z.2) :=
  (contDiff_volterraResolvent hab |>.comp contDiff_fst).clm_apply contDiff_snd

/-- The evolution path selected by the Volterra resolvent. -/
@[expose] noncomputable def linearSolution (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) (x : E) : C(Icc a b, E) :=
  solveVolterra hab A (ContinuousMap.const (Icc a b) x)

theorem linearSolution_initial (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) (x : E) :
    linearSolution hab A x ⟨a, le_rfl, hab⟩ = x := by
  have h := congrArg (fun v : C(Icc a b, E) => v ⟨a, le_rfl, hab⟩)
    (solveVolterra_eq hab A (ContinuousMap.const (Icc a b) x))
  simpa only [linearSolution, ContinuousMap.add_apply, ContinuousMap.const_apply, volterraCLM_apply,
    integral_same, add_zero] using h

theorem hasDerivWithinAt_linearSolution (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (extendCurve hab (linearSolution hab A x))
      (A ⟨t, ht⟩ (linearSolution hab A x ⟨t, ht⟩)) (Icc a b) t := by
  have hd := (hasDerivWithinAt_const t (Icc a b) x).add
    (hasDerivWithinAt_volterraCLM hab A (linearSolution hab A x) t ht)
  simp only [zero_add] at hd
  apply hd.congr_of_mem _ ht
  intro s hs
  simp only [Pi.add_apply]
  rw [extendCurve_of_mem hab _ hs, extendCurve_of_mem hab _ hs]
  simpa only [linearSolution, ContinuousMap.add_apply, ContinuousMap.const_apply] using
    congrArg (fun v : C(Icc a b, E) => v ⟨s, hs⟩)
      (solveVolterra_eq hab A (ContinuousMap.const (Icc a b) x))

/-- Smooth dependence of the ODE solution on its entire coefficient path and
its initial value, in the uniform norm on the fixed time interval. -/
theorem contDiff_linearSolution (hab : a ≤ b) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z : C(Icc a b, E →L[ℝ] E) × E => linearSolution hab z.1 z.2) := by
  have hconst : ContDiff ℝ m (fun z : C(Icc a b, E →L[ℝ] E) × E =>
      ContinuousMap.const (Icc a b) z.2) :=
    (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E)).contDiff.comp contDiff_snd
  have hR : ContDiff ℝ m (fun z : C(Icc a b, E →L[ℝ] E) × E =>
      volterraResolvent hab z.1) := (contDiff_volterraResolvent hab).comp contDiff_fst
  change ContDiff ℝ m (fun z : C(Icc a b, E →L[ℝ] E) × E =>
    volterraResolvent hab z.1 (ContinuousMap.const (Icc a b) z.2))
  exact hR.clm_apply hconst

section Curry

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Interchange a continuous time curve of linear maps with its linear parameter
argument. -/
@[expose] noncomputable def curryDerivativeCLM :
    C(Icc a b, P →L[ℝ] E) →L[ℝ] P →L[ℝ] C(Icc a b, E) :=
  (LinearMap.mk₂ ℝ
    (fun (D : C(Icc a b, P →L[ℝ] E)) (v : P) =>
      (⟨fun t => D t v, D.continuous.clm_apply continuous_const⟩ : C(Icc a b, E)))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)).mkContinuous₂ 1 (by
      intro D v
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      calc
        ‖D t v‖ ≤ ‖D t‖ * ‖v‖ := (D t).le_opNorm v
        _ ≤ 1 * ‖D‖ * ‖v‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg _))

omit [CompleteSpace E] in
@[simp] theorem curryDerivativeCLM_apply (D : C(Icc a b, P →L[ℝ] E))
    (v : P) (t : Icc a b) : curryDerivativeCLM D v t = D t v := rfl

omit [CompleteSpace E] in
/-- Pointwise parameter derivatives that vary continuously in the uniform norm
give the Fréchet derivative of the continuous-curve-valued map. -/
theorem hasFDerivAt_curve_of_pointwise (f : P → C(Icc a b, E))
    (D : P → C(Icc a b, P →L[ℝ] E)) (p : P)
    (hD : ContinuousAt D p)
    (hder : ∀ q t, HasFDerivAt (fun r => f r t) (D q t) q) :
    HasFDerivAt f (curryDerivativeCLM (D p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hD (Metric.ball_mem_nhds (D p) hc))
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro t
  have hbound (r : P) (hr : r ∈ Metric.ball p δ) : ‖D r t - D p t‖ ≤ c := by
    calc
      _ ≤ ‖D r - D p‖ := by
        simpa only [ContinuousMap.sub_apply] using (D r - D p).norm_coe_le_norm t
      _ ≤ c := le_of_lt (by
        simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hball hr)
  have hmean := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun r (_ : r ∈ Metric.ball p δ) => (hder r t).hasFDerivWithinAt) hbound
    (Metric.mem_ball_self hδ) hq
  simpa only [ContinuousMap.sub_apply, curryDerivativeCLM_apply] using hmean

/-- A jointly continuous field, viewed as a parameterized continuous time
curve. -/
@[expose] noncomputable def curryTimeCurve (f : P × ℝ → E)
    (hf : ContinuousOn f (univ ×ˢ Icc a b)) : P → C(Icc a b, E) :=
  fun p => ⟨fun t => f (p, t.1), hf.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun t => ⟨mem_univ _, t.2⟩)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ P] in
@[simp] theorem curryTimeCurve_apply (f : P × ℝ → E)
    (hf : ContinuousOn f (univ ×ˢ Icc a b)) (p : P) (t : Icc a b) :
    curryTimeCurve f hf p t = f (p, t.1) := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ P] in
theorem continuous_curryTimeCurve (f : P × ℝ → E)
    (hf : ContinuousOn f (univ ×ˢ Icc a b)) : Continuous (curryTimeCurve f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun z => ⟨mem_univ _, z.2.2⟩)

/-- Smooth currying on a compact time slab. Joint smoothness within the slab
implies smoothness into the uniform Banach space of continuous time curves. -/
theorem contDiff_curryTimeCurve_nat (hab : a < b) (m : ℕ) (f : P × ℝ → E)
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc a b)) :
    ContDiff ℝ m (curryTimeCurve f hf.continuousOn) := by
  induction m generalizing E with
  | zero => exact (contDiff_zero).mpr (continuous_curryTimeCurve f hf.continuousOn)
  | succ m ih =>
    let slab : Set (P × ℝ) := univ ×ˢ Icc a b
    have hslab : UniqueDiffOn ℝ slab := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
    let G : P × ℝ → P →L[ℝ] E := fun z =>
      (fderivWithin ℝ f slab z).comp (ContinuousLinearMap.inl ℝ P ℝ)
    have hG : ContDiffOn ℝ m G slab :=
      (hf.fderivWithin hslab (by simp)).clm_comp contDiffOn_const
    let cG := curryTimeCurve G hG.continuousOn
    have hcG : ContDiff ℝ m cG := ih G hG
    have hdcG : ContDiff ℝ m (fun p => curryDerivativeCLM (cG p)) := by
      simpa only [Function.comp_def] using
        (curryDerivativeCLM (a := a) (b := b) (P := P) (E := E)).contDiff.comp hcG
    apply (contDiff_succ_iff_hasFDerivAt (n := m)).mpr
    refine ⟨fun p => curryDerivativeCLM (cG p), hdcG, fun p => ?_⟩
    apply hasFDerivAt_curve_of_pointwise _ cG p
      (continuous_curryTimeCurve G hG.continuousOn).continuousAt
    intro q t
    have hd : HasFDerivWithinAt f (fderivWithin ℝ f slab (q, t.1)) slab (q, t.1) :=
      (hf.differentiableOn (by simp) (q, t.1) ⟨mem_univ _, t.2⟩).hasFDerivWithinAt
    have hsec : HasFDerivAt (fun r : P => (r, t.1)) (ContinuousLinearMap.inl ℝ P ℝ) q := by
      simpa only [ContinuousLinearMap.inl, id_eq] using
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const t.1 q)
    simpa only [Function.comp_def, curryTimeCurve_apply, G, cG] using
      hd.comp_hasFDerivAt q hsec (Filter.Eventually.of_forall fun r : P =>
        (show (r, t.1) ∈ slab from ⟨mem_univ _, t.2⟩))

theorem contDiff_curryTimeCurve (hab : a < b) {m : ℕ∞} (f : P × ℝ → E)
    (hf : ContDiffOn ℝ m f (univ ×ˢ Icc a b)) :
    ContDiff ℝ m (curryTimeCurve f hf.continuousOn) := by
  rw [contDiff_iff_forall_nat_le]
  intro k hk
  exact contDiff_curryTimeCurve_nat hab k f (hf.of_le (by exact_mod_cast hk))

/-- Parameterized linear evolution obtained directly from the joint coefficient
on the compact slab. -/
@[expose] noncomputable def parameterLinearSolution (hab : a ≤ b)
    (A : P × ℝ → E →L[ℝ] E) (hA : ContinuousOn A (univ ×ˢ Icc a b))
    (x : P → E) : P → C(Icc a b, E) :=
  fun p => linearSolution hab (curryTimeCurve A hA p) (x p)

/-- Joint smoothness of the coefficient yields parameter smoothness of the
solution in the uniform norm, including both time endpoints. -/
theorem contDiff_parameterLinearSolution (hab : a < b) {m : ℕ∞}
    (A : P × ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ m A (univ ×ˢ Icc a b))
    (x : P → E) (hx : ContDiff ℝ m x) :
    ContDiff ℝ m (parameterLinearSolution hab.le A hA.continuousOn x) := by
  have hpair : ContDiff ℝ m (fun p => (curryTimeCurve A hA.continuousOn p, x p)) :=
    (contDiff_curryTimeCurve hab A hA).prodMk hx
  change ContDiff ℝ m (fun p => linearSolution hab.le (curryTimeCurve A hA.continuousOn p) (x p))
  simpa only [Function.comp_def] using
    (contDiff_linearSolution (E := E) hab.le (m := (m : WithTop ℕ∞))).comp hpair

/-- Every time slice has the same spatial smoothness as the joint coefficient
and initial datum. -/
theorem contDiff_parameterLinearSolution_slice (hab : a < b) {m : ℕ∞}
    (A : P × ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ m A (univ ×ˢ Icc a b))
    (x : P → E) (hx : ContDiff ℝ m x) (t : Icc a b) :
    ContDiff ℝ m (fun p => parameterLinearSolution hab.le A hA.continuousOn x p t) := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    (ContinuousMap.evalCLM ℝ t : C(Icc a b, E) →L[ℝ] E).contDiff.comp
      (contDiff_parameterLinearSolution hab A hA x hx)

omit [NormedSpace ℝ P] in
theorem parameterLinearSolution_initial (hab : a ≤ b)
    (A : P × ℝ → E →L[ℝ] E) (hA : ContinuousOn A (univ ×ˢ Icc a b))
    (x : P → E) (p : P) :
    parameterLinearSolution hab A hA x p ⟨a, le_rfl, hab⟩ = x p :=
  linearSolution_initial hab (curryTimeCurve A hA p) (x p)

omit [NormedSpace ℝ P] in
theorem hasDerivWithinAt_parameterLinearSolution (hab : a ≤ b)
    (A : P × ℝ → E →L[ℝ] E) (hA : ContinuousOn A (univ ×ˢ Icc a b))
    (x : P → E) (p : P) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (extendCurve hab (parameterLinearSolution hab A hA x p))
      (A (p, t) (parameterLinearSolution hab A hA x p ⟨t, ht⟩)) (Icc a b) t :=
  hasDerivWithinAt_linearSolution hab (curryTimeCurve A hA p) (x p) t ht

omit [CompleteSpace E] [NormedSpace ℝ P] in
/-- Equal coefficient curves and initial values give equal parameter slices.
In particular every spatial period of the data is inherited by the evolution. -/
theorem parameterLinearSolution_eq_of_coeff_eq (hab : a ≤ b)
    (A : P × ℝ → E →L[ℝ] E) (hA : ContinuousOn A (univ ×ˢ Icc a b))
    (x : P → E) (p q : P) (hcoeff : ∀ t ∈ Icc a b, A (p, t) = A (q, t))
    (hinit : x p = x q) :
    parameterLinearSolution hab A hA x p = parameterLinearSolution hab A hA x q := by
  have hc : curryTimeCurve A hA p = curryTimeCurve A hA q := by
    apply ContinuousMap.ext
    intro t
    exact hcoeff t.1 t.2
  change linearSolution hab (curryTimeCurve A hA p) (x p) =
    linearSolution hab (curryTimeCurve A hA q) (x q)
  rw [hc, hinit]

/-- The resulting parameterized solution is jointly continuous in parameter
and time, even after constant extension past the time endpoints. -/
theorem continuous_parameterLinearSolution (hab : a < b) {m : ℕ∞}
    (A : P × ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ m A (univ ×ˢ Icc a b))
    (x : P → E) (hx : ContDiff ℝ m x) :
    Continuous (fun z : P × ℝ =>
      extendCurve hab.le (parameterLinearSolution hab.le A hA.continuousOn x z.1) z.2) :=
  ((contDiff_parameterLinearSolution hab A hA x hx).continuous.comp continuous_fst).eval
    (continuous_projIcc.comp continuous_snd)

end Curry

end YangMillsGlobal.TemporalGauge

end
