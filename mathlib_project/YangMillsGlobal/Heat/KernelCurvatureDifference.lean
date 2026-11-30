/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.DiamagneticComparison
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # The curvature correction to the scalar heat kernel on one-forms -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar operator acting in each component of an (E)-valued
one-form. -/
@[expose] noncomputable def oneFormHeatKernel :
    (E →L[ℝ] E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
  (LinearMap.mk
    { toFun := fun L =>
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => L.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i))
      map_add' := fun L M => by ext u i; rfl }
    (fun c L => by ext u i; rfl)).toContinuousLinearMap

theorem oneFormHeatKernel_apply (L : E →L[ℝ] E) (u : OneFormVal E) (i : Fin 2) :
    oneFormHeatKernel L u i = L (u i) := rfl

theorem norm_oneFormHeatKernel_le (L : E →L[ℝ] E) : ‖oneFormHeatKernel L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [oneFormHeatKernel_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (u i)) 2

namespace Proofs

/-- Spatial supremum of the exact curvature potential. -/
@[expose] noncomputable def curvatureKernelPotentialSup
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (r : ℝ) : ℝ :=
  ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖

/-- The spatial integral of the signed Duhamel term at intermediate time
(r). Its order is terminal scalar propagation, curvature potential, and
initial curvature-coupled propagation. -/
@[expose] noncomputable def curvatureKernelDuhamelIntegrand
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨)
    (p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E)
    (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) (r : ℝ) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  ∫ z, (oneFormHeatKernel (p r z t x)).comp
    ((curvatureHeatPotential S act (B r) z).comp (q s y r z))

private noncomputable abbrev differenceLift {W : Type*} (u : ℝ → Torus2 → W)
    (v : ℝ × (Fin 2 → ℝ)) : W := u v.1 (torusProj v.2)

private theorem kernel_row_lift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {L : ℝ → (Torus2 → W) → Torus2 → W}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W} {a b t T : ℝ}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hbt : b < t) (ht : t ≤ T) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift (fun r z => p r z t x)) (Icc a b ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  exact hp.1.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
    (contDiff_const.prodMk contDiff_const))).contDiffOn
    (fun _ hr => ⟨ha.trans_le hr.1.1, hr.1.2.trans_lt hbt, ht⟩)

private theorem kernel_column_lift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {L : ℝ → (Torus2 → W) → Torus2 → W}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W} {s a b T : ℝ}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hsa : s < a) (hb : b ≤ T) (y : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift (fun r z => p s y r z)) (Icc a b ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  exact hp.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_fst.prodMk contDiff_snd))).contDiffOn
    (fun _ hr => ⟨hs, hsa.trans_le hr.1.1, hr.1.2.trans hb⟩)

private theorem continuous_curvatureKernelPotential {a b : ℝ} (hab : a < b)
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a b ×ˢ univ)) :
    Continuous (fun v : Icc a b × Torus2 => curvatureHeatPotential S act (B v.1) v.2) := by
  have hF : Continuous (fun v : Icc a b × Torus2 => curvature S (B v.1) v.2) := by
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    exact continuous_torusLift_slab (f := fun r z => curvature S (B r) z i j)
      (contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB) i j).continuousOn
  exact ((curvatureHeatAction act).continuous.comp hF).const_smul (2 : ℝ)

private theorem curvatureKernelPotentialSup_spec {s t : ℝ} (hst : s < t)
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ)) :
    ContinuousOn (curvatureKernelPotentialSup S act B) (Icc s t) ∧
      ∀ r ∈ Icc s t, ∀ z, ‖curvatureHeatPotential S act (B r) z‖ ≤
        curvatureKernelPotentialSup S act B r := by
  let C : C(Icc s t × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
    ⟨_, continuous_curvatureKernelPotential hst S act hB⟩
  have hC (r : Icc s t) : ‖C.curry r‖ = curvatureKernelPotentialSup S act B r :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s t => curvatureKernelPotentialSup S act B r)
    rw [show (fun r : Icc s t => curvatureKernelPotentialSup S act B r) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hC r).symm)]
    exact C.curry.continuous.norm
  · rw [← hC ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) z

private theorem flat_curvature_kernel_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

private theorem duhamel_kernel_slab_continuous
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s a b t T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hbt : b < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a b ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    Continuous (fun v : Icc a b × Torus2 => (oneFormHeatKernel (p v.1 v.2 t x)).comp
      ((curvatureHeatPotential S act (B v.1) v.2).comp (q s y v.1 v.2))) := by
  have hP := continuous_torusLift_slab (f := fun r z => p r z t x)
    (kernel_row_lift (show IsFundamentalSolOn _ _ _ from hp) (hs.trans hsa) hbt ht x).continuousOn
  have hQ := continuous_torusLift_slab (f := fun r z => q s y r z)
    (kernel_column_lift (show IsFundamentalSolOn _ _ _ from hq) hs hsa (hbt.le.trans ht)
      y).continuousOn
  exact (oneFormHeatKernel.continuous.comp hP).clm_comp
    ((continuous_curvatureKernelPotential hab S act hB).clm_comp hQ)

private theorem continuousOn_curvatureKernelDuhamelIntegrand
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} (hs : 0 < s) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    ContinuousOn (curvatureKernelDuhamelIntegrand S act B p q s y t x) (Ioo s t) := by
  intro r hr
  obtain ⟨a, hsa, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hbt⟩ := exists_between hr.2
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨(hs.trans hsa).trans_le h.1.1, h.1.2.trans (hbt.le.trans ht)⟩, h.2⟩)
  have hc := duhamel_kernel_slab_continuous S act hs hsa (har.trans hrb) hbt ht hBs hp hq y x
  have hF : ContinuousOn (curvatureKernelDuhamelIntegrand S act B p q s y t x) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ∫ z, (oneFormHeatKernel (p r z t x)).comp
      ((curvatureHeatPotential S act (B r) z).comp (q s y r z)))
    simpa only [curvatureKernelDuhamelIntegrand, setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2)) hc
        (s := univ) isCompact_univ
  exact ((hF r ⟨har.le, hrb.le⟩).continuousAt (Icc_mem_nhds har hrb)).continuousWithinAt

private theorem norm_curvatureKernelDuhamelIntegrand_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s r t T : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    ‖curvatureKernelDuhamelIntegrand S act B p q s y t x r‖ ≤
      (Real.exp (∫ u in s..t, curvatureKernelPotentialSup S act B u) *
        torusHeatKernel (t - s) (x - y)) * curvatureKernelPotentialSup S act B r := by
  let θ := curvatureKernelPotentialSup S act B
  let I := ∫ u in s..t, θ u
  let A (z : Torus2) := oneFormHeatKernel (p r z t x)
  let V (z : Torus2) := curvatureHeatPotential S act (B r) z
  let Q (z : Torus2) := q s y r z
  let K₁ (z : Torus2) := torusHeatKernel (t - r) (x - z)
  let K₂ (z : Torus2) := torusHeatKernel (r - s) (z - y)
  have hst := hsr.trans hrt
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hθ := curvatureKernelPotentialSup_spec hst S act hBs
  have hθn (u : ℝ) (hu : u ∈ Icc s t) : 0 ≤ θ u :=
    (norm_nonneg _).trans (hθ.2 u hu 0)
  have hI : (∫ u in s..r, θ u) ≤ I := by
    refine intervalIntegral.integral_mono_interval le_rfl hsr.le hrt.le ?_
      (hθ.1.intervalIntegrable_of_Icc (μ := volume) hst.le)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hθn u (Ioc_subset_Icc_self hu)
  have hA (z : Torus2) : ‖A z‖ ≤ K₁ z :=
    (norm_oneFormHeatKernel_le _).trans
      (norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp (hs.trans hsr) hrt ht
        (fun u hu => (contDiff_torusLift_slice (f := B) hB.1
          ⟨(hs.trans hsr).trans hu.1, hu.2.le.trans ht⟩).of_le (by simp)) z x)
  have hQ (z : Torus2) : ‖Q z‖ ≤ Real.exp I * K₂ z := by
    refine (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew (hB.1.of_le (by simp))
      hq hs hsr (hrt.le.trans ht) y z).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hI)
      (torusHeatKernel_pos (sub_pos.mpr hsr) _).le
  have hV (z : Torus2) : ‖V z‖ ≤ θ r := hθ.2 r ⟨hsr.le, hrt.le⟩ z
  have hpoint (z : Torus2) :
      ‖(A z).comp ((V z).comp (Q z))‖ ≤ (Real.exp I * θ r) * (K₁ z * K₂ z) := by
    calc
      _ ≤ ‖A z‖ * (‖V z‖ * ‖Q z‖) :=
        ((A z).opNorm_comp_le ((V z).comp (Q z))).trans
          (mul_le_mul_of_nonneg_left ((V z).opNorm_comp_le (Q z)) (norm_nonneg _))
      _ ≤ K₁ z * (θ r * (Real.exp I * K₂ z)) :=
        mul_le_mul (hA z)
          (mul_le_mul (hV z) (hQ z) (norm_nonneg _) (hθn r ⟨hsr.le, hrt.le⟩))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hA z))
      _ = _ := by ring
  have hK₁ : Continuous K₁ :=
    (continuous_torusHeatKernel (sub_pos.mpr hrt)).comp (continuous_const.sub continuous_id)
  have hK₂ : Continuous K₂ :=
    (continuous_torusHeatKernel (sub_pos.mpr hsr)).comp (continuous_id.sub continuous_const)
  have hint : Integrable (fun z => (Real.exp I * θ r) * (K₁ z * K₂ z)) volume :=
    ((hK₁.mul hK₂).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  change ‖∫ z, (A z).comp ((V z).comp (Q z))‖ ≤ _
  calc
    _ ≤ ∫ z, (Real.exp I * θ r) * (K₁ z * K₂ z) :=
      norm_integral_le_of_norm_le hint (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_const_mul, show (∫ z, K₁ z * K₂ z) = torusHeatKernel (t - s) (x - y) by
        dsimp only [K₁, K₂]
        rw [flat_curvature_kernel_convolution (sub_pos.mpr hsr) (sub_pos.mpr hrt),
          show r - s + (t - r) = t - s by ring]]
      change _ = (Real.exp I * torusHeatKernel (t - s) (x - y)) * θ r
      ring

/-- The actual Duhamel integrand is integrable up to both time endpoints.
Its integral has the curvature loss times the scalar kernel at the full lag. -/
theorem intervalIntegrable_and_norm_curvatureKernelDuhamel_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    let I := ∫ r in s..t, curvatureKernelPotentialSup S act B r
    let F := curvatureKernelDuhamelIntegrand S act B p q s y t x
    IntervalIntegrable F volume s t ∧
      ‖∫ r in s..t, F r‖ ≤ I * Real.exp I * torusHeatKernel (t - s) (x - y) := by
  intro I F
  let θ := curvatureKernelPotentialSup S act B
  let K := torusHeatKernel (t - s) (x - y)
  let M (r : ℝ) := (Real.exp I * K) * θ r
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hθ := curvatureKernelPotentialSup_spec hst S act hBs
  have hM : IntervalIntegrable M volume s t :=
    (hθ.1.const_mul _).intervalIntegrable_of_Icc hst.le
  have hM' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp hM
  have hbound : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo s t), ‖F r‖ ≤ M r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact norm_curvatureKernelDuhamelIntegrand_le S act hskew hs hr.1 hr.2 ht hB hp hq y x
  have hFc := continuousOn_curvatureKernelDuhamelIntegrand S act hs ht hB hp hq y x
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr
    (Integrable.mono hM' (hFc.aestronglyMeasurable measurableSet_Ioo)
      (hbound.mono (fun r hr => hr.trans (Real.le_norm_self _)))), ?_⟩
  calc
    _ = ‖∫ r in Ioo s t, F r‖ := by rw [intervalIntegral.integral_of_le hst.le,
      integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ r in Ioo s t, M r := norm_integral_le_of_norm_le hM' hbound
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
      dsimp only [M]
      rw [intervalIntegral.integral_const_mul]
      change _ * I = I * _ * _
      ring

/-- Covariant integration by parts makes the Laplacian symmetric on smooth fields. -/
theorem integral_inner_covLap_comm_difference (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u v : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (covLap act A u x) (v x)) =
      ∫ x, inner ℝ (u x) (covLap act A v x) := by
  have hD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 1 (covD act A j w ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by simpa only [one_add_one_eq_two] using hw) j
  have hDD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      Continuous (covD act A j (covD act A j w)) := by
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by simp))
      (by simpa only [zero_add] using hD hw j) j).continuous
  have hcU := continuous_of_continuous_comp_torusProj hu.continuous
  have hcV := continuous_of_continuous_comp_torusProj hv.continuous
  have hPart (j : Fin 2) :
      (∫ x, inner ℝ (covD act A j (covD act A j u) x) (v x)) =
        ∫ x, inner ℝ (u x) (covD act A j (covD act A j v) x) := by
    rw [integral_inner_covD_eq_neg_of_skew act hskew hA (hD hu j) (hv.of_le (by simp)) j,
      integral_inner_covD_eq_neg_of_skew act hskew hA (hu.of_le (by simp)) (hD hv j) j, neg_neg]
  simp only [covLap, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun j _ =>
    ((hDD hu j).inner hcV).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_finsetSum _ (fun j _ =>
      (hcU.inner (hDD hv j)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact Finset.sum_congr rfl (fun j _ => hPart j)

/-- The covariant Laplacian is jointly continuous on a closed smooth time slab. -/
theorem continuous_covLap_difference_slab (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => covLap act (B q.1) (u q.1) q.2) := by
  have hD (j : Fin 2) :=
    contDiffOn_covD_torusLift act hab hB (u := u) (by simpa only [one_add_one_eq_two] using hu) j
  have hTerm (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) j (covD act (B q.1) j (u q.1)) q.2) := by
    apply continuous_torusLift_slab (f := fun r => covD act (B r) j (covD act (B r) j (u r)))
    exact (contDiffOn_covD_torusLift act hab (m := 0)
      (u := fun r => covD act (B r) j (u r)) (hB.of_le (by simp))
      (by simpa only [zero_add] using hD j) j).continuousOn
  exact continuous_finsetSum _ (fun j _ => hTerm j)

/-- Differentiate a torus integral with a jointly continuous time derivative on a compact slab. -/
theorem curvature_difference_integral_derivative {I : Set ℝ} [CompactSpace I]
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
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Filter.Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem curvature_pairing_derivative
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s a t T : ℝ} (hs : 0 < s) (hsa : s < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc s T) u)
    (x : Torus2) (i : Fin 2) (w : E) :
    let P := fun r z => (p r z t x).adjoint w
    let G := fun r z => curvatureHeatPotential S act (B r) z (u r z) i
    (∫ r in s..a, ∫ z, inner ℝ (P r z) (G r z)) =
      (∫ z, inner ℝ (P a z) (u a z i)) - (∫ z, inner ℝ (P s z) (u s z i)) := by
  intro P G
  let L (r : ℝ) := covLap act (B r)
  let U (r : ℝ) (z : Torus2) := u r z i
  let F (r : ℝ) (z : Torus2) := inner ℝ (P r z) (U r z)
  let D (r : ℝ) (z : Torus2) :=
    inner ℝ (-(L r (P r) z)) (U r z) + inner ℝ (P r z) (L r (U r) z + G r z)
  have hBT {r : ℝ} (hr : 0 < r) :
      ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc r T ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hr.trans_le h.1.1, h.1.2⟩, h.2⟩)
  have hBsa : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s a ×ˢ univ) :=
    (hBT hs).mono (fun _ h => ⟨Icc_subset_Icc_right (hat.le.trans ht) h.1, h.2⟩)
  have husa : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc s a ×ˢ univ) :=
    hu.1.mono (fun _ h => ⟨Icc_subset_Icc_right (hat.le.trans ht) h.1, h.2⟩)
  let J := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hU : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift U) (Icc s a ×ˢ univ) :=
    J.contDiff.comp_contDiffOn husa
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift P) (Icc s a ×ˢ univ) := by
    let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    exact ((ContinuousLinearMap.apply ℝ E w).contDiff.comp Adj.contDiff).comp_contDiffOn
      (kernel_row_lift (show IsFundamentalSolOn _ _ _ from hp) hs hat ht x)
  have hP₀ := continuous_torusLift_slab (f := P) hP.continuousOn
  have hU₀ := continuous_torusLift_slab (f := U) hU.continuousOn
  have hu₀ := continuous_torusLift_slab (f := u) husa.continuousOn
  have hG : Continuous (fun q : Icc s a × Torus2 => G q.1 q.2) :=
    J.continuous.comp ((continuous_curvatureKernelPotential hsa S act hBsa).clm_apply hu₀)
  have hLP := continuous_covLap_difference_slab act hsa (hBsa.of_le (by simp))
    (u := P) (hP.of_le (by simp))
  have hLU := continuous_covLap_difference_slab act hsa (hBsa.of_le (by simp))
    (u := U) (hU.of_le (by simp))
  have hD : Continuous (fun q : Icc s a × Torus2 => D q.1 q.2) :=
    (hLP.neg.inner hU₀).add (hP₀.inner (hLU.add hG))
  have hDifferentiated (r : ℝ) (hr : r ∈ interior (Icc s a)) (z : Torus2) :
      HasDerivAt (fun r' => F r' z) (D r z) r := by
    rw [interior_Icc] at hr
    have hpD : HasDerivAt (fun b => P b z) (-(L r (P r) z)) r :=
      hasDerivAt_isCovHeatKernel_adjoint_source act hskew (hBT (hs.trans hr.1)) hp
        (hs.trans hr.1) (hr.2.trans hat) ht z x w
    have huD := J.hasFDerivAt.comp_hasDerivAt r
      (hu.2 r (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans (hat.trans_le ht)⟩) z)
    have hU' : HasDerivAt (fun b => U b z) (L r (U r) z + G r z) r := huD
    simpa only [F, D, add_comm] using hpD.inner ℝ hU'
  have hFc : ContinuousOn (fun r => ∫ z, F r z) (Icc s a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s a => ∫ z, F r z)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (hP₀.inner hU₀) (s := univ) isCompact_univ
  have hRG : ContinuousOn (fun r => ∫ z, inner ℝ (P r z) (G r z)) (Icc s a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s a => ∫ z, inner ℝ (P r z) (G r z))
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (hP₀.inner hG) (s := univ) isCompact_univ
  have hD' (r : ℝ) (hr : r ∈ Ioo s a) :
      HasDerivAt (fun b => ∫ z, F b z) (∫ z, inner ℝ (P r z) (G r z)) r := by
    have hi : r ∈ interior (Icc s a) := by rwa [interior_Icc]
    have h := curvature_difference_integral_derivative (f := F) (df := D)
      (hP₀.inner hU₀) hD hDifferentiated hi
    apply h.congr_deriv
    let slice (z : Torus2) : Icc s a × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, z)
    have hslice : Continuous slice := continuous_const.prodMk continuous_id
    have h₁ : Integrable (fun z => inner ℝ (L r (P r) z) (U r z)) volume :=
      ((hLP.inner hU₀).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun z => inner ℝ (P r z) (L r (U r) z)) volume :=
      ((hP₀.inner hLU).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₃ : Integrable (fun z => inner ℝ (P r z) (G r z)) volume :=
      ((hP₀.inner hG).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hBs := contDiff_torusLift_slice (f := B) hBsa (Ioo_subset_Icc_self hr)
    have hPs := contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self hr)
    have hUs := contDiff_torusLift_slice (f := U) hU (Ioo_subset_Icc_self hr)
    have hcomm := integral_inner_covLap_comm_difference act hskew (hBs.of_le (by simp))
      (hPs.of_le (by simp)) (hUs.of_le (by simp))
    change (∫ z, inner ℝ (L r (P r) z) (U r z)) =
      ∫ z, inner ℝ (P r z) (L r (U r) z) at hcomm
    calc
      _ = (∫ z, -inner ℝ (L r (P r) z) (U r z)) +
          ∫ z, (inner ℝ (P r z) (L r (U r) z) + inner ℝ (P r z) (G r z)) := by
        simpa only [D, inner_neg_left, inner_add_right, Pi.neg_apply, Pi.add_apply] using
          (integral_add h₁.neg (h₂.add h₃))
      _ = -(∫ z, inner ℝ (L r (P r) z) (U r z)) +
          ((∫ z, inner ℝ (P r z) (L r (U r) z)) + ∫ z, inner ℝ (P r z) (G r z)) := by
        rw [integral_neg]
        congr 1
        exact integral_add h₂ h₃
      _ = _ := by rw [hcomm]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsa.le hFc hD'
    (hRG.intervalIntegrable_of_Icc hsa.le)

/-- Signed Duhamel identity for the actual curved evolution of smooth
initial data, tested against the scalar kernel at a strictly later time.
The intermediate terminal time has a positive gap from the observation. -/
theorem integral_curvature_kernel_duhamel_on_smooth_data_before_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s a t T : ℝ} (hs : 0 < s) (hsa : s < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (φ : Torus2 → OneFormVal E) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj))
    (x : Torus2) (i : Fin 2) (w : E) :
    let P := fun r z => (p r z t x).adjoint w
    let U := fun r z => ∫ y, q s y r z (φ y)
    (∫ r in s..a, ∫ z, inner ℝ (P r z)
      (curvatureHeatPotential S act (B r) z (U r z) i)) =
      (∫ z, inner ℝ (P a z) (U a z i)) - (∫ z, inner ℝ (P s z) (φ z i)) := by
  intro P U
  obtain ⟨u, hu, hinit, hrep⟩ := hq.2 s ⟨hs, hsa.trans (hat.trans_le ht)⟩ φ hφ
  have h := curvature_pairing_derivative S act hskew hs hsa hat ht hB hp hu x i w
  have ha (z : Torus2) : u a z = U a z := hrep a ⟨hsa, hat.le.trans ht⟩ z
  rw [hinit] at h
  simp only [ha] at h
  dsimp only [P]
  rw [← h]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hsa.le]
  intro r hr
  apply integral_congr_ae
  filter_upwards with z
  rw [hrep r ⟨hr.1, hr.2.le.trans (hat.le.trans ht)⟩ z]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous field on a closed slab extends as a continuous path of continuous maps. -/
theorem exists_continuousMap_difference_extension
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → Torus2 → E}
    (hu : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2)) :
    ∃ U : ℝ → C(Torus2, E), Continuous U ∧ ∀ r ∈ Icc a b, ∀ z, U r z = u r z := by
  let U₀ := (⟨_, hu⟩ : C(Icc a b × Torus2, E)).curry
  refine ⟨IccExtend hab U₀, U₀.continuous.Icc_extend', fun r hr z => ?_⟩
  rw [IccExtend_of_mem _ _ hr]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_flatHeat_norm_le_mul {r t : ℝ} (hrt : r ≤ t)
    {G : ℝ → C(Torus2, E)} (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a ∈ Icc r t, ∀ z, ‖G a z‖ ≤ M) (x : Torus2) :
    let N : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
    (∫ a in r..t, flatHeatEvolution (Real.toNNReal (t - a)) (N.comp (G a)) x) ≤ M * (t - r) := by
  intro N
  have hcont : Continuous (fun a => flatHeatEvolution (Real.toNNReal (t - a)) (N.comp (G a)) x) :=
    (continuous_eval_const x).comp (continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).prodMk
        (N.continuous_postcomp.comp hG)))
  have hle (a : ℝ) (ha : a ∈ Icc r t) :
      flatHeatEvolution (Real.toNNReal (t - a)) (N.comp (G a)) x ≤ M := by
    have h₁ : ‖N.comp (G a)‖ ≤ M :=
      ((N.comp (G a)).norm_le hM).mpr (fun z => by
        change ‖‖G a z‖‖ ≤ M
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hbound a ha z)
    let H := flatHeatEvolution (E := ℝ) (Real.toNNReal (t - a))
    exact (Real.le_norm_self _).trans
      (((H (N.comp (G a))).norm_coe_le_norm x).trans
        ((H.le_opNorm _).trans (((mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one _)
          (norm_nonneg _)).trans_eq (one_mul _)).trans h₁)))
  calc
    _ ≤ ∫ _ in r..t, M := intervalIntegral.integral_mono_on hrt
      (hcont.intervalIntegrable r t) intervalIntegrable_const hle
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem norm_classical_scalar_sub_initial_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r t : ℝ} (hrt : r < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ∀ a ∈ Ioo r t, ContDiff ℝ 1 (B a ∘ torusProj))
    {φ : Torus2 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj))
    {v : ℝ → Torus2 → E}
    (hv : IsClassicalSolOn (fun a => covLap act (B a)) (Icc r t) v) (hv₀ : v r = φ)
    {G : ℝ → C(Torus2, E)} (hG : Continuous G)
    (hGval : ∀ a ∈ Icc r t, ∀ z, G a z = covLap act (B a) φ z)
    {M : ℝ} (hM : 0 ≤ M) (hMG : ∀ a ∈ Icc r t, ∀ z, ‖G a z‖ ≤ M) (x : Torus2) :
    ‖v t x - φ x‖ ≤ M * (t - r) := by
  have hφ₀ : ContDiff ℝ (⊤ : ℕ∞) (differenceLift (fun _ => φ)) :=
    hφ.comp contDiff_snd
  have hWslab : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift (fun τ z => v τ z - φ z))
      (Icc r t ×ˢ univ) := hv.1.sub hφ₀.contDiffOn
  obtain ⟨W, _, hWval⟩ := exists_continuousMap_difference_extension hrt.le
    (u := fun τ z => v τ z - φ z)
    (continuous_torusLift_slab (f := fun τ z => v τ z - φ z) hWslab.continuousOn)
  have hW₂ : ContDiffOn ℝ 2 (differenceLift (fun τ z => v τ z - φ z)) (Icc r t ×ˢ univ) :=
    hWslab.of_le (by simp)
  have hW : ContDiffOn ℝ 2 (differenceLift (fun τ z => W τ z)) (Icc r t ×ˢ univ) :=
    hW₂.congr (fun z hz => hWval z.1 hz.1 _)
  have hheat (τ : ℝ) (hτ : τ ∈ Ioo r t) (z : Torus2) :
      HasDerivAt (fun a => W a z) (covLap act (B τ) (W τ) z + G τ z) τ := by
    have hτ' := Ioo_subset_Icc_self hτ
    have hvz := hv.2 τ (by rwa [interior_Icc]) z
    have heq : (fun a => W a z) =ᶠ[𝓝 τ] (fun a => v a z - φ z) := by
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with a ha
      exact hWval a (Ioo_subset_Icc_self ha) z
    have h := (hvz.sub_const (φ z)).congr_of_eventuallyEq heq
    apply h.congr_deriv
    rw [show (W τ : Torus2 → E) = v τ - φ from funext (hWval τ hτ'),
      covLap_sub_of_contDiff act (hB τ hτ)
        ((contDiff_torusLift_slice (f := v) hv.1 hτ').of_le (by simp)) (hφ.of_le (by simp)),
      hGval τ hτ']
    exact (sub_add_cancel _ _).symm
  have hnorm := norm_le_flatHeatEvolution_add_of_skew act hskew hrt.le hB hW hG.continuousOn hheat x
  have hzero : W r = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [hWval r (left_mem_Icc.mpr hrt.le), hv₀, sub_self]
    rfl
  let N : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  have hnorm₀ : N.comp (W r) = 0 := by
    rw [hzero]
    ext z
    change ‖(0 : E)‖ = 0
    exact norm_zero
  change ‖W t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - r)) (N.comp (W r)) x +
    ∫ a in r..t, flatHeatEvolution (Real.toNNReal (t - a)) (N.comp (G a)) x at hnorm
  rw [hnorm₀, map_zero, ContinuousMap.zero_apply, zero_add,
    hWval t (right_mem_Icc.mpr hrt.le)] at hnorm
  exact hnorm.trans (integral_flatHeat_norm_le_mul hrt.le hG hM hMG x)

private theorem norm_scalar_kernel_apply_sub_le_lag
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {φ : Torus2 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ico s t, ∀ x : Torus2,
      ‖(∫ z, p r z t x (φ z)) - φ x‖ ≤ M * (t - r) := by
  let f (r : ℝ) := covLap act (B r) φ
  have hφ₀ : ContDiff ℝ (⊤ : ℕ∞) (differenceLift (fun _ => φ)) :=
    hφ.comp contDiff_snd
  have hB₁s : ContDiffOn ℝ 1 (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.of_le (by simp)
  have hφ₂ : ContDiff ℝ 2 (differenceLift (fun _ : ℝ => φ)) := hφ₀.of_le (by simp)
  have hF : Continuous (fun v : Icc s t × Torus2 => f v.1 v.2) :=
    continuous_covLap_difference_slab act hst (u := fun _ : ℝ => φ) hB₁s hφ₂.contDiffOn
  let F : C(Icc s t × Torus2, E) := ⟨_, hF⟩
  obtain ⟨G, hG, hGval⟩ := exists_continuousMap_difference_extension hst.le (u := f) hF
  refine ⟨‖F‖, norm_nonneg _, fun r hr x => ?_⟩
  obtain ⟨v, hv, hv₀, hvRep⟩ := hp.2 r ⟨hs.trans_le hr.1, hr.2.trans_le ht⟩ φ hφ
  have hsub : Icc r t ⊆ Icc s t := Icc_subset_Icc_left hr.1
  have hv' : IsClassicalSolOn (fun a => covLap act (B a)) (Icc r t) v :=
    ⟨hv.1.mono (fun _ h => ⟨Icc_subset_Icc_right ht h.1, h.2⟩),
      fun a ha => hv.2 a (interior_mono (Icc_subset_Icc_right ht) ha)⟩
  have hB₁ (a : ℝ) (ha : a ∈ Ioo r t) : ContDiff ℝ 1 (B a ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hB (hsub (Ioo_subset_Icc_self ha))).of_le (by simp)
  have hGf (a : ℝ) (ha : a ∈ Icc r t) (z : Torus2) :
      G a z = covLap act (B a) φ z := hGval a (hsub ha) z
  have hGM (a : ℝ) (ha : a ∈ Icc r t) (z : Torus2) : ‖G a z‖ ≤ ‖F‖ := by
    rw [hGf a ha z]
    exact F.norm_coe_le_norm (⟨a, hsub ha⟩, z)
  rw [← hvRep t ⟨hr.2, ht⟩]
  exact norm_classical_scalar_sub_initial_le act hskew hr.2 hB₁ hφ hv' hv₀
    hG hGf (norm_nonneg _) hGM x

private theorem norm_scalar_kernel_apply_le_const
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {r t T : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ∀ a ∈ Ioo r t, ContDiff ℝ 1 (B a ∘ torusProj))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (f : Torus2 → E) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) (x : Torus2) :
    ‖∫ z, p r z t x (f z)‖ ≤ M := by
  let k (z : Torus2) := torusHeatKernel (t - r) (x - z)
  have hk : Integrable (fun z => M * k z) volume :=
    (((continuous_torusHeatKernel (sub_pos.mpr hrt)).comp
      (continuous_const.sub continuous_id)).const_mul M).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpoint (z : Torus2) : ‖p r z t x (f z)‖ ≤ M * k z := by
    have hP := norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr hrt ht hB z x
    have hz := (torusHeatKernel_pos (sub_pos.mpr hrt) (x - z)).le
    rw [mul_comm]
    exact ((p r z t x).le_opNorm _).trans (mul_le_mul hP (hM z) (norm_nonneg _) hz)
  calc
    _ ≤ ∫ z, M * k z := norm_integral_le_of_norm_le hk (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_const_mul]
      dsimp only [k]
      rw [integral_sub_left_eq_self (torusHeatKernel (t - r)) volume x,
        integral_torusHeatKernel (sub_pos.mpr hrt), mul_one]

private theorem scalar_kernel_row_continuous
    {L : ℝ → (Torus2 → E) → Torus2 → E} {r t T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T) (x : Torus2) :
    Continuous (fun z => p r z t x) :=
  continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := fun r z => p r z t x)
      (kernel_row_lift (a := r) (b := r) hp hr hrt ht x) ⟨le_rfl, le_rfl⟩).continuous

private theorem integral_adjoint_apply_eq_inner
    {A : Torus2 → E →L[ℝ] E} (hA : Continuous A) {f : Torus2 → E} (hf : Continuous f) (w : E) :
    (∫ z, inner ℝ ((A z).adjoint w) (f z)) = inner ℝ w (∫ z, A z (f z)) := by
  have hI : Integrable (fun z => A z (f z)) volume :=
    (hA.clm_apply hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [ContinuousLinearMap.adjoint_inner_left]
  exact (innerSL ℝ w).integral_comp_comm hI

private theorem intervalIntegrable_adjoint_kernel_row
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ∀ a ∈ Ioo s t, ContDiff ℝ 1 (B a ∘ torusProj))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {G : ℝ → Torus2 → E} (hG : Continuous (fun q : Icc s t × Torus2 => G q.1 q.2))
    (x : Torus2) (w : E) :
    IntervalIntegrable (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (G r z)) volume s t := by
  let W (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (G r z)
  let Gc : C(Icc s t × Torus2, E) := ⟨_, hG⟩
  let L (r : ℝ) := covLap act (B r)
  have hp' : IsFundamentalSolOn L T p := hp
  have hWc : ContinuousOn W (Ioo s t) := by
    intro r hr
    obtain ⟨b, hrb, hbt⟩ := exists_between hr.2
    let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    have hP : Continuous (fun v : Icc s b × Torus2 => (p v.1 v.2 t x).adjoint w) :=
      ((ContinuousLinearMap.apply ℝ E w).continuous.comp Adj.continuous).comp
        (continuous_torusLift_slab (f := fun r z => p r z t x)
          (kernel_row_lift hp' hs hbt ht x).continuousOn)
    let inc (v : Icc s b × Torus2) : Icc s t × Torus2 :=
      (⟨v.1, Icc_subset_Icc_right hbt.le v.1.property⟩, v.2)
    have hc₀ : Continuous (fun v : Icc s b × Torus2 => (v.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc₁ : Continuous (fun v : Icc s b × Torus2 =>
        (⟨v.1, Icc_subset_Icc_right hbt.le v.1.property⟩ : Icc s t)) :=
      hc₀.subtype_mk _
    have hi : Continuous inc := hc₁.prodMk continuous_snd
    have hG' : Continuous (fun v : Icc s b × Torus2 => G v.1 v.2) := hG.comp hi
    have hW' : ContinuousOn W (Icc s b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun a : Icc s b => ∫ z, inner ℝ ((p a z t x).adjoint w) (G a z))
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (hP.inner hG') (s := univ) isCompact_univ
    exact ((hW' r ⟨hr.1.le, hrb.le⟩).continuousAt (Icc_mem_nhds hr.1 hrb)).continuousWithinAt
  have hWle (r : ℝ) (hr : r ∈ Ioo s t) : ‖W r‖ ≤ ‖w‖ * ‖Gc‖ := by
    let r₀ : Icc s t := ⟨r, Ioo_subset_Icc_self hr⟩
    have hcG : Continuous (G r) :=
      hG.comp ((continuous_const (y := r₀)).prodMk continuous_id)
    have hpRow := scalar_kernel_row_continuous hp' (hs.trans hr.1) hr.2 ht x
    change ‖∫ z, inner ℝ ((p r z t x).adjoint w) (G r z)‖ ≤ _
    rw [integral_adjoint_apply_eq_inner hpRow hcG]
    have h := norm_scalar_kernel_apply_le_const act hskew (hs.trans hr.1) hr.2 ht
      (fun a ha => hB a ⟨hr.1.trans ha.1, ha.2⟩) hp (G r)
      (fun z => Gc.norm_coe_le_norm (r₀, z)) x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  change IntervalIntegrable W volume s t
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le]
  refine Integrable.mono (integrable_const (‖w‖ * ‖Gc‖))
    (hWc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact hWle r hr

private theorem tendsto_scalar_kernel_apply_terminal
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {U : ℝ → Torus2 → E}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift U) (Icc s t ×ˢ univ)) (x : Torus2) :
    Tendsto (fun r => ∫ z, p r z t x (U r z)) (𝓝[<] t) (𝓝 (U t x)) := by
  let H (r : ℝ) := ∫ z, p r z t x (U r z)
  have hrT : t ∈ Icc s t := right_mem_Icc.mpr hst.le
  have htU := contDiff_torusLift_slice (f := U) hU hrT
  obtain ⟨M, _, hApprox⟩ := norm_scalar_kernel_apply_sub_le_lag act hskew hs hst ht hB hp htU
  obtain ⟨Uc, hUc, hUcv⟩ := exists_continuousMap_difference_extension hst.le
    (continuous_torusLift_slab (f := U) hU.continuousOn)
  have hUc' (a : ℝ) (ha : a ∈ Icc s t) : Continuous (U a) := by
    rw [show U a = (Uc a : Torus2 → E) from (funext (hUcv a ha)).symm]
    exact (Uc a).continuous
  have hconv : Tendsto (fun r => ‖Uc r - Uc t‖ + M * (t - r)) (𝓝[<] t) (𝓝 0) := by
    have hcont : Continuous (fun r => ‖Uc r - Uc t‖ + M * (t - r)) :=
      (hUc.sub continuous_const).norm.add
        (continuous_const.mul (continuous_const.sub continuous_id))
    have h : Tendsto (fun r => ‖Uc r - Uc t‖ + M * (t - r)) (𝓝[<] t)
        (𝓝 (‖Uc t - Uc t‖ + M * (t - t))) :=
      (hcont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using h
  change Tendsto H _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hconv
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  let f := U r - U t
  have hri := Ioo_subset_Icc_self hr
  have hf (z : Torus2) : ‖f z‖ ≤ ‖Uc r - Uc t‖ := by
    change ‖U r z - U t z‖ ≤ _
    rw [← hUcv r hri z, ← hUcv t hrT z]
    exact (Uc r - Uc t).norm_coe_le_norm z
  have h₁ := norm_scalar_kernel_apply_le_const act hskew (hs.trans hr.1) hr.2 ht
    (fun a ha => (contDiff_torusLift_slice (f := B) hB
      ⟨hr.1.le.trans ha.1.le, ha.2.le⟩).of_le (by simp)) hp f hf x
  have h₂ := hApprox r ⟨hr.1.le, hr.2⟩ x
  have hp' : IsFundamentalSolOn (fun a => covLap act (B a)) T p := hp
  have hRow := scalar_kernel_row_continuous hp' (hs.trans hr.1) hr.2 ht x
  have hInt (a : ℝ) (ha : a ∈ Icc s t) :
      Integrable (fun z => p r z t x (U a z)) volume :=
    (hRow.clm_apply (hUc' a ha)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hEq : (∫ z, p r z t x (f z)) = H r - (∫ z, p r z t x (U t z)) := by
    simp only [f, Pi.sub_apply, map_sub]
    exact integral_sub (hInt r hri) (hInt t hrT)
  rw [hEq] at h₁
  have hsplit : H r - U t x =
      (H r - ∫ z, p r z t x (U t z)) + ((∫ z, p r z t x (U t z)) - U t x) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- Terminal convergence of the actual scalar kernel applied to a field that is jointly
continuous on the closed slab and spatially smooth strictly inside it. -/
private theorem tendsto_scalar_kernel_apply_terminal_of_continuousOn
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a t ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {U : ℝ → Torus2 → E}
    (hU : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => U q.1 (torusProj q.2)) (Icc a t ×ˢ univ))
    (hUs : ∀ r ∈ Ioo a t, ContDiff ℝ (⊤ : ℕ∞) (U r ∘ torusProj)) (x : Torus2) :
    Tendsto (fun r => ∫ z, p r z t x (U r z)) (𝓝[<] t) (𝓝 (U t x)) := by
  have hatI : t ∈ Icc a t := right_mem_Icc.mpr hat.le
  obtain ⟨Uc, hUc, hUcv⟩ := exists_continuousMap_difference_extension hat.le
    (continuous_torusLift_slab (f := U) hU)
  have hUc' (b : ℝ) (hb : b ∈ Icc a t) : Continuous (U b) := by
    rw [show U b = (Uc b : Torus2 → E) from (funext (hUcv b hb)).symm]
    exact (Uc b).continuous
  have hp' : IsFundamentalSolOn (fun b => covLap act (B b)) T p := hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ :=
    Metric.continuousAt_iff.mp (hUc.continuousAt (x := t)) (ε / 4) (by linarith)
  obtain ⟨r₀, hr₀a, hr₀t, hr₀δ⟩ : ∃ r₀ : ℝ, a < r₀ ∧ r₀ < t ∧ t - δ < r₀ :=
    ⟨max ((a + t) / 2) (t - δ / 2), lt_max_of_lt_left (by linarith),
      max_lt (by linarith) (by linarith), lt_max_of_lt_right (by linarith)⟩
  have hr₀I : r₀ ∈ Icc a t := ⟨hr₀a.le, hr₀t.le⟩
  have hdist (r : ℝ) (hr : r ∈ Icc r₀ t) : ‖Uc r - Uc t‖ < ε / 4 := by
    have hrt : dist r t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2] : r - t ≤ 0)]
      linarith [hr.1]
    rw [← dist_eq_norm]
    exact hδU hrt
  have hBr₀ : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc r₀ t ×ˢ univ) :=
    hB.mono (fun _ h => ⟨Icc_subset_Icc_left hr₀a.le h.1, h.2⟩)
  obtain ⟨M, _, hApprox⟩ := norm_scalar_kernel_apply_sub_le_lag act hskew
    (ha.trans hr₀a) hr₀t ht hBr₀ hp (hUs r₀ ⟨hr₀a, hr₀t⟩)
  have hlag : Tendsto (fun r => M * (t - r)) (𝓝[<] t) (𝓝 0) := by
    have hcont : Continuous (fun r => M * (t - r)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have h : Tendsto (fun r => M * (t - r)) (𝓝[<] t) (𝓝 (M * (t - t))) :=
      (hcont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, mul_zero] using h
  filter_upwards [Ioo_mem_nhdsLT hr₀t, (tendsto_order.1 hlag).2 (ε / 4) (by linarith)]
    with r hr hrM
  have hrI : r ∈ Icc a t := ⟨hr₀a.le.trans hr.1.le, hr.2.le⟩
  have hr0 : 0 < r := ha.trans (hr₀a.trans hr.1)
  let f := U r - U r₀
  have hf (z : Torus2) : ‖f z‖ ≤ ‖Uc r - Uc r₀‖ := by
    change ‖U r z - U r₀ z‖ ≤ _
    rw [← hUcv r hrI z, ← hUcv r₀ hr₀I z]
    exact (Uc r - Uc r₀).norm_coe_le_norm z
  have h₁ := norm_scalar_kernel_apply_le_const act hskew hr0 hr.2 ht
    (fun b hb => (contDiff_torusLift_slice (f := B) hB
      ⟨(hr₀a.trans (hr.1.trans hb.1)).le, hb.2.le⟩).of_le (by simp)) hp f hf x
  have h₂ := hApprox r ⟨hr.1.le, hr.2⟩ x
  have h₃ : ‖U r₀ x - U t x‖ ≤ ‖Uc r₀ - Uc t‖ := by
    rw [← hUcv r₀ hr₀I x, ← hUcv t hatI x]
    exact (Uc r₀ - Uc t).norm_coe_le_norm x
  have hRow := scalar_kernel_row_continuous hp' hr0 hr.2 ht x
  have hInt (b : ℝ) (hb : b ∈ Icc a t) :
      Integrable (fun z => p r z t x (U b z)) volume :=
    (hRow.clm_apply (hUc' b hb)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hEq : (∫ z, p r z t x (f z)) =
      (∫ z, p r z t x (U r z)) - ∫ z, p r z t x (U r₀ z) := by
    simp only [f, Pi.sub_apply, map_sub]
    exact integral_sub (hInt r hrI) (hInt r₀ hr₀I)
  rw [hEq] at h₁
  have hUrr₀ : ‖Uc r - Uc r₀‖ ≤ ‖Uc r - Uc t‖ + ‖Uc r₀ - Uc t‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right (Uc r) (Uc r₀) (Uc t)
  have hsplit : (∫ z, p r z t x (U r z)) - U t x =
      ((∫ z, p r z t x (U r z)) - ∫ z, p r z t x (U r₀ z)) +
        ((∫ z, p r z t x (U r₀ z)) - U r₀ x) + (U r₀ x - U t x) := by abel
  have hn : ‖(∫ z, p r z t x (U r z)) - U t x‖ ≤
      ‖(∫ z, p r z t x (U r z)) - ∫ z, p r z t x (U r₀ z)‖ +
        ‖(∫ z, p r z t x (U r₀ z)) - U r₀ x‖ + ‖U r₀ x - U t x‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hr' := hdist r ⟨hr.1.le, hr.2.le⟩
  have hr₀' := hdist r₀ ⟨le_rfl, hr₀t.le⟩
  rw [dist_eq_norm]
  linarith [hn, h₁, h₂, h₃, hUrr₀, hr', hr₀', hrM]

/-- The moving adjoint row tests a continuous field at the terminal time. Only
interior time slices of the field need to be spatially smooth. -/
theorem tendsto_integral_inner_adjoint_kernel_terminal_of_continuousOn
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a t ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {U : ℝ → Torus2 → E}
    (hU : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => U q.1 (torusProj q.2))
      (Icc a t ×ˢ univ))
    (hUs : ∀ r ∈ Ioo a t, ContDiff ℝ (⊤ : ℕ∞) (U r ∘ torusProj))
    (x : Torus2) (w : E) :
    Tendsto (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (U r z))
      (𝓝[<] t) (𝓝 (inner ℝ w (U t x))) := by
  have hp' : IsFundamentalSolOn (fun b => covLap act (B b)) T p := hp
  apply ((innerSL ℝ w).continuous.tendsto (U t x)).comp
    (tendsto_scalar_kernel_apply_terminal_of_continuousOn act hskew ha hat ht hB hp hU hUs x)
    |>.congr'
  filter_upwards [Ioo_mem_nhdsLT hat] with r hr
  have hUr := continuous_of_continuous_comp_torusProj (hUs r hr).continuous
  have hRow := scalar_kernel_row_continuous hp' (ha.trans hr.1) hr.2 ht x
  exact (integral_adjoint_apply_eq_inner hRow hUr w).symm

private theorem curvature_pairing_at_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc s T) u)
    (x : Torus2) (i : Fin 2) (w : E) :
    let P := fun r z => (p r z t x).adjoint w
    let G := fun r z => curvatureHeatPotential S act (B r) z (u r z) i
    IntervalIntegrable (fun r => ∫ z, inner ℝ (P r z) (G r z)) volume s t ∧
      (∫ r in s..t, ∫ z, inner ℝ (P r z) (G r z)) =
        inner ℝ w (u t x i) - (∫ z, inner ℝ (P s z) (u s z i)) := by
  intro P G
  let U (r : ℝ) (z : Torus2) := u r z i
  let J := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  let F (r : ℝ) := ∫ z, inner ℝ (P r z) (U r z)
  let W (r : ℝ) := ∫ z, inner ℝ (P r z) (G r z)
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hu₀ : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc s t ×ˢ univ) :=
    hu.1.mono (fun _ h => ⟨Icc_subset_Icc_right ht h.1, h.2⟩)
  have hU : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift U) (Icc s t ×ˢ univ) :=
    J.contDiff.comp_contDiffOn hu₀
  have hG : Continuous (fun q : Icc s t × Torus2 => G q.1 q.2) :=
    J.continuous.comp ((continuous_curvatureKernelPotential hst S act hBs).clm_apply
      (continuous_torusLift_slab (f := u) hu₀.continuousOn))
  have hBs₁ (a : ℝ) (ha : a ∈ Ioo s t) : ContDiff ℝ 1 (B a ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hBs (Ioo_subset_Icc_self ha)).of_le (by simp)
  have hWint : IntervalIntegrable W volume s t :=
    intervalIntegrable_adjoint_kernel_row act hskew hs hst ht hBs₁ hp hG x w
  have hHu := tendsto_scalar_kernel_apply_terminal act hskew hs hst ht hBs hp hU x
  have hF : Tendsto F (𝓝[<] t) (𝓝 (inner ℝ w (U t x))) := by
    refine ((innerSL ℝ w).continuous.tendsto _ |>.comp hHu).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hst] with r hr
    have hp' : IsFundamentalSolOn (fun a => covLap act (B a)) T p := hp
    have hpRow := scalar_kernel_row_continuous hp' (hs.trans hr.1) hr.2 ht x
    have hUr := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := U) hU (Ioo_subset_Icc_self hr)).continuous
    exact (integral_adjoint_apply_eq_inner hpRow hUr w).symm
  have hRestrict : 𝓝[<] t ≤ 𝓝[Icc s t] t := by
    have hi : Ioo s t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hst
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset hi Ioo_subset_Icc_self))
  have hPrim : Tendsto (fun a => ∫ r in s..a, W r) (𝓝[<] t) (𝓝 (∫ r in s..t, W r)) := by
    have hC := intervalIntegral.continuousOn_primitive_interval' hWint left_mem_uIcc
    rw [uIcc_of_le hst.le] at hC
    exact (hC.continuousWithinAt (right_mem_Icc.mpr hst.le)).mono_left hRestrict
  have hEq : (fun a => ∫ r in s..a, W r) =ᶠ[𝓝[<] t] (fun a => F a - F s) := by
    filter_upwards [Ioo_mem_nhdsLT hst] with a ha
    exact curvature_pairing_derivative S act hskew hs ha.1 ha.2 ht hB hp hu x i w
  exact ⟨hWint, tendsto_nhds_unique hPrim ((hF.sub_const (F s)).congr' hEq.symm)⟩

/-- The signed Duhamel identity tested against arbitrary smooth initial
data. Both time endpoints follow from the actual kernel evolutions. -/
theorem integral_curvature_kernel_duhamel_on_smooth_data
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (φ : Torus2 → OneFormVal E) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj))
    (x : Torus2) (i : Fin 2) (w : E) :
    let U := fun r z => ∫ y, q s y r z (φ y)
    let W := fun r => ∫ z, inner ℝ ((p r z t x).adjoint w)
      (curvatureHeatPotential S act (B r) z (U r z) i)
    IntervalIntegrable W volume s t ∧
      (∫ r in s..t, W r) = inner ℝ w (U t x i) -
        (∫ z, inner ℝ w (p s z t x (φ z i))) := by
  intro U W
  obtain ⟨u, hu, hinit, hrep⟩ := hq.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
  obtain ⟨hi, h⟩ := curvature_pairing_at_terminal S act hskew hs hst ht hB hp hu x i w
  let D (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w)
    (curvatureHeatPotential S act (B r) z (u r z) i)
  have hEq : EqOn D W (uIoo s t) := by
    rw [uIoo_of_le hst.le]
    intro r hr
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [D, W, U]
    rw [hrep r ⟨hr.1, hr.2.le.trans ht⟩ z]
  refine ⟨hi.congr_uIoo hEq, ?_⟩
  change (∫ r in s..t, D r) = _ at h
  rw [intervalIntegral.integral_congr_uIoo hEq, hrep t ⟨hst, ht⟩ x, hinit] at h
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h

private theorem continuous_fundamental_kernel_spatial_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let Q (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s, v.1, t, v.2)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem smooth_difference_flat_test {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q (y : Fin 2 → ℝ) := (r, ξ - y)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have heq : ((fun y => torusHeatKernel r (torusProj ξ - y)) ∘ torusProj) =
      (fun p : ℝ × (Fin 2 → ℝ) => torusHeatKernel p.1 (torusProj p.2)) ∘ Q := by
    funext y
    change torusHeatKernel r (torusProj ξ - torusProj y) = torusHeatKernel r (torusProj (ξ - y))
    apply congrArg (torusHeatKernel r)
    funext i
    exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (y i)).symm
  rw [heq]
  exact contDiffOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.comp hQ.contDiffOn (fun _ _ => ⟨hr, mem_univ _⟩))

private noncomputable def kernelComponentTest (v : OneFormVal E) (i : Fin 2) (w : E) :
    (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] ℝ :=
  ((innerSL ℝ w).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i)).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal E) v)

private theorem continuous_curvatureKernelPotential_slice
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a b ×ˢ univ)) :
    Continuous (curvatureHeatPotential S act (B r)) := by
  have hF (i j : Fin 2) : Continuous (fun z => curvature S (B r) z i j) := by
    have hS : ContDiffOn ℝ (⊤ : ℕ∞)
        (differenceLift (fun a z => curvature S (B a) z i j)) (Icc a b ×ˢ univ) :=
      contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (B := B) (by simpa using hB) i j
    have h := contDiff_torusLift_slice (f := fun a z => curvature S (B a) z i j) hS hr
    exact continuous_of_continuous_comp_torusProj h.continuous
  have hC : Continuous (fun z => curvature S (B r) z) :=
    continuous_pi (fun i => continuous_pi (hF i))
  change Continuous (fun z => (2 : ℝ) • curvatureHeatAction act (curvature S (B r) z))
  exact ((curvatureHeatAction act).continuous.comp hC).const_smul (2 : ℝ)

omit [FiniteDimensional ℝ E] in
private theorem continuous_mixed_kernel_comp
    {P V : Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    {Q : Torus2 × Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hP : Continuous P) (hV : Continuous V) (hQ : Continuous Q) :
    Continuous (fun z : Torus2 × Torus2 => (P z.2).comp ((V z.2).comp (Q z))) :=
  (hP.comp continuous_snd).clm_comp ((hV.comp continuous_snd).clm_comp hQ)

private theorem continuous_mixed_kernel_spatial_pair
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s r t T : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) :
    Continuous (fun v : Torus2 × Torus2 => (oneFormHeatKernel (p r v.2 t x)).comp
      ((curvatureHeatPotential S act (B r) v.2).comp (q s v.1 r v.2))) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hr : r ∈ Icc s t := ⟨hsr.le, hrt.le⟩
  have hV := continuous_curvatureKernelPotential_slice S act (hsr.trans hrt) hr hBs
  have hp' : IsFundamentalSolOn (fun a => covLap act (B a)) T p := hp
  have hq' : IsFundamentalSolOn (fun a => covLapCurv S act (B a)) T q := hq
  have hP := scalar_kernel_row_continuous hp' (hs.trans hsr) hrt ht x
  have hQ := continuous_fundamental_kernel_spatial_pair hq' hs hsr (hrt.le.trans ht)
  exact continuous_mixed_kernel_comp
    (P := fun z => oneFormHeatKernel (p r z t x))
    (V := curvatureHeatPotential S act (B r))
    (Q := fun z => q s z.1 r z.2)
    (oneFormHeatKernel.continuous.comp hP) hV hQ

private theorem continuous_curvatureKernelDuhamelIntegrand_source
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s r t T : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) :
    Continuous (fun y => curvatureKernelDuhamelIntegrand S act B p q s y t x r) := by
  simpa only [curvatureKernelDuhamelIntegrand, setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
      (continuous_mixed_kernel_spatial_pair S act hs hsr hrt ht hB hp hq x)
      (s := univ) isCompact_univ

private theorem curvature_duhamel_test_swap
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s r t T : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) (v : OneFormVal E) (i : Fin 2) (w : E)
    {χ : Torus2 → ℝ} (hχ : Continuous χ) :
    (∫ z, inner ℝ ((p r z t x).adjoint w)
      (curvatureHeatPotential S act (B r) z (∫ y, q s y r z (χ y • v)) i)) =
      ∫ y, χ y * kernelComponentTest v i w
        (curvatureKernelDuhamelIntegrand S act B p q s y t x r) := by
  let C := kernelComponentTest v i w
  let V (z : Torus2) := curvatureHeatPotential S act (B r) z
  let M (y z : Torus2) := (oneFormHeatKernel (p r z t x)).comp ((V z).comp (q s y r z))
  have hM : Continuous (fun vz : Torus2 × Torus2 => M vz.1 vz.2) :=
    continuous_mixed_kernel_spatial_pair S act hs hsr hrt ht hB hp hq x
  have hQ := continuous_fundamental_kernel_spatial_pair
    (show IsFundamentalSolOn _ _ _ from hq) hs hsr (hrt.le.trans ht)
  have hFubini : Integrable (fun yz : Torus2 × Torus2 => χ yz.1 * C (M yz.1 yz.2))
      ((volume : Measure Torus2).prod volume) :=
    ((hχ.comp continuous_fst).mul (C.continuous.comp hM)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₁ (z : Torus2) : inner ℝ ((p r z t x).adjoint w)
        (V z (∫ y, q s y r z (χ y • v)) i) =
      ∫ y, χ y * C (M y z) := by
    let L := ((innerSL ℝ ((p r z t x).adjoint w)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i)).comp (V z)
    have hQc : Continuous (fun y => q s y r z (χ y • v)) :=
      (hQ.comp (continuous_id.prodMk continuous_const)).clm_apply (hχ.smul continuous_const)
    have hInt := hQc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
    change L (∫ y, q s y r z (χ y • v)) = _
    rw [← L.integral_comp_comm hInt]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul, map_smul, smul_eq_mul]
    congr 1
    dsimp only [L, C, M, kernelComponentTest]
    change inner ℝ ((p r z t x).adjoint w) (V z (q s y r z v) i) =
      inner ℝ w (oneFormHeatKernel (p r z t x) (V z (q s y r z v)) i)
    rw [oneFormHeatKernel_apply, ContinuousLinearMap.adjoint_inner_left]
  have h₂ (y : Torus2) :
      (∫ z, χ y * C (M y z)) =
        χ y * C (curvatureKernelDuhamelIntegrand S act B p q s y t x r) := by
    have hi : Integrable (M y) volume :=
      (hM.comp ((continuous_const (y := y)).prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_const_mul, C.integral_comp_comm hi]
    rfl
  calc
    _ = ∫ z, ∫ y, χ y * C (M y z) := integral_congr_ae (Eventually.of_forall h₁)
    _ = ∫ y, ∫ z, χ y * C (M y z) := (integral_integral_swap hFubini).symm
    _ = _ := integral_congr_ae (Eventually.of_forall h₂)

private theorem curvature_difference_endpoint_test
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) (v : OneFormVal E) (i : Fin 2) (w : E)
    {χ : Torus2 → ℝ} (hχ : Continuous χ) :
    inner ℝ w ((∫ y, q s y t x (χ y • v)) i) -
      (∫ y, inner ℝ w (p s y t x ((χ y • v) i))) =
      ∫ y, χ y * kernelComponentTest v i w (q s y t x - oneFormHeatKernel (p s y t x)) := by
  let J := (innerSL ℝ w).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i)
  let C := kernelComponentTest v i w
  have hQ := scalar_kernel_row_continuous (show IsFundamentalSolOn _ _ _ from hq) hs hst ht x
  have hP := scalar_kernel_row_continuous (show IsFundamentalSolOn _ _ _ from hp) hs hst ht x
  have hQc : Integrable (fun y => q s y t x (χ y • v)) volume :=
    (hQ.clm_apply (hχ.smul (continuous_const (y := v)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₁ : Integrable (fun y => χ y * C (q s y t x)) volume :=
    (hχ.mul (C.continuous.comp hQ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun y => χ y * C (oneFormHeatKernel (p s y t x))) volume :=
    (hχ.mul (C.continuous.comp
      (oneFormHeatKernel.continuous.comp hP))).integrable_of_hasCompactSupport (.of_compactSpace _)
  change J (∫ y, q s y t x (χ y • v)) - _ = _
  rw [← J.integral_comp_comm hQc]
  have h₁' (y : Torus2) : J (q s y t x (χ y • v)) = χ y * C (q s y t x) := by
    rw [map_smul, map_smul, smul_eq_mul]
    rfl
  have h₂' (y : Torus2) : inner ℝ w (p s y t x ((χ y • v) i)) =
      χ y * C (oneFormHeatKernel (p s y t x)) := by
    change inner ℝ w (p s y t x (χ y • v i)) = _
    rw [map_smul, inner_smul_right_eq_smul, smul_eq_mul]
    change χ y * inner ℝ w (p s y t x (v i)) =
      χ y * inner ℝ w (oneFormHeatKernel (p s y t x) v i)
    rw [oneFormHeatKernel_apply]
  simp only [h₁', h₂']
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with y
  change χ y * C (q s y t x) - χ y * C (oneFormHeatKernel (p s y t x)) =
    χ y * C (q s y t x - oneFormHeatKernel (p s y t x))
  rw [map_sub, mul_sub]

private theorem tendsto_flat_kernel_tests (f : C(Torus2, ℝ)) (y : Torus2) :
    Tendsto (fun ε : ℝ≥0 => ∫ z, torusHeatKernel ε (y - z) * f z)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f y)) := by
  have hc : Continuous (fun ε : ℝ≥0 => flatHeatEvolution ε f y) :=
    (ContinuousMap.evalCLM ℝ y).continuous.comp (continuous_flatHeatEvolution f)
  have h : Tendsto (fun ε : ℝ≥0 => flatHeatEvolution ε f y) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f y)) := by
    have ht : Tendsto (fun ε : ℝ≥0 => flatHeatEvolution ε f y) (𝓝[>] (0 : ℝ≥0))
        (𝓝 (flatHeatEvolution 0 f y)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using
      ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : (0 : ℝ) < ε := by exact_mod_cast (show 0 < ε from hε)
  rw [flatHeatEvolution_apply_pos_kernel_sub he]
  rfl

private theorem norm_flat_kernel_test_le (f : C(Torus2, ℝ)) (y : Torus2)
    {ε : ℝ≥0} (hε : 0 < ε) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, ‖f z‖ ≤ M) :
    ‖∫ z, torusHeatKernel ε (y - z) * f z‖ ≤ M := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  have heq : flatHeatEvolution ε f y = ∫ z, torusHeatKernel ε (y - z) * f z := by
    rw [flatHeatEvolution_apply_pos_kernel_sub he]
    rfl
  rw [← heq]
  calc
    _ ≤ ‖flatHeatEvolution ε f‖ := (flatHeatEvolution ε f).norm_coe_le_norm y
    _ ≤ ‖flatHeatEvolution (E := ℝ) ε‖ * ‖f‖ := (flatHeatEvolution ε).le_opNorm f
    _ ≤ 1 * M := mul_le_mul (norm_flatHeatEvolution_le_one ε) ((f.norm_le hM).mpr hf)
      (norm_nonneg _) zero_le_one
    _ = M := one_mul M

private theorem tendsto_interval_flat_kernel_tests
    {s t : ℝ} (hst : s < t) {A : ℝ → Torus2 → ℝ} {m : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo s t, Continuous (A r))
    (hm : IntervalIntegrable m volume s t)
    (hb : ∀ r ∈ Ioo s t, ∀ z, ‖A r z‖ ≤ m r)
    (y : Torus2)
    (hi : ∀ ε : ℝ≥0, 0 < ε →
      IntervalIntegrable (fun r => ∫ z, torusHeatKernel ε (y - z) * A r z) volume s t) :
    Tendsto (fun ε : ℝ≥0 => ∫ r in s..t, ∫ z, torusHeatKernel ε (y - z) * A r z)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (∫ r in s..t, A r y)) := by
  have hM := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp hm
  simp only [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ).restrict
    (Ioo s t)) m _ _ hM _
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp (hi ε hε)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    let f : C(Torus2, ℝ) := ⟨A r, hA r hr⟩
    exact norm_flat_kernel_test_le f y hε ((norm_nonneg _).trans (hb r hr y)) (hb r hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact tendsto_flat_kernel_tests ⟨A r, hA r hr⟩ y

private theorem integral_test_curvature_kernel_identity
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) (v : OneFormVal E) (i : Fin 2) (w : E)
    {χ : Torus2 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) (χ ∘ torusProj)) :
    let C := kernelComponentTest v i w
    let L := fun r => ∫ y, χ y * C (curvatureKernelDuhamelIntegrand S act B p q s y t x r)
    IntervalIntegrable L volume s t ∧
      (∫ r in s..t, L r) = ∫ y, χ y * C (q s y t x - oneFormHeatKernel (p s y t x)) := by
  intro C L
  let φ (z : Torus2) := χ z • v
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) := hχ.smul_const v
  have hcχ := continuous_of_continuous_comp_torusProj hχ.continuous
  obtain ⟨hInt, hEq⟩ :=
    integral_curvature_kernel_duhamel_on_smooth_data S act hskew hs hst ht hB hp hq φ hφ x i w
  let U (r : ℝ) (z : Torus2) := ∫ y, q s y r z (φ y)
  let A (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w)
    (curvatureHeatPotential S act (B r) z (U r z) i)
  have hcongr : EqOn A L (uIoo s t) := by
    rw [uIoo_of_le hst.le]
    intro r hr
    exact curvature_duhamel_test_swap S act hs hr.1 hr.2 ht hB hp hq x v i w hcχ
  have hD := curvature_difference_endpoint_test hs hst ht S act hp hq x v i w hcχ
  change (∫ r in s..t, A r) = _ at hEq
  exact ⟨hInt.congr_uIoo hcongr,
    (intervalIntegral.integral_congr_uIoo hcongr).symm.trans (hEq.trans hD)⟩

private theorem curvature_kernel_component_duhamel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) (v : OneFormVal E) (i : Fin 2) (w : E) :
    let C := kernelComponentTest v i w
    C (q s y t x - oneFormHeatKernel (p s y t x)) =
      ∫ r in s..t, C (curvatureKernelDuhamelIntegrand S act B p q s y t x r) := by
  intro C
  let A (r : ℝ) (z : Torus2) := C (curvatureKernelDuhamelIntegrand S act B p q s z t x r)
  let D (z : Torus2) := C (q s z t x - oneFormHeatKernel (p s z t x))
  let θ := curvatureKernelPotentialSup S act B
  let I := ∫ u in s..t, θ u
  let K : C(Torus2, ℝ) := ⟨fun z => torusHeatKernel (t - s) (x - z),
    (continuous_torusHeatKernel (sub_pos.mpr hst)).comp (continuous_const.sub continuous_id)⟩
  let M (r : ℝ) := ((‖C‖ * Real.exp I) * ‖K‖) * θ r
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hθ := curvatureKernelPotentialSup_spec hst S act hBs
  have hM : IntervalIntegrable M volume s t :=
    (hθ.1.const_mul _).intervalIntegrable_of_Icc hst.le
  have hA (r : ℝ) (hr : r ∈ Ioo s t) : Continuous (A r) :=
    C.continuous.comp (continuous_curvatureKernelDuhamelIntegrand_source S act
      hs hr.1 hr.2 ht hB hp hq x)
  have hBound (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) : ‖A r z‖ ≤ M r := by
    have hθn : 0 ≤ θ r := (norm_nonneg _).trans (hθ.2 r (Ioo_subset_Icc_self hr) z)
    have hK : K z ≤ ‖K‖ := (Real.le_norm_self _).trans (K.norm_coe_le_norm z)
    calc
      _ ≤ ‖C‖ * ‖curvatureKernelDuhamelIntegrand S act B p q s z t x r‖ := C.le_opNorm _
      _ ≤ ‖C‖ * ((Real.exp I * K z) * θ r) := mul_le_mul_of_nonneg_left
        (norm_curvatureKernelDuhamelIntegrand_le S act hskew hs hr.1 hr.2 ht hB hp hq z x)
        (norm_nonneg _)
      _ ≤ ‖C‖ * ((Real.exp I * ‖K‖) * θ r) := by gcongr
      _ = M r := by dsimp only [M]; ring
  have hTests (ε : ℝ≥0) (hε : 0 < ε) :
      IntervalIntegrable (fun r => ∫ z, torusHeatKernel ε (y - z) * A r z) volume s t ∧
      (∫ r in s..t, ∫ z, torusHeatKernel ε (y - z) * A r z) =
        ∫ z, torusHeatKernel ε (y - z) * D z := by
    have he : (0 : ℝ) < ε := by exact_mod_cast hε
    exact integral_test_curvature_kernel_identity S act hskew hs hst ht hB hp hq x v i w
      (smooth_difference_flat_test he y)
  have hlim := tendsto_interval_flat_kernel_tests hst hA hM hBound y
    (fun ε hε => (hTests ε hε).1)
  have hQ := scalar_kernel_row_continuous (show IsFundamentalSolOn _ _ _ from hq) hs hst ht x
  have hP := scalar_kernel_row_continuous (show IsFundamentalSolOn _ _ _ from hp) hs hst ht x
  have hD : Continuous D :=
    C.continuous.comp (hQ.sub (oneFormHeatKernel.continuous.comp hP))
  have hDlim := tendsto_flat_kernel_tests (⟨D, hD⟩ : C(Torus2, ℝ)) y
  have heq : (fun ε : ℝ≥0 => ∫ r in s..t, ∫ z, torusHeatKernel ε (y - z) * A r z) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ≥0 => ∫ z, torusHeatKernel ε (y - z) * D z) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hTests ε hε).2
  exact tendsto_nhds_unique (hDlim.congr' heq.symm) hlim

/-- Signed Duhamel identity for the actual kernel difference on the
positive source-time domain. The curved solution supplies the forcing. -/
theorem isCovHeatKernelCurv_sub_oneFormHeatKernel_eq_duhamel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    q s y t x - oneFormHeatKernel (p s y t x) =
      ∫ r in s..t, curvatureKernelDuhamelIntegrand S act B p q s y t x r := by
  have hI := (intervalIntegrable_and_norm_curvatureKernelDuhamel_le S act hskew
    hs hst ht hB hp hq y x).1
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  apply ext_inner_left ℝ
  intro w
  let C := kernelComponentTest v i w
  change C (q s y t x - oneFormHeatKernel (p s y t x)) =
    C (∫ r in s..t, curvatureKernelDuhamelIntegrand S act B p q s y t x r)
  rw [← C.intervalIntegral_comp_comm hI]
  exact curvature_kernel_component_duhamel S act hskew hs hst ht hB hp hq y x v i w

/-- Zeroth-order difference estimate with the exact curvature potential
and the scalar heat kernel at the full time lag. -/
theorem norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    let I := ∫ r in s..t, curvatureKernelPotentialSup S act B r
    ‖q s y t x - oneFormHeatKernel (p s y t x)‖ ≤
      I * Real.exp I * torusHeatKernel (t - s) (x - y) := by
  intro I
  rw [isCovHeatKernelCurv_sub_oneFormHeatKernel_eq_duhamel S act hskew
    hs hst ht hB hp hq y x]
  exact (intervalIntegrable_and_norm_curvatureKernelDuhamel_le S act hskew
    hs hst ht hB hp hq y x).2

end Proofs
end YangMillsGlobal
