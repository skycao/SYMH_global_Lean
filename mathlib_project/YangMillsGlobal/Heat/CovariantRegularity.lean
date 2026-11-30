/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureKernelRowEnergy
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # Localized first covariant derivative estimates for Yang–Mills heat flow -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant gradient of a section, with the Hilbert norm on its two components. -/
@[expose] noncomputable def covariantGradient (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) : OneFormVal E :=
  WithLp.toLp 2 (fun j => covD act A j u x)

namespace Proofs

private noncomputable abbrev fieldLift {W : Type*} (f : ℝ → Torus2 → W)
    (q : ℝ × (Fin 2 → ℝ)) : W := f q.1 (torusProj q.2)

/-- For a forward Yang–Mills flow the first differentiated homogeneous
covariant heat equation is the curvature-coupled one-form equation.
The connection time derivative cancels the negative covariant divergence
from the spatial commutator. -/
theorem isClassicalSolOn_covariantGradient_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u) :
    IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b)
      (fun r => covariantGradient act (B r) (u r)) := by
  let g (r : ℝ) := covariantGradient act (B r) (u r)
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fieldLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨ha.trans_le h.1.1, h.1.2.trans hb⟩, h.2⟩)
  have hBi (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fieldLift (fun r y => B r y i))
      (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp_contDiffOn hBs
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro i
    have h₁ := contDiffOn_torusPartial_lift (f := u) hab (m := (⊤ : ℕ∞))
      (by simpa using hu.1) i
    have h₂ := (act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hBi i)).clm_apply hu.1
    exact h₁.add h₂
  · intro r hr x
    have hr' : r ∈ Ioo a b := by rwa [interior_Icc] at hr
    have hs : r ∈ Icc a b := Ioo_subset_Icc_self hr'
    have ht : r ∈ interior (Ioc 0 T) := by
      rw [interior_Ioc]
      exact ⟨ha.trans hr'.1, hr'.2.trans_le hb⟩
    have hAt (i : Fin 2) : ContDiff ℝ 2 ((fun y => B r y i) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun t y => B t y i) (hBi i) hs).of_le (by simp)
    have hUt : ContDiff ℝ 3 (u r ∘ torusProj) :=
      (contDiff_torusLift_slice (f := u) hu.1 hs).of_le (by simp)
    have hLocal (j : Fin 2) :
        HasDerivAt (fun t => g t x j) (covLapCurv S act (B r) (g r) x j) r := by
      have h := hasDerivAt_covD_heat_commutator S act hact hr (hu.1.of_le (by simp))
        (hu.2 r hr) hAt hUt j x (hB.2 r ht x)
      simpa only [g, covariantGradient, covLapCurv, covLapOneForm, curvAct, PiLp.toLp_apply,
        PiLp.add_apply, PiLp.smul_apply, sub_self, add_zero, PiLp.neg_apply, map_neg,
        LinearMap.neg_apply, add_assoc, neg_add_cancel] using h
    have hAll : HasDerivAt (fun t (j : Fin 2) => g t x j)
        (fun j => covLapCurv S act (B r) (g r) x j) r :=
      hasDerivAt_pi.mpr hLocal
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt r hAll

private theorem continuous_regularity_potential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fieldLift B) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => curvatureHeatPotential S act (B q.1) q.2) := by
  have hF (i j : Fin 2) : Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) : ContDiffOn ℝ 1 (fieldLift (fun r x => B r x k)) (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (i j : Fin 2) := contDiffOn_torusPartial_lift (f := fun r x => B r x j)
      hab (m := 0) (by simpa only [zero_add] using hc j) i
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hc i).continuousOn).clm_apply (hc j).continuousOn)
  change Continuous (fun q : Icc a b × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B q.1) q.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)

private theorem weighted_curvature_energy_of_subslab
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a r b : ℝ} (hr : r ∈ Ioo a b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : ContDiffOn ℝ 1 (fieldLift B) (Icc a b ×ˢ univ))
    {g : ℝ → Torus2 → OneFormVal E}
    (hg : IsClassicalSolOn (fun t => covLapCurv S act (B t)) (Icc a b) g)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fieldLift K) (Icc a b ×ˢ univ))
    (hKb : ∀ t ∈ Ioo a b, ∀ y, HasDerivAt (fun v => K v y) (-flatLap (K t) y) t)
    (hKn : ∀ t ∈ Icc a b, ∀ y, 0 ≤ K t y) :
    (∫ y, K b y * ‖g b y‖ ^ 2) ≤
      Real.exp (2 * ∫ t in r..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B t) z‖) *
        ∫ y, K r y * ‖g r y‖ ^ 2 := by
  let R (t : ℝ) (y : Torus2) := curvatureHeatPotential S act (B t) y
  have hs : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
  have hLift : Icc r b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    fun _ h => ⟨hs h.1, h.2⟩
  have hB' := hB.mono hLift
  have hR : Continuous (fun q : Icc r b × Torus2 => R q.1 q.2) :=
    continuous_regularity_potential S act hr.2 hB'
  have hg' : IsClassicalSolOn
      (fun t (f : Torus2 → OneFormVal E) y => covLapOneForm act (B t) f y + R t y (f y))
      (Icc r b) g := by
    refine ⟨hg.1.mono hLift, fun t ht y => ?_⟩
    have hd := hg.2 t (interior_mono hs ht) y
    simpa only [R, curvatureHeatPotential_apply, covLapCurv] using hd
  have he := integral_weighted_oneForm_norm_sq_add_covD_sq_le act hskew hr.2
    hB' hR hg' (hK.mono hLift) (fun t ht => hKb t ⟨hr.1.trans ht.1, ht.2⟩)
    (fun t ht => hKn t (hs ht))
  have hdis : 0 ≤ (∫ t in r..b, ∫ y, K t y * ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B t) j (fun z => g t z i) y‖ ^ 2) :=
    intervalIntegral.integral_nonneg hr.2.le (fun t ht => integral_nonneg (fun y =>
      mul_nonneg (hKn t (hs ht) y) (Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sq_nonneg _)))))
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) hdis)).trans he

/-- Localized square-energy smoothing at the terminal slice, with any smooth
nonnegative backward flat heat weight. The potential in the exponential is
the actual curvature term in the differentiated equation. -/
theorem two_mul_lag_mul_integral_weighted_covariantGradient_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun v => K v y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) :
    2 * (b - a) * (∫ y, K b y * ‖covariantGradient act (B b) (u b) y‖ ^ 2) ≤
      Real.exp (2 * ∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (∫ y, K a y * ‖u a y‖ ^ 2) := by
  let g (r : ℝ) := covariantGradient act (B r) (u r)
  let R (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y
  let κ (r : ℝ) := ⨆ y : Torus2, ‖R r y‖
  let E₁ (r : ℝ) := ∫ y, K r y * ‖g r y‖ ^ 2
  let Q := Real.exp (2 * ∫ r in a..b, κ r)
  have hBs : ContDiffOn ℝ 1 (fieldLift B) (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ h => ⟨⟨ha.trans_le h.1.1, h.1.2.trans hb⟩, h.2⟩)
  have hg := isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact ha hab hb hB hu
  have hR := continuous_regularity_potential S act hab hBs
  let RR : C(Icc a b × Torus2, OneFormVal E →L[ℝ] OneFormVal E) := ⟨_, hR⟩
  have hNorm (r : Icc a b) : κ r = ‖RR.curry r‖ :=
    (ContinuousMap.norm_eq_iSup_norm (RR.curry r)).symm
  have hκ : ContinuousOn κ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => κ r)
    simpa only [hNorm] using RR.curry.continuous.norm
  have hκn (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ κ r :=
    le_trans (norm_nonneg (RR.curry ⟨r, hr⟩)) (hNorm ⟨r, hr⟩).symm.le
  have hcK := continuous_torusLift_slab (f := K) hK.continuousOn
  have hcg := continuous_torusLift_slab (f := g) hg.1.continuousOn
  have hProd : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2 * ‖g q.1 q.2‖ ^ 2) :=
    hcK.mul (hcg.norm.pow 2)
  have hEcont : ContinuousOn E₁ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ∫ y, K r y * ‖g r y‖ ^ 2)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (f := fun (r : Icc a b) y => K r y * ‖g r y‖ ^ 2)
      hProd isCompact_univ
  have hGradient (r : ℝ) (hr : r ∈ Ioo a b) : E₁ b ≤ Q * E₁ r := by
    have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
    have he := weighted_curvature_energy_of_subslab S act hskew hr hBs hg hK hKb hKn
    have hκar := (hκ.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc
      (μ := volume) hr.1.le
    have hκrb := (hκ.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.2.le
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hκar hκrb
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hr.1.le
      (fun v hv => hκn v (Icc_subset_Icc_right hr.2.le hv))
    have hExp : Real.exp (2 * ∫ t in r..b, κ t) ≤ Q := by
      apply Real.exp_le_exp.mpr
      change 2 * (∫ t in r..b, κ t) ≤ 2 * ∫ t in a..b, κ t
      linarith
    have hEr : 0 ≤ E₁ r :=
      integral_nonneg (fun y => mul_nonneg (hKn r (Ioo_subset_Icc_self hr) y) (sq_nonneg _))
    exact he.trans (mul_le_mul_of_nonneg_right hExp hEr)
  have hInt := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (intervalIntegrable_const (c := E₁ b))
    ((hEcont.const_mul Q).intervalIntegrable_of_Icc (μ := volume) hab.le) hGradient
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hInt
  have hBase := integral_weighted_norm_sq_add_integral_covD_sq_eq act hskew hab hBs hu hK hKb
  simp only [E₁, g, covariantGradient, PiLp.norm_sq_eq_of_L2] at hInt
  have hBaseEnd : 0 ≤ ∫ y, K b y * ‖u b y‖ ^ 2 :=
    integral_nonneg (fun y => mul_nonneg (hKn b (right_mem_Icc.mpr hab.le) y) (sq_nonneg _))
  have hbase := (le_add_of_nonneg_left hBaseEnd).trans hBase.le
  have h := mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg (2 * ∫ r in a..b, κ r))
  change 2 * (b - a) * E₁ b ≤ Q * ∫ y, K a y * ‖u a y‖ ^ 2
  simp only [E₁, g, covariantGradient, PiLp.norm_sq_eq_of_L2]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by
      convert h using 1
      ring)

private theorem torusPartial_reflect (f : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  have heq : (fun t : ℝ => f (x - (y + Pi.single j (t : AddCircle (2 * Real.pi))))) =
      (fun t : ℝ => f (x - y + Pi.single j ((-t : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext t
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun t : ℝ => f (x - y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0

private theorem flatLap_reflect (f : Torus2 → ℝ) (x y : Torus2) :
    flatLap (fun z => f (x - z)) y = flatLap f (x - y) := by
  unfold flatLap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show torusPartial j (fun z => f (x - z)) =
      -(fun z => torusPartial j f (x - z)) from
    funext (fun z => torusPartial_reflect f j x z)]
  rw [show torusPartial j (-(fun z => torusPartial j f (x - z))) y =
      -torusPartial j (fun z => torusPartial j f (x - z)) y from by
    unfold torusPartial
    change deriv (-(fun t : ℝ => torusPartial j f (x - (y + Pi.single j
      (t : AddCircle (2 * Real.pi)))))) 0 = _
    exact deriv.neg]
  rw [torusPartial_reflect, neg_neg]

private theorem is_backward_flatHeat_weight {a b δ : ℝ} (hδ : 0 < δ) (x : Torus2) :
    let K := fun r y => torusHeatKernel (b + δ - r) (x - y)
    ContDiffOn ℝ 2 (fieldLift K) (Icc a b ×ˢ univ) ∧
    (∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun v => K v y) (-flatLap (K r) y) r) ∧
    (∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y) := by
  let K := fun (r : ℝ) (y : Torus2) => torusHeatKernel (b + δ - r) (x - y)
  change ContDiffOn ℝ 2 (fieldLift K) (Icc a b ×ˢ univ) ∧ _ ∧ _
  have hpos (r : ℝ) (hr : r ≤ b) : 0 < b + δ - r := by linarith
  refine ⟨?_, ?_, fun r hr y => (torusHeatKernel_pos (hpos r hr.2) (x - y)).le⟩
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    let P (q : ℝ × (Fin 2 → ℝ)) := (b + δ - q.1, ξ - q.2)
    have hP : ContDiff ℝ 2 P :=
      (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
    have hEq : fieldLift K =
        (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel q.1 (torusProj q.2)) ∘ P := by
      funext q
      unfold fieldLift K
      rw [← hξ]
      apply congrArg (torusHeatKernel (b + δ - q.1))
      funext i
      exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (q.2 i)).symm
    rw [hEq]
    exact (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp hP.contDiffOn
      (fun q hq => ⟨hpos q.1 hq.1.2, mem_univ _⟩)
  · intro r hr y
    let τ := b + δ - r
    have hτ : 0 < τ := hpos r hr.2.le
    obtain ⟨ξ, hξ⟩ := torusProj_surjective (x - y)
    have hs : ContDiffOn ℝ 1 (fun t => torusHeatKernel t (x - y)) (Ioi 0) := by
      rw [← hξ]
      exact (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht => ⟨ht, mem_univ _⟩)
    have hd := (hs.contDiffAt (Ioi_mem_nhds hτ)).differentiableAt (by simp) |>.hasDerivAt
    rw [deriv_torusHeatKernel_eq_sum_torusPartial hτ] at hd
    have hInner : HasDerivAt (fun v : ℝ => b + δ - v) (-1) r :=
      (hasDerivAt_id r).const_sub (b + δ)
    have hc := hd.comp r hInner
    change HasDerivAt (fun v => K v y) (-flatLap (K r) y) r
    rw [show flatLap (K r) y = flatLap (torusHeatKernel τ) (x - y) from
      flatLap_reflect (torusHeatKernel τ) x y]
    simpa only [mul_neg, mul_one, Function.comp_def, flatLap, K] using hc

/-- Pointwise first covariant derivative smoothing at the terminal slice.
The squared datum is localized by the flat heat kernel at exactly the elapsed
time. The exponential records the integrated norm of the actual curvature action. -/
theorem two_mul_lag_mul_norm_covariantGradient_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    (x : Torus2) :
    2 * (b - a) * ‖covariantGradient act (B b) (u b) x‖ ^ 2 ≤
      Real.exp (2 * ∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        ∫ y, torusHeatKernel (b - a) (x - y) * ‖u a y‖ ^ 2 := by
  let g := covariantGradient act (B b) (u b)
  let Q := Real.exp (2 * ∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  have hg := isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact ha hab hb hB hu
  let F : C(Torus2, ℝ) :=
    ⟨fun y => ‖g y‖ ^ 2, (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun r => covariantGradient act (B r) (u r))
        hg.1 (right_mem_Icc.mpr hab.le)).continuous).norm.pow 2⟩
  let G : C(Torus2, ℝ) :=
    ⟨fun y => ‖u a y‖ ^ 2, (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hab.le)).continuous).norm.pow 2⟩
  let d := Real.toNNReal (b - a)
  have hd : (d : ℝ) = b - a := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  let P (ε : ℝ≥0) := 2 * (b - a) * flatHeatEvolution ε F x
  let H (ε : ℝ≥0) := Q * flatHeatEvolution (d + ε) G x
  have hP : Continuous P :=
    ((ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_flatHeatEvolution F)).const_mul _
  have hH : Continuous H :=
    (((ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_flatHeatEvolution G)).comp
      (continuous_const.add continuous_id)).const_mul _
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), P ε ≤ H ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨hK, hKb, hKn⟩ := is_backward_flatHeat_weight (a := a) (b := b) hε' x
    have hw := two_mul_lag_mul_integral_weighted_covariantGradient_sq_le
      S act hact hskew ha hab hb hB hu hK hKb hKn
    dsimp only [P, H]
    rw [flatHeatEvolution_apply_pos_kernel_sub hε',
      flatHeatEvolution_apply_pos_kernel_sub (show (0 : ℝ) < ↑(d + ε) from by
        rw [NNReal.coe_add, hd]
        linarith)]
    simp only [NNReal.coe_add, hd, smul_eq_mul, F, G, ContinuousMap.coe_mk]
    simpa only [g, Q, show b + (ε : ℝ) - b = ε by ring,
      show b + (ε : ℝ) - a = b - a + ε by ring] using hw
  have hEnd := le_of_tendsto_of_tendsto hP.continuousWithinAt hH.continuousWithinAt hpos
  change P 0 ≤ H 0 at hEnd
  dsimp only [P, H] at hEnd
  rw [flatHeatEvolution_zero, ContinuousLinearMap.id_apply, add_zero,
    flatHeatEvolution_apply_pos_kernel_sub (show (0 : ℝ) < ↑d from hd ▸ sub_pos.mpr hab)] at hEnd
  simpa only [hd, smul_eq_mul, Q, F, G, ContinuousMap.coe_mk, g] using hEnd

private theorem flat_convolution_translate {d : ℝ} (hd : 0 < d) (x y : Torus2) :
    (∫ z, torusHeatKernel d (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (2 * d) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel d (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel d ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := by
      simpa only [two_mul] using integral_torusHeatKernel_mul_sub hd hd (x - y)

private theorem torusHeatKernel_le_diagonal {d : ℝ} (hd : 0 < d) (x : Torus2) :
    torusHeatKernel d x ≤ torusHeatKernel d 0 := by
  let c := d / 2
  have hc : 0 < c := half_pos hd
  have hdc : 2 * c = d := by dsimp [c]; ring
  let f (z : Torus2) := torusHeatKernel c (x - z)
  let g (z : Torus2) := torusHeatKernel c z
  have hf : Continuous f := (continuous_torusHeatKernel hc).comp
    (continuous_const.sub continuous_id)
  have hg : Continuous g := continuous_torusHeatKernel hc
  have hfI : Integrable (fun z => f z ^ 2) volume :=
    (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgI : Integrable (fun z => g z ^ 2) volume :=
    (hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfg : Integrable (fun z => f z * g z) volume :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_mono (hfg.const_mul 2) (hfI.add hgI)
    (fun z => show 2 * (f z * g z) ≤ f z ^ 2 + g z ^ 2 by nlinarith [sq_nonneg (f z - g z)])
  change (∫ z, 2 * (f z * g z)) ≤ ∫ z, f z ^ 2 + g z ^ 2 at h
  rw [integral_const_mul, integral_add hfI hgI] at h
  have hfEq : (∫ z, f z ^ 2) = torusHeatKernel (2 * c) 0 :=
    integral_torusHeatKernel_sub_sq hc x
  have hgEq : (∫ z, g z ^ 2) = torusHeatKernel (2 * c) 0 := by
    change (∫ z, torusHeatKernel c z ^ 2) = _
    rw [← integral_neg_eq_self (fun z : Torus2 => torusHeatKernel c z ^ 2) volume]
    simpa only [zero_sub] using integral_torusHeatKernel_sub_sq hc (0 : Torus2)
  have hprod : (∫ z, f z * g z) = torusHeatKernel (2 * c) x := by
    simpa only [f, g, sub_zero] using flat_convolution_translate hc x 0
  rw [hfEq, hgEq, hprod, hdc] at h
  linarith

private theorem integral_flat_convolution_sq_le {d : ℝ} (hd : 0 < d) (x y : Torus2) :
    (∫ z, torusHeatKernel d (x - z) * torusHeatKernel d (z - y) ^ 2) ≤
      torusHeatKernel d 0 * torusHeatKernel (2 * d) (x - y) := by
  let f (z : Torus2) := torusHeatKernel d (x - z)
  let g (z : Torus2) := torusHeatKernel d (z - y)
  have hf : Continuous f :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hg : Continuous g :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ z, torusHeatKernel d 0 * (f z * g z) := by
      refine integral_mono
        ((hf.mul (hg.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hf.mul hg).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have h : g z * g z ≤ torusHeatKernel d 0 * g z :=
        mul_le_mul_of_nonneg_right (torusHeatKernel_le_diagonal hd (z - y))
          (torusHeatKernel_pos hd (z - y)).le
      simpa only [f, g, pow_two, mul_left_comm] using
        mul_le_mul_of_nonneg_left h (torusHeatKernel_pos hd (x - z)).le
    _ = _ := by rw [integral_const_mul, flat_convolution_translate hd x y]

private theorem continuous_positive_kernel_pair
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hp.1.continuousOn.comp (continuous_const.prodMk
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem pointwise_covariantGradient_kernel_diagonal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) (w : E) :
    (t - s) * ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
      Real.exp (2 * ∫ r in ((s + t) / 2)..t, ⨆ z : Torus2,
        ‖curvatureHeatPotential S act (B r) z‖) *
        (‖w‖ ^ 2 * torusHeatKernel ((t - s) / 2) 0 * torusHeatKernel (t - s) (x - y)) := by
  let a := (s + t) / 2
  let d := (t - s) / 2
  let Q := Real.exp (2 * ∫ r in a..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hd₁ : a - s = d := by dsimp [a, d]; ring
  have hd₂ : t - a = d := by dsimp [a, d]; ring
  have hd : 0 < d := half_pos (sub_pos.mpr hst)
  have hF : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fieldLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨(hs.trans hsa).trans_le h.1.1, h.1.2⟩, h.2⟩)
  let f (z : Torus2) := p s y a z w
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := by
    obtain ⟨η, hη⟩ := torusProj_surjective y
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => p s y a (torusProj z) w)
    rw [← hη]
    exact (ContinuousLinearMap.apply ℝ E w).contDiff.comp
      (hF.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hat.le.trans ht⟩))
  obtain ⟨u, hu, hua, hRep⟩ := hF.2 a ⟨hs.trans hsa, hat.trans_le ht⟩ f hf
  have hu' : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a t) u :=
    ⟨hu.1.mono (fun _ h => ⟨Icc_subset_Icc_right ht h.1, h.2⟩),
      fun r hr => hu.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  have hright : Continuous (fun z => p s y a z) :=
    (continuous_positive_kernel_pair hF hs hsa (hat.le.trans ht)).comp
      (continuous_const.prodMk continuous_id)
  have hut : u t = fun z => p s y t z w := by
    funext z
    rw [hRep t ⟨hat, ht⟩ z, isCovHeatKernel_comp act hskew hp hs hsa hat ht hBa y z]
    have hleft : Continuous (fun v => p a v t z) :=
      (continuous_positive_kernel_pair hF (hs.trans hsa) hat ht).comp
        (continuous_id.prodMk continuous_const)
    have hInt : Integrable (fun v => (p a v t z).comp (p s y a v)) volume :=
      (hleft.clm_comp hright).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hInt w).symm
  have hloc := two_mul_lag_mul_norm_covariantGradient_sq_le S act hact hskew
    (hs.trans hsa) hat ht hB hu' x
  rw [hut, hua, hd₂, show 2 * d = t - s by dsimp [d]; ring] at hloc
  have hBslice (r : ℝ) (hr : r ∈ Ioo s a) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp))
      ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩
  have hFlat (z : Torus2) : ‖f z‖ ≤ torusHeatKernel d (z - y) * ‖w‖ := by
    have hpt := norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      act hskew hp hs hsa (hat.le.trans ht) hBslice y z
    rw [hd₁] at hpt
    exact ((p s y a z).le_opNorm w).trans (mul_le_mul_of_nonneg_right hpt (norm_nonneg _))
  have hK₁ : Continuous (fun z => torusHeatKernel d (x - z)) :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hK₂ : Continuous (fun z => torusHeatKernel d (z - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  have hbound : (∫ z, torusHeatKernel d (x - z) * ‖f z‖ ^ 2) ≤
      ‖w‖ ^ 2 * (∫ z, torusHeatKernel d (x - z) * torusHeatKernel d (z - y) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono
      ((hK₁.mul ((hright.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (((hK₁.mul (hK₂.pow 2)).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_
    intro z
    calc
      _ ≤ torusHeatKernel d (x - z) * (torusHeatKernel d (z - y) * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFlat z) 2)
          (torusHeatKernel_pos hd (x - z)).le
      _ = _ := by rw [mul_pow]; ring
  have hh := hbound.trans
    (mul_le_mul_of_nonneg_left (integral_flat_convolution_sq_le hd x y) (sq_nonneg ‖w‖))
  have hh' := hloc.trans (mul_le_mul_of_nonneg_left hh (show 0 ≤ Q from Real.exp_nonneg _))
  simpa only [Q, a, d, show 2 * ((t - s) / 2) = t - s by ring, mul_assoc] using hh'

/-- Quantitative first terminal derivative of the actual scalar covariant
kernel. The Gaussian spatial profile is given by the flat torus heat kernel.
The forward differentiated equation costs the exact integrated curvature
potential on the later half-slab. -/
theorem exists_norm_covariantGradient_isCovHeatKernel_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
        Real.exp (2 * ∫ r in ((s + t) / 2)..t, ⨆ z : Torus2,
          ‖curvatureHeatPotential S act (B r) z‖) *
          (C * ‖w‖ ^ 2 * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨4 * C, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hst₁ y x w
  let τ := t - s
  let Q := Real.exp (2 * ∫ r in ((s + t) / 2)..t, ⨆ z : Torus2,
    ‖curvatureHeatPotential S act (B r) z‖)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hDiag := hFlat (τ / 4) (by positivity) (by dsimp [τ]; linarith)
  rw [show 2 * (τ / 4) = τ / 2 by ring] at hDiag
  have h := pointwise_covariantGradient_kernel_diagonal S act hact hskew hB hp hs hst ht y x w
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiag (sq_nonneg ‖w‖))
      (torusHeatKernel_pos hτ (x - y)).le) (show 0 ≤ Q from Real.exp_nonneg _))
  change τ * _ ≤ Q * (‖w‖ ^ 2 * (C / (τ / 4)) * torusHeatKernel τ (x - y)) at h'
  have hC' : Q * (‖w‖ ^ 2 * (C / (τ / 4)) * torusHeatKernel τ (x - y)) =
      (Q * ((4 * C) * ‖w‖ ^ 2 * torusHeatKernel τ (x - y) / τ ^ 2)) * τ := by
    field_simp [ne_of_gt hτ]
  rw [hC', mul_comm τ] at h'
  exact (mul_le_mul_iff_of_pos_right hτ).mp h'

end Proofs
end YangMillsGlobal
