/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.CovariantRegularity

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # First source derivative of the backward adjoint covariant heat kernel -/

public section
namespace YangMillsGlobal
open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The forcing in the first differentiated scalar equation for a reversed
Yang–Mills connection. The convention for `covDivCurvature` is the negative
covariant divergence, so its action occurs with sign plus in reversed time. -/
@[expose] noncomputable def reverseCovariantGradientForce (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (y : Torus2)
    (v : E) : OneFormVal E :=
  (2 : ℝ) • WithLp.toLp 2 (fun j => act (covDivCurvature S A y j) v)

/-- The source-side control uses the original time (r) and the square root
of that time on the divergence term. These weights become the positive
time margin under reversal. -/
@[expose] noncomputable def sourceCovariantGradientControlSq (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  (∫ r in s..t, r * (⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S act (B r) z‖) ^ 2) +
    (∫ r in s..t, Real.sqrt r * (2 * ‖act.toContinuousBilinearMap‖ *
      (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖))) ^ 2

namespace Proofs

private noncomputable abbrev backwardLift {W : Type*} (f : ℝ → Torus2 → W)
    (q : ℝ × (Fin 2 → ℝ)) : W := f q.1 (torusProj q.2)

private theorem smooth_reverse_connection (S : YMHSetting n 𝔨 V) {a b σ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (ha : 0 < σ - b) (hb : σ - a ≤ T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift (fun r => B (σ - r))) (Icc a b ×ˢ univ) := by
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => (σ - q.1, q.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact hB.1.comp hQ.contDiffOn (fun q hq =>
    ⟨⟨ha.trans_le (sub_le_sub_left hq.1.2 σ), (sub_le_sub_left hq.1.1 σ).trans hb⟩, hq.2⟩)

/-- The reversed connection has time derivative equal to the frozen
covariant divergence, with the sign opposite to the forward flow. -/
theorem hasDerivAt_ymFlow_reverse_connection (S : YMHSetting n 𝔨 V) {σ r T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hr : 0 < σ - r) (ht : σ - r < T) (y : Torus2) :
    HasDerivAt (fun v => B (σ - v) y) (covDivCurvature S (B (σ - r)) y) r := by
  have hr' : σ - r ∈ interior (Ioc (0 : ℝ) T) := by
    rw [interior_Ioc]
    exact ⟨hr, ht⟩
  simpa only [neg_neg] using (hB.2 (σ - r) hr' y).comp_const_sub σ r

/-- The first derivative in reversed time evolves by the curvature-coupled
one-form operator and the additional divergence force. Both contributions
from the commutator have coefficient two. -/
theorem reverse_covariantGradient_evolution
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b σ T : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc a b) u) :
    let g := fun r => covariantGradient act (B (σ - r)) (u r)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => g q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun v => g v y)
      (covLapCurv S act (B (σ - r)) (g r) y +
        reverseCovariantGradientForce S act (B (σ - r)) y (u r y)) r := by
  let A (r : ℝ) := B (σ - r)
  let g (r : ℝ) := covariantGradient act (A r) (u r)
  have hA := smooth_reverse_connection S hB ha hb
  have hAi (i : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift (fun r y => A r y i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp_contDiffOn hA
  change ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift g) (Icc a b ×ˢ univ) ∧ _
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro j
    have hp := contDiffOn_torusPartial_lift (f := u) hab (m := (⊤ : ℕ∞))
      (by simpa using hu.1) j
    have hact' := (act.toContinuousBilinearMap.contDiff.comp_contDiffOn
      (hAi j)).clm_apply hu.1
    exact hp.add hact'
  · intro r hr y
    have hrI : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hr' : r ∈ interior (Icc a b) := by rwa [interior_Icc]
    have hAt (j : Fin 2) : ContDiff ℝ 2 ((fun y => A r y j) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun r y => A r y j) (hAi j) hrI).of_le (by simp)
    have hUt : ContDiff ℝ 3 (u r ∘ torusProj) :=
      (contDiff_torusLift_slice (f := u) hu.1 hrI).of_le (by simp)
    have hDA := hasDerivAt_ymFlow_reverse_connection S hB
      (ha.trans_le (sub_le_sub_left hr.2.le σ)) ((sub_lt_sub_left hr.1 σ).trans_le hb) y
    let D := covLapCurv S act (A r) (g r) y +
      reverseCovariantGradientForce S act (A r) y (u r y)
    have hD (j : Fin 2) : HasDerivAt (fun v => g v y j) (D j) r := by
      have h := hasDerivAt_covD_heat_commutator S act hact hr' (hu.1.of_le (by simp))
        (hu.2 r hr') hAt hUt j y hDA
      simpa only [D, g, A, reverseCovariantGradientForce, covariantGradient, covLapCurv,
        covLapOneForm, curvAct, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
        sub_self, add_zero, add_assoc, two_smul] using h
    have hD' : HasDerivAt (fun v (j : Fin 2) => g v y j) (fun j => D j) r :=
      hasDerivAt_pi.mpr hD
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt r hD'

/-- The actual scalar adjoint row is a smooth reversed covariant heat
solution over any slab lying strictly between source zero and the diagonal. -/
theorem isClassicalSolOn_isCovHeatKernel_adjoint_reverse
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T t σ a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc (σ - b) T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < σ - b) (hgap : σ - a < t) (ht : t ≤ T)
    (x : Torus2) (w : E) :
    IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc a b)
      (fun r y => (p (σ - r) y t x).adjoint w) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Z (q : ℝ × (Fin 2 → ℝ)) := (σ - q.1, q.2, t, ξ)
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z :=
    (contDiff_const.sub contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  have hKernel : ContDiffOn ℝ (⊤ : ℕ∞)
      (backwardLift (fun r y => p (σ - r) y t (torusProj ξ))) (Icc a b ×ˢ univ) :=
    hp.1.comp hZ.contDiffOn (fun q hq =>
      ⟨hs.trans_le (sub_le_sub_left hq.1.2 σ), (sub_le_sub_left hq.1.1 σ).trans_lt hgap, ht⟩)
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContDiff ℝ (⊤ : ℕ∞) (fun M : E →L[ℝ] E => M.adjoint w) :=
    (ContinuousLinearMap.apply ℝ E w).contDiff.comp adj.contDiff
  refine ⟨hAdj.comp_contDiffOn hKernel, ?_⟩
  intro r hr y
  have hrI := interior_subset hr
  have hlow : σ - b ≤ σ - r := sub_le_sub_left hrI.2 σ
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift B) (Icc (σ - r) T ×ˢ univ) :=
    hB.mono (fun _ hq => ⟨Icc_subset_Icc_left hlow hq.1, hq.2⟩)
  have hD := hasDerivAt_isCovHeatKernel_adjoint_source act hskew hB' hp
    (hs.trans_le hlow) ((sub_le_sub_left hrI.1 σ).trans_lt hgap) ht y (torusProj ξ) w
  simpa only [neg_neg] using hD.comp_const_sub σ r

/-- In the original source coordinate the differentiated row equation has
the negative of both the curvature-coupled operator and the divergence force. -/
theorem hasDerivAt_covariantGradient_isCovHeatKernel_adjoint_source
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) (w : E) :
    let u := fun r z => (p r z t x).adjoint w
    let g := fun r => covariantGradient act (B r) (u r)
    HasDerivAt (fun r => g r y)
      (-(covLapCurv S act (B s) (g s) y +
        reverseCovariantGradientForce S act (B s) y (u s y))) s := by
  let σ := (s + t) / 2
  let b := σ - s / 2
  have hbs : σ - b = s / 2 := by dsimp only [b]; ring
  have hs' : 0 < σ - b := by rw [hbs]; positivity
  have hσ : σ - 0 < t := by dsimp [σ]; linarith
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift B) (Icc (σ - b) T ×ˢ univ) :=
    hB.1.mono (fun _ hq => ⟨⟨hs'.trans_le hq.1.1, hq.1.2⟩, hq.2⟩)
  have hu := isClassicalSolOn_isCovHeatKernel_adjoint_reverse act hskew hB' hp
    hs' hσ ht x w
  have hr : σ - s ∈ Ioo 0 b := by constructor <;> dsimp [σ, b] <;> linarith
  have h := reverse_covariantGradient_evolution S act hact (hr.1.trans hr.2)
    hs' (hσ.le.trans ht) hB hu
  simpa only [sub_sub_cancel, Function.comp_def] using (h.2 (σ - s) hr y).comp_const_sub σ s

private theorem continuous_slab_time_deriv {P : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b) (hP : ContDiffOn ℝ 1 (backwardLift P) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 =>
      derivWithin (fun r => P r p.2) (Icc a b) p.1) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hDiff : ContDiffOn ℝ 0 (fderivWithin ℝ (backwardLift P) D) D :=
    hP.fderivWithin hD (by norm_num)
  refine continuous_torusLift_slab (f := fun r y => derivWithin (fun s => P s y) (Icc a b) r)
    (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn hDiff).continuousOn.congr ?_)
  rintro ⟨r, ξ⟩ h
  have he : HasDerivAt (fun s : ℝ => (s, ξ)) e r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r ξ)
  have hmap : MapsTo (fun s : ℝ => (s, ξ)) (Icc a b) D := fun _ ht => ⟨ht, mem_univ ξ⟩
  have hcomp := (hP.differentiableOn (by norm_num) (r, ξ) h).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt r he.hasDerivWithinAt hmap
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab r h.1)

private theorem continuous_slab_laplacian {P : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b) (hP : ContDiffOn ℝ 2 (backwardLift P) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => flatLap (P p.1) p.2) := by
  unfold flatLap
  refine continuous_finsetSum _ fun j _ => ?_
  have h₁ := contDiffOn_torusPartial_lift (f := P) hab (m := 1)
    (by simpa only [one_add_one_eq_two] using hP) j
  have h₂ := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (P r)) hab (m := 0)
    (by simpa only [zero_add] using h₁) j
  exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (P r)))
    h₂.continuousOn

private theorem slab_hasDerivAt_continuousMap {P D : ℝ → C(Torus2, ℝ)} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hD : Continuous D)
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => P s x) (D r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt P (D r) r := by
  have hp := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hp.const_add (P a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hc := ev.continuous.comp_continuousOn (hP.mono (Icc_subset_Icc_right ht.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun q hq => hd q ⟨hq.1, hq.2.trans ht.2⟩ x)
    ((ev.continuous.comp hD).intervalIntegrable a t)
  change (∫ q in a..t, ev (D q)) = P t x - P a x at hi
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hi
  change P t x = P a x + ev (∫ q in a..t, D q)
  rw [hi]
  ring

private theorem flatLap_const_mul (c : ℝ) (P : Torus2 → ℝ) (y : Torus2) :
    flatLap (fun z => c * P z) y = c * flatLap P y := by
  have h (j : Fin 2) (f : Torus2 → ℝ) :
      torusPartial j (fun z => c * f z) = fun z => c * torusPartial j f z := by
    funext z
    exact deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j P, h j (torusPartial j P)])

private theorem flatHeat_apply_nonpos {d : ℝ} (hd : 0 < d)
    {f : C(Torus2, ℝ)} (hf : ∀ y, f y ≤ 0) (x : Torus2) :
    flatHeatEvolution (Real.toNNReal d) f x ≤ 0 := by
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hd.le]),
    Real.coe_toNNReal _ hd.le]
  exact integral_nonpos (fun y =>
    mul_nonpos_of_nonneg_of_nonpos (torusHeatKernel_pos hd _).le (hf y))

private theorem scalar_subsolution_flatHeat_comparison {a b : ℝ} (hab : a < b)
    {P : ℝ → Torus2 → ℝ} (hP : ContDiffOn ℝ 2 (backwardLift P) (Icc a b ×ˢ univ))
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hsub : ∀ r ∈ Ioo a b, ∀ y,
      deriv (fun s => P s y) r - flatLap (P r) y ≤ α r * P r y)
    (x : Torus2) :
    P b x ≤ Real.exp (∫ r in a..b, α r) *
      (∫ y, torusHeatKernel (b - a) (x - y) * P a y) := by
  let I := Icc a b
  let M : C(I, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hab.le M
  have hβ : Continuous β := M.continuous.Icc_extend'
  have hβα {r : ℝ} (hr : r ∈ I) : β r = α r := by
    rw [show β = IccExtend hab.le M from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let μ (r : ℝ) := Real.exp (-(∫ s in a..r, β s))
  have hμ : Continuous μ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := volume) (fun a r => hβ.intervalIntegrable a r) a).neg
  have hμD (r : ℝ) :
      HasDerivAt μ (-(β r) * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hβ.intervalIntegrable a r)
      hβ.aestronglyMeasurable.stronglyMeasurableAtFilter hβ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  let Δ (r : ℝ) (y : Torus2) := flatLap (P r) y
  let v (r : ℝ) (y : Torus2) := derivWithin (fun s => P s y) I r
  have hp := continuous_torusLift_slab (f := P) hP.continuousOn
  have hΔ : Continuous (fun p : I × Torus2 => Δ p.1 p.2) := continuous_slab_laplacian hab hP
  have hv : Continuous (fun p : I × Torus2 => v p.1 p.2) :=
    continuous_slab_time_deriv hab (hP.of_le (by norm_num))
  have hμ' : Continuous (fun p : I × Torus2 => μ p.1) := hμ.comp
    (continuous_subtype_val.comp continuous_fst)
  have hβ' : Continuous (fun p : I × Torus2 => β p.1) := hβ.comp
    (continuous_subtype_val.comp continuous_fst)
  let W : C(I, C(Torus2, ℝ)) := (⟨_, hμ'.mul hp⟩ : C(I × Torus2, ℝ)).curry
  let D : C(I, C(Torus2, ℝ)) :=
    (⟨_, hμ'.mul (hv.sub (hβ'.mul hp))⟩ : C(I × Torus2, ℝ)).curry
  let R : C(I, C(Torus2, ℝ)) :=
    (⟨_, hμ'.mul ((hv.sub (hβ'.mul hp)).sub hΔ)⟩ : C(I × Torus2, ℝ)).curry
  let w := IccExtend hab.le W
  let d := IccExtend hab.le D
  let F := IccExtend hab.le R
  have hw : Continuous w := W.continuous.Icc_extend'
  have hd : Continuous d := D.continuous.Icc_extend'
  have hF : Continuous F := R.continuous.Icc_extend'
  have wval {r : ℝ} (hr : r ∈ I) (y : Torus2) : w r y = μ r * P r y := by
    rw [show w = IccExtend hab.le W from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have dval {r : ℝ} (hr : r ∈ I) (y : Torus2) : d r y = μ r * (v r y - β r * P r y) := by
    rw [show d = IccExtend hab.le D from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have Fval {r : ℝ} (hr : r ∈ I) (y : Torus2) :
      F r y = μ r * (v r y - β r * P r y - Δ r y) := by
    rw [show F = IccExtend hab.le R from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have hPd (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) : HasDerivAt (fun s => P s y) (v r y) r := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hs : ContDiffOn ℝ 2 (fun s => P s (torusProj ξ)) I :=
      hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)
    exact (hs.differentiableOn (by norm_num) r (Ioo_subset_Icc_self hr)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hwd (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun s => w s y) (d r y) r := by
    have hp' := (hμD r).mul (hPd r hr y)
    have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioo a b := Ioo_mem_nhds hr.1 hr.2
    have hp'' := hp'.congr_of_eventuallyEq
      (hNear.mono (fun s hs => wval (Ioo_subset_Icc_self hs) y))
    rw [dval (Ioo_subset_Icc_self hr)]
    convert hp'' using 1
    ring
  have hsol := flatHeatEvolution_duhamel (a := a) (t := b)
    (u := w) (v := d) (F := F) hab.le hw.continuousOn hF.continuousOn
    (fun r hr => slab_hasDerivAt_continuousMap hw.continuousOn hd hwd hr)
    (fun r hr => by
      rw [show (w r ∘ torusProj) = fun ξ => μ r * P r (torusProj ξ) from
        funext (fun ξ => wval (Ioo_subset_Icc_self hr) (torusProj ξ))]
      exact contDiff_const.mul (contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self hr)))
    (fun r hr y => by
      have hr' := Ioo_subset_Icc_self hr
      change d r y = flatLap (w r) y + F r y
      rw [show (w r : Torus2 → ℝ) = fun z => μ r * P r z from funext (wval hr'),
        flatLap_const_mul, dval hr', Fval hr']
      dsimp only [Δ]
      ring)
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hInt := intervalIntegrable_flatHeatEvolution_delay (t := b)
    (hF.continuousOn : ContinuousOn F (uIcc a b))
  have hX := congrArg (fun f : C(Torus2, ℝ) => f x) hsol
  change w b x = flatHeatEvolution (Real.toNNReal (b - a)) (w a) x +
    ev (∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r)) at hX
  rw [← ev.intervalIntegral_comp_comm hInt] at hX
  change w b x = flatHeatEvolution (Real.toNNReal (b - a)) (w a) x +
    ∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r) x at hX
  have hc : ContinuousOn (fun r => flatHeatEvolution (Real.toNNReal (b - r)) (F r) x) I :=
    ev.continuous.comp_continuousOn (continuousOn_flatHeatEvolution_delay hF.continuousOn b)
  have hi : (∫ r in a..b, flatHeatEvolution (Real.toNNReal (b - r)) (F r) x) ≤ 0 := by
    simpa only [intervalIntegral.integral_const, smul_zero] using
      (intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        (hc.intervalIntegrable_of_Icc (μ := volume) hab.le) (intervalIntegrable_const (c := 0))
        (fun r hr => flatHeat_apply_nonpos (sub_pos.mpr hr.2) (x := x) (fun y => by
          have hr' := Ioo_subset_Icc_self hr
          rw [Fval hr', hβα hr', ← (hPd r hr y).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by
            dsimp only [Δ]
            linarith only [hsub r hr y]))))
  have hcmp : w b x ≤ flatHeatEvolution (Real.toNNReal (b - a)) (w a) x := by
    linarith only [hX, hi]
  have hαβ : (∫ r in a..b, β r) = ∫ r in a..b, α r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab.le] at hr
    exact hβα hr
  have hInit (y : Torus2) : w a y = P a y := by
    rw [wval (left_mem_Icc.mpr hab.le)]
    simp [μ]
  rw [wval (right_mem_Icc.mpr hab.le), flatHeatEvolution_apply_pos_kernel_sub
    (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]; exact sub_pos.mpr hab),
    Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)] at hcmp
  simp only [smul_eq_mul, hInit, μ, hαβ] at hcmp
  have h := mul_le_mul_of_nonneg_left hcmp (Real.exp_nonneg (∫ r in a..b, α r))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

private theorem flatLap_add_smooth {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (y : Torus2) :
    flatLap (fun z => f z + g z) y = flatLap f y + flatLap g y := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h₁ := torusPartial_add_lift (hf.differentiable (by norm_num))
    (hg.differentiable (by norm_num)) j
  have h₂ := torusPartial_add_lift (differentiable_torusPartial_lift hf j)
    (differentiable_torusPartial_lift hg j) j
  change torusPartial j (torusPartial j (f + g)) y = _
  rw [funext h₁]
  exact h₂ y

private theorem hasDerivAt_oneForm_norm_sq_forced
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {g : ℝ → Torus2 → OneFormVal E} {r : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hg : ContDiff ℝ 2 (g r ∘ torusProj))
    (y : Torus2) {F : OneFormVal E}
    (hd : HasDerivAt (fun t => g t y) (covLapOneForm act A (g r) y + F) r) :
    HasDerivAt (fun t => ‖g t y‖ ^ 2)
      (flatLap (fun z => ‖g r z‖ ^ 2) y + 2 * inner ℝ (g r y) F -
        2 * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD act A j (fun z => g r z i) y‖ ^ 2) r := by
  let G (i : Fin 2) (t : ℝ) (z : Torus2) := g t z i
  let H (i : Fin 2) (z : Torus2) := ‖G i r z‖ ^ 2
  let D (i : Fin 2) := ∑ j : Fin 2, ‖covD act A j (G i r) y‖ ^ 2
  have hGi (i : Fin 2) : ContDiff ℝ 2 (G i r ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hg
  have hH (i : Fin 2) : ContDiff ℝ 2 (H i ∘ torusProj) :=
    (hGi i).norm_sq (𝕜 := ℝ)
  have hcomp (i : Fin 2) : HasDerivAt (fun t => ‖G i t y‖ ^ 2)
      (flatLap (H i) y + 2 * inner ℝ (G i r y) (F i) - 2 * D i) r := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
    have hP := P.hasFDerivAt.comp_hasDerivAt r hd
    rw [map_add] at hP
    change HasDerivAt (fun t => G i t y) (covLap act A (G i r) y + F i) r at hP
    simpa only [H, D, add_sub_cancel_left] using
      hasDerivAt_norm_sq_covHeat_of_skew act hskew hA (hGi i) y hP
  have hsplit (t : ℝ) (z : Torus2) : ‖g t z‖ ^ 2 = ‖G 0 t z‖ ^ 2 + ‖G 1 t z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [show (fun t => ‖g t y‖ ^ 2) = fun t => ‖G 0 t y‖ ^ 2 + ‖G 1 t y‖ ^ 2 from
    funext (fun t => hsplit t y),
    show (fun z => ‖g r z‖ ^ 2) = fun z => H 0 z + H 1 z from funext (hsplit r),
    flatLap_add_smooth (hH 0) (hH 1)]
  convert (hcomp 0).add (hcomp 1) using 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, D, G]
  ring

private theorem norm_reverseCovariantGradientForce_le (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (y : Torus2) (v : E) :
    ‖reverseCovariantGradientForce S act A y v‖ ≤
      (2 * ‖act.toContinuousBilinearMap‖ * ‖covDivCurvature S A y‖) * ‖v‖ := by
  let D := covDivCurvature S A y
  let L := ‖act.toContinuousBilinearMap‖
  let F : OneFormVal E := WithLp.toLp 2 (fun j => act (D j) v)
  have h₁ : ‖F‖ ^ 2 ≤ (L * ‖D‖ * ‖v‖) ^ 2 := calc
    _ = ‖act (D 0) v‖ ^ 2 + ‖act (D 1) v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    _ ≤ (L * ‖D 0‖ * ‖v‖) ^ 2 + (L * ‖D 1‖ * ‖v‖) ^ 2 := by
      exact add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ _ v) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ _ v) 2)
    _ = _ := by
      simp only [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring
  have h := (sq_le_sq₀ (norm_nonneg F) (by dsimp only [L]; positivity)).mp h₁
  change ‖(2 : ℝ) • F‖ ≤ (2 * L * ‖D‖) * ‖v‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

/-- The lifted curvature components of a twice differentiable connection
are continuously differentiable on the closed slab. -/
theorem backward_curvature_contDiff_one
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b)
    {A : ℝ → Torus2 → OneFormVal 𝔨}
    (hA : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => curvature S (A q.1) (torusProj q.2) i j)
      (Icc a b ×ˢ univ) := by
  have hAi (k : Fin 2) : ContDiffOn ℝ 2 (backwardLift (fun t y => A t y k))
      (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hA
  have hp (i j : Fin 2) := contDiffOn_torusPartial_lift (f := fun t y => A t y j)
    hab (m := 1) (by simpa only [one_add_one_eq_two] using hAi j) i
  exact ((hp i j).sub (hp j i)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hAi i).of_le one_le_two)).clm_apply ((hAi j).of_le one_le_two))

/-- The covariant curvature divergence is continuous on the closed slab of
a twice differentiable connection. -/
theorem continuous_backward_divergence
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b)
    {A : ℝ → Torus2 → OneFormVal 𝔨}
    (hA : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => covDivCurvature S (A p.1) p.2) := by
  let F (r : ℝ) (y : Torus2) := curvature S (A r) y 0 1
  have hF : ContDiffOn ℝ 1 (backwardLift F) (Icc a b ×ˢ univ) :=
    backward_curvature_contDiff_one S hab hA 0 1
  have hD (j : Fin 2) : Continuous (fun p : Icc a b × Torus2 =>
      covD S.bracket (A p.1) j (F p.1) p.2) := by
    apply continuous_torusLift_slab (f := fun t => covD S.bracket (A t) j (F t))
    have hp := contDiffOn_torusPartial_lift (f := F)
      hab (m := 0) (by simpa only [zero_add] using hF) j
    have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp_continuousOn
      hA.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hAj).clm_apply hF.continuousOn)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔨)).symm.continuous.comp
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun p : Icc a b × Torus2 => covDivCurvature S (A p.1) p.2 0)
    rw [show (fun p : Icc a b × Torus2 => covDivCurvature S (A p.1) p.2 0) =
      (fun p => covD S.bracket (A p.1) 1 (F p.1) p.2) from
      funext (fun p => covDivCurvature_apply_zero S (A p.1) p.2)]
    exact hD 1
  · change Continuous (fun p : Icc a b × Torus2 => covDivCurvature S (A p.1) p.2 1)
    rw [show (fun p : Icc a b × Torus2 => covDivCurvature S (A p.1) p.2 1) =
      (fun p => -covD S.bracket (A p.1) 0 (F p.1) p.2) from
      funext (fun p => covDivCurvature_apply_one S (A p.1) p.2)]
    exact (hD 0).neg

/-- The spatial norm supremum of a continuous field on the closed slab is a
continuous upper bound on its time slices. -/
theorem continuousOn_sup_norm_and_bound {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ y : Torus2, ‖f r y‖) (Icc a b) ∧
    ∀ r ∈ Icc a b, ∀ y, ‖f r y‖ ≤ ⨆ z : Torus2, ‖f r z‖ := by
  let C : C(Icc a b × Torus2, W) := ⟨_, hf⟩
  have hC (r : Icc a b) : ‖C.curry r‖ = ⨆ y : Torus2, ‖f r y‖ :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr y => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖)
    rw [show (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hC r).symm)]
    exact C.curry.continuous.norm
  · rw [← hC ⟨r, hr⟩]
    change ‖C.curry ⟨r, hr⟩ y‖ ≤ ‖C.curry ⟨r, hr⟩‖
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) y

private theorem backward_bernstein_algebra {d c f u g : ℝ} (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hf : 0 ≤ f) :
    2 * d * (c * g ^ 2 + f * g * u) ≤
      (2 * c + Real.sqrt d * f) * (u ^ 2 + d * g ^ 2) := by
  let e := Real.sqrt d
  have he : e ^ 2 = d := Real.sq_sqrt hd
  have hef : 0 ≤ e * f := mul_nonneg (Real.sqrt_nonneg _) hf
  have hforce : 2 * d * (f * g * u) ≤ e * f * (u ^ 2 + d * g ^ 2) := calc
    _ = e * f * (2 * (e * g) * u) := by rw [← he]; ring
    _ ≤ e * f * (u ^ 2 + (e * g) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u - e * g)]) hef
    _ = _ := by rw [mul_pow, he]
  have hcurv : 2 * d * (c * g ^ 2) ≤ 2 * c * (u ^ 2 + d * g ^ 2) := calc
    _ = 2 * c * (d * g ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg u)) (by positivity)
  calc
    _ = 2 * d * (c * g ^ 2) + 2 * d * (f * g * u) := by ring
    _ ≤ 2 * c * (u ^ 2 + d * g ^ 2) + e * f * (u ^ 2 + d * g ^ 2) :=
      add_le_add hcurv hforce
    _ = _ := by dsimp only [e]; ring

private theorem reverse_gradient_square_evolution_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a r : ℝ} (har : a ≤ r) {A : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hA : ContDiff ℝ 1 (A r ∘ torusProj)) (hU : ContDiff ℝ 2 (u r ∘ torusProj))
    (hG : ContDiff ℝ 2 (covariantGradient act (A r) (u r) ∘ torusProj))
    (y : Torus2) {c f : ℝ} (hc : ‖curvatureHeatPotential S act (A r) y‖ ≤ c)
    (hf : 2 * ‖act.toContinuousBilinearMap‖ * ‖covDivCurvature S (A r) y‖ ≤ f)
    (hu : HasDerivAt (fun t => u t y) (covLap act (A r) (u r) y) r)
    (hg : HasDerivAt (fun t => covariantGradient act (A t) (u t) y)
      (covLapCurv S act (A r) (covariantGradient act (A r) (u r)) y +
        reverseCovariantGradientForce S act (A r) y (u r y)) r) :
    let P := fun t z => ‖u t z‖ ^ 2 + (t - a) * ‖covariantGradient act (A t) (u t) z‖ ^ 2
    deriv (fun t => P t y) r - flatLap (P r) y ≤
      (2 * c + Real.sqrt (r - a) * f) * P r y := by
  let g (t : ℝ) := covariantGradient act (A t) (u t)
  let R := curvatureHeatPotential S act (A r) y
  let J := reverseCovariantGradientForce S act (A r) y (u r y)
  let D := ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (A r) j (fun z => g r z i) y‖ ^ 2
  let P (t : ℝ) (z : Torus2) := ‖u t z‖ ^ 2 + (t - a) * ‖g t z‖ ^ 2
  change deriv (fun t => P t y) r - flatLap (P r) y ≤
    (2 * c + Real.sqrt (r - a) * f) * P r y
  have h₁ : HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y - 2 * ‖g r y‖ ^ 2) r := by
    have h := hasDerivAt_norm_sq_covHeat_of_skew act hskew hA hU y hu
    simpa only [g, covariantGradient, PiLp.norm_sq_eq_of_L2, sub_self, inner_zero_right,
      mul_zero, add_zero] using h
  have hg' : HasDerivAt (fun t => g t y) (covLapOneForm act (A r) (g r) y +
      (R (g r y) + J)) r := by
    simpa only [R, J, covLapCurv, curvatureHeatPotential_apply, ← add_assoc] using hg
  have h₂ := hasDerivAt_oneForm_norm_sq_forced act hskew hA hG y hg'
  have hscalar := (hasDerivAt_id r).sub_const a
  have hP := h₁.add (hscalar.mul h₂)
  change HasDerivAt (fun t => P t y)
    (flatLap (fun z => ‖u r z‖ ^ 2) y - 2 * ‖g r y‖ ^ 2 +
      (1 * ‖g r y‖ ^ 2 + (r - a) *
        (flatLap (fun z => ‖g r z‖ ^ 2) y + 2 * inner ℝ (g r y) (R (g r y) + J) -
          2 * D))) r at hP
  have hLap : flatLap (P r) y = flatLap (fun z => ‖u r z‖ ^ 2) y +
      (r - a) * flatLap (fun z => ‖g r z‖ ^ 2) y := by
    dsimp only [P]
    have hNu : ContDiff ℝ 2 ((fun z => ‖u r z‖ ^ 2) ∘ torusProj) :=
      hU.norm_sq (𝕜 := ℝ)
    have hNg : ContDiff ℝ 2 ((fun z => (r - a) * ‖g r z‖ ^ 2) ∘ torusProj) :=
      contDiff_const.mul (hG.norm_sq (𝕜 := ℝ))
    rw [flatLap_add_smooth hNu hNg, flatLap_const_mul]
  rw [hP.deriv, hLap]
  simp only [one_mul]
  have hzero : 0 ≤ D := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hc' : 0 ≤ c := (norm_nonneg _).trans hc
  have hf' : 0 ≤ f := (by positivity : 0 ≤
    2 * ‖act.toContinuousBilinearMap‖ * ‖covDivCurvature S (A r) y‖).trans hf
  have hPot : inner ℝ (g r y) (R (g r y)) ≤ c * ‖g r y‖ ^ 2 := calc
    _ ≤ ‖g r y‖ * ‖R (g r y)‖ := real_inner_le_norm _ _
    _ ≤ ‖g r y‖ * (c * ‖g r y‖) :=
      mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have hForce : inner ℝ (g r y) J ≤ f * ‖g r y‖ * ‖u r y‖ := calc
    _ ≤ ‖g r y‖ * ‖J‖ := real_inner_le_norm _ _
    _ ≤ ‖g r y‖ * (f * ‖u r y‖) :=
      mul_le_mul_of_nonneg_left ((norm_reverseCovariantGradientForce_le S act (A r) y _).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have hInner : inner ℝ (g r y) (R (g r y) + J) ≤
      c * ‖g r y‖ ^ 2 + f * ‖g r y‖ * ‖u r y‖ := by
    rw [inner_add_right]
    exact add_le_add hPot hForce
  have h1 := mul_le_mul_of_nonneg_left hInner
    (by positivity : 0 ≤ 2 * (r - a))
  have h2 : 0 ≤ (r - a) * D := mul_nonneg (sub_nonneg.mpr har) hzero
  have h3 := backward_bernstein_algebra (u := ‖u r y‖) (g := ‖g r y‖)
    (sub_nonneg.mpr har) hc' hf'
  dsimp only [P]
  nlinarith only [h1, h2, h3, sq_nonneg ‖g r y‖]

/-- Pointwise localized first-derivative smoothing in reversed time. The
connection divergence enters with the square root of the elapsed reverse
time, while the zeroth-order curvature action enters without that weight. -/
theorem lag_mul_norm_reverse_covariantGradient_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b σ T : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc a b) u)
    (y : Torus2) :
    (b - a) * ‖covariantGradient act (B (σ - b)) (u b) y‖ ^ 2 ≤
      Real.exp (∫ r in a..b,
        2 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B (σ - r)) z‖) +
        Real.sqrt (r - a) * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covDivCurvature S (B (σ - r)) z‖))) *
        (∫ z, torusHeatKernel (b - a) (y - z) * ‖u a z‖ ^ 2) := by
  let A (r : ℝ) := B (σ - r)
  let g (r : ℝ) := covariantGradient act (A r) (u r)
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (A r) z
  let D (r : ℝ) (z : Torus2) := covDivCurvature S (A r) z
  let c (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let f (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖D r z‖
  let α (r : ℝ) := 2 * c r + Real.sqrt (r - a) * f r
  let P (r : ℝ) (z : Torus2) := ‖u r z‖ ^ 2 + (r - a) * ‖g r z‖ ^ 2
  have hA := (smooth_reverse_connection S hB ha hb).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hg := reverse_covariantGradient_evolution S act hact hab ha hb hB hu
  have hF (i j : Fin 2) :
      Continuous (fun p : Icc a b × Torus2 => curvature S (A p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r z => curvature S (A r) z i j)
      (backward_curvature_contDiff_one S hab hA i j).continuousOn
  have hR : Continuous (fun p : Icc a b × Torus2 => R p.1 p.2) :=
    ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)
  obtain ⟨hc, hc'⟩ := continuousOn_sup_norm_and_bound hR
  have hD : Continuous (fun p : Icc a b × Torus2 => D p.1 p.2) :=
    continuous_backward_divergence S hab hA
  obtain ⟨hf, hf'⟩ := continuousOn_sup_norm_and_bound (f := D) hD
  have hα : ContinuousOn α (Icc a b) := (hc.const_mul _).add
    ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hf.const_mul _))
  have hP : ContDiffOn ℝ 2 (backwardLift P) (Icc a b ×ˢ univ) :=
    ((hu.1.of_le (by simp)).norm_sq (𝕜 := ℝ)).add
      ((contDiff_fst.sub contDiff_const).contDiffOn.mul
        ((hg.1.of_le (by simp)).norm_sq (𝕜 := ℝ)))
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (z : Torus2) :
      deriv (fun v => P v z) r - flatLap (P r) z ≤ α r * P r z := by
    have hrI := Ioo_subset_Icc_self hr
    have hA' := (contDiff_torusLift_slice (f := A) hA hrI).of_le one_le_two
    have hu' := (contDiff_torusLift_slice (f := u) hu.1 hrI).of_le
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    have hg' := (contDiff_torusLift_slice (f := g) hg.1 hrI).of_le
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    exact reverse_gradient_square_evolution_le S act hskew hr.1.le hA' hu' hg' z
      (hc' r hrI z) (mul_le_mul_of_nonneg_left (hf' r hrI z) (by positivity))
      (hu.2 r (by rwa [interior_Icc]) z) (hg.2 r hr z)
  have hbound := scalar_subsolution_flatHeat_comparison hab hP hα hsub y
  have hinit (z : Torus2) : P a z = ‖u a z‖ ^ 2 := by simp [P]
  rw [show P a = fun z => ‖u a z‖ ^ 2 from funext hinit] at hbound
  exact (le_add_of_nonneg_left (sq_nonneg ‖u b y‖)).trans hbound

private theorem backward_circle_heat_even {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d (-z) = circleHeatKernel d z := by
  induction z using QuotientAddGroup.induction_on with
  | H ξ =>
    rw [← AddCircle.coe_neg, circleHeatKernel_coe d (-ξ) hd, circleHeatKernel_coe d ξ hd]
    apply congrArg ((Real.sqrt (4 * Real.pi * d))⁻¹ * ·)
    calc
      _ = ∑' n : ℤ, Real.exp (-((ξ + ((-n : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d)) := by
        congr 1
        funext n
        push_cast
        congr 1
        ring
      _ = _ := (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => Real.exp (-((ξ + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d)))

private theorem backward_flat_row_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel d (y - z) * torusHeatKernel e (x - z)) =
      torusHeatKernel (d + e) (x - y) := by
  have hneg (z : Torus2) : torusHeatKernel d (-z) = torusHeatKernel d z := by
    unfold torusHeatKernel
    exact Finset.prod_congr rfl (fun j _ => backward_circle_heat_even hd (z j))
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel d (y - z) * torusHeatKernel e (x - z)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [show y - (z + y) = -z by abel, hneg,
        show x - (z + y) = (x - y) - z by abel]
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrate_adjoint_datum_sq {d e C : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) (w : E) {u : Torus2 → E} (hu : Continuous u)
    (h : ∀ z, ‖u z‖ ≤ torusHeatKernel e (x - z) * ‖w‖)
    (hC : ∀ z, torusHeatKernel e z ≤ C) :
    (∫ z, torusHeatKernel d (y - z) * ‖u z‖ ^ 2) ≤
      C * ‖w‖ ^ 2 * torusHeatKernel (d + e) (x - y) := by
  let F (z : Torus2) := torusHeatKernel d (y - z)
  let G (z : Torus2) := torusHeatKernel e (x - z)
  have hF : Continuous F := (continuous_torusHeatKernel hd).comp
    (continuous_const.sub continuous_id)
  have hG : Continuous G := (continuous_torusHeatKernel he).comp
    (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ z, (C * ‖w‖ ^ 2) * (F z * G z) := by
      refine integral_mono
        ((hF.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hF.mul hG).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have hFn : 0 ≤ F z := (torusHeatKernel_pos hd _).le
      have hGn : 0 ≤ G z := (torusHeatKernel_pos he _).le
      have hsq : ‖u z‖ ^ 2 ≤ G z ^ 2 * ‖w‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      have hGsq : G z ^ 2 ≤ C * G z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hC (x - z)) hGn
      calc
        _ ≤ F z * (G z ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hFn
        _ ≤ F z * ((C * G z) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGsq (sq_nonneg _)) hFn
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (C * ‖w‖ ^ 2 * ·) (backward_flat_row_convolution hd he x y)

/-- The localized source derivative bound for the actual scalar adjoint
kernel. It tracks the early lag `t-a`, the reverse window `[s,a]`, and
the spatial heat profile at the full lag `t-s`. -/
theorem exists_lag_mul_norm_covariantGradient_adjoint_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < a → a < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      (a - s) * ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖ ^ 2 ≤
        Real.exp (∫ r in s..a,
          2 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
          Real.sqrt (a - r) * (2 * ‖act.toContinuousBilinearMap‖ *
            (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖))) *
          (C * ‖w‖ ^ 2 * torusHeatKernel (t - s) (x - y) / (t - a)) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C, hC, ?_⟩
  intro S act hact hskew s a t T B hB p hp hs hsa hat ht hone y x w
  let d := a - s
  let e := t - a
  let u (r : ℝ) (z : Torus2) := (p (a - r) z t x).adjoint w
  have hd : 0 < d := sub_pos.mpr hsa
  have he : 0 < e := sub_pos.mpr hat
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift B) (Icc (a - d) T ×ˢ univ) := by
    rw [show a - d = s from sub_sub_cancel a s]
    exact hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2⟩, h.2⟩)
  have hs' : 0 < a - d := by simpa only [d, sub_sub_cancel] using hs
  have ha' : a - 0 < t := by simpa only [sub_zero] using hat
  have hu : IsClassicalSolOn (fun r => covLap act (B (a - r))) (Icc 0 d) u :=
    isClassicalSolOn_isCovHeatKernel_adjoint_reverse act hskew hB' hp hs' ha' ht x w
  let α (r : ℝ) := 2 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
    Real.sqrt (a - r) * (2 * ‖act.toContinuousBilinearMap‖ *
      (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖))
  have h := lag_mul_norm_reverse_covariantGradient_sq_le S act hact hskew hd hs'
    (ha'.le.trans ht) hB hu y
  have hα : (∫ r in 0..d, α (a - r)) = ∫ r in s..a, α r := by
    rw [intervalIntegral.integral_comp_sub_left, show a - d = s from sub_sub_cancel a s, sub_zero]
  have h' : d * ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖ ^ 2 ≤
      Real.exp (∫ r in s..a, α r) * (∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2) := by
    rw [← hα]
    simpa only [d, u, sub_zero, sub_sub_cancel, α] using h
  have hBslice (r : ℝ) (hr : r ∈ Ioo a t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp))
      ⟨hs.trans (hsa.trans hr.1), hr.2.le.trans ht⟩
  have hpt (z : Torus2) : ‖u 0 z‖ ≤ torusHeatKernel e (x - z) * ‖w‖ := by
    simp only [u, sub_zero]
    exact ((p a z t x).adjoint.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (p a z t x)).trans_le
        (norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp (hs.trans hsa)
          hat ht hBslice z x)) (norm_nonneg _))
  have huc : Continuous (u 0) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hd.le)).continuous
  have hsup (z : Torus2) : torusHeatKernel e z ≤ C / e := calc
    _ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * e)) / e := hFlat he (by dsimp [e]; linarith) z
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ he.le
      exact mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
  have hI := integrate_adjoint_datum_sq hd he x y w huc hpt hsup
  rw [show d + e = t - s by dsimp [d, e]; ring] at hI
  have hfin := h'.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))
  convert hfin using 1
  dsimp only [e]
  ring

private theorem integral_prefix_le {s a t : ℝ} (hsa : s ≤ a) (hat : a ≤ t) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc s t)) (hn : ∀ r ∈ Icc s t, 0 ≤ u r) :
    (∫ r in s..a, u r) ≤ (∫ r in s..t, u r) := by
  have hs : Icc s a ⊆ Icc s t := Icc_subset_Icc_right hat
  have ht : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((hu.mono hs).intervalIntegrable_of_Icc (μ := volume) hsa)
    ((hu.mono ht).intervalIntegrable_of_Icc (μ := volume) hat)
  have hh : 0 ≤ ∫ r in a..t, u r :=
    intervalIntegral.integral_nonneg hat (fun r hr => hn r (ht hr))
  linarith

private theorem small_source_window {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {c f : ℝ → ℝ} (hc : ContinuousOn c (Icc s t)) (hf : ContinuousOn f (Icc s t))
    (hfn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    let M := (∫ r in s..t, r * c r ^ 2) + (∫ r in s..t, Real.sqrt r * f r) ^ 2
    ∃ a : ℝ, s < a ∧ a ≤ (s + t) / 2 ∧
      a - s = min s (t - s) / (2 * (1 + M)) ∧
      (∫ r in s..a, 2 * c r + Real.sqrt (a - r) * f r) ≤ 3 := by
  let L := t - s
  let m := min s L
  let U := ∫ r in s..t, r * c r ^ 2
  let V := ∫ r in s..t, Real.sqrt r * f r
  let M := U + V ^ 2
  let δ := m / (2 * (1 + M))
  let a := s + δ
  have hL : 0 < L := sub_pos.mpr hst
  have hm : 0 < m := lt_min hs hL
  have hU : 0 ≤ U := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (hs.le.trans hr.1) (sq_nonneg _))
  have hM : 0 ≤ M := add_nonneg hU (sq_nonneg _)
  have hden : 0 < 1 + M := by positivity
  have hd : 0 < δ := by dsimp only [δ]; positivity
  have hhalf : δ ≤ L / 2 :=
    (div_le_div_of_nonneg_right (min_le_right s L) (by positivity)).trans
      (div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith))
  have hds : δ ≤ s / (1 + M) :=
    (div_le_div_of_nonneg_right (min_le_left s L) (by positivity)).trans
      (div_le_div_of_nonneg_left hs.le hden (by linarith))
  have hsa : s < a := by dsimp only [a]; linarith
  have hmid : a ≤ (s + t) / 2 := by dsimp only [a, L] at *; linarith
  have hat : a < t := by linarith
  have hLen : a - s = δ := by dsimp only [a]; ring
  refine ⟨a, hsa, hmid, hLen, ?_⟩
  let N := ∫ r in s..a, c r ^ 2
  have hsub : Icc s a ⊆ Icc s t := Icc_subset_Icc_right hat.le
  have hc' := hc.mono hsub
  have hN : IntervalIntegrable (fun r => c r ^ 2) volume s a :=
    (hc'.pow 2).intervalIntegrable_of_Icc hsa.le
  have hNn : 0 ≤ N :=
    intervalIntegral.integral_nonneg hsa.le (fun r _ => sq_nonneg (c r))
  have hcontU : ContinuousOn (fun r => r * c r ^ 2) (Icc s t) :=
    continuousOn_id.mul (hc.pow 2)
  have hUN : s * N ≤ U := calc
    _ = ∫ r in s..a, s * c r ^ 2 := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ r in s..a, r * c r ^ 2 :=
      intervalIntegral.integral_mono_on hsa.le (hN.const_mul _)
        ((hcontU.mono hsub).intervalIntegrable_of_Icc hsa.le)
        (fun r hr => mul_le_mul_of_nonneg_right hr.1 (sq_nonneg _))
    _ ≤ U := integral_prefix_le hsa.le hat.le hcontU
      (fun r hr => mul_nonneg (hs.le.trans hr.1) (sq_nonneg _))
  have hδN : δ * N ≤ 1 := calc
    _ ≤ (s / (1 + M)) * N := mul_le_mul_of_nonneg_right hds hNn
    _ = (s * N) / (1 + M) := by ring
    _ ≤ U / (1 + M) := div_le_div_of_nonneg_right hUN hden.le
    _ ≤ 1 := (div_le_iff₀ hden).mpr (by dsimp only [M]; nlinarith [sq_nonneg V])
  have hYoung (q : ℝ) : q ≤ 1 / (2 * δ) + (δ / 2) * q ^ 2 := by
    have heq : 1 / (2 * δ) + (δ / 2) * q ^ 2 - q = (δ * q - 1) ^ 2 / (2 * δ) := by
      field_simp [ne_of_gt hd]
      ring
    exact sub_nonneg.mp (heq.symm ▸ div_nonneg (sq_nonneg _) (by positivity))
  have hcSmall : (∫ r in s..a, c r) ≤ 1 := calc
    _ ≤ ∫ r in s..a, 1 / (2 * δ) + (δ / 2) * c r ^ 2 :=
      intervalIntegral.integral_mono_on hsa.le (hc'.intervalIntegrable_of_Icc hsa.le)
        (intervalIntegrable_const.add (hN.const_mul _)) (fun r _ => hYoung (c r))
    _ = 1 / 2 + (δ / 2) * N := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hN.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hLen]
      change δ * (1 / (2 * δ)) + (δ / 2) * N = _
      field_simp [ne_of_gt hd]
    _ ≤ 1 := by nlinarith only [hδN]
  let k := Real.sqrt (δ / s)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hksq : k ^ 2 = δ / s := Real.sq_sqrt (by positivity)
  have hVn : 0 ≤ V := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))
  have hkV : k * V ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hk hVn) zero_le_one).mp
    have hratio : δ / s ≤ 1 / (1 + M) := by
      exact (div_le_iff₀ hs).mpr (by simpa only [div_eq_inv_mul, mul_one] using hds)
    rw [mul_pow, hksq, one_pow]
    calc
      _ ≤ (1 / (1 + M)) * V ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = V ^ 2 / (1 + M) := by ring
      _ ≤ 1 := (div_le_iff₀ hden).mpr (by dsimp only [M]; linarith)
  have hScale (r : ℝ) (hr : r ∈ Icc s a) :
      Real.sqrt (a - r) ≤ k * Real.sqrt r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hksq, Real.sq_sqrt (sub_nonneg.mpr hr.2),
      Real.sq_sqrt (hs.le.trans hr.1)]
    calc
      _ ≤ δ := by linarith [hr.1]
      _ = (δ / s) * s := (div_mul_cancel₀ _ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hr.1 (by positivity)
  have hv : ContinuousOn (fun r => Real.sqrt r * f r) (Icc s t) :=
    Real.continuous_sqrt.continuousOn.mul hf
  have hv' : ContinuousOn (fun r => Real.sqrt (a - r) * f r) (Icc s a) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul (hf.mono hsub)
  have hfSmall : (∫ r in s..a, Real.sqrt (a - r) * f r) ≤ 1 := calc
    _ ≤ ∫ r in s..a, k * (Real.sqrt r * f r) := by
      refine intervalIntegral.integral_mono_on hsa.le (hv'.intervalIntegrable_of_Icc hsa.le)
        (((hv.mono hsub).const_mul k).intervalIntegrable_of_Icc hsa.le) (fun r hr => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = k * ∫ r in s..a, Real.sqrt r * f r := intervalIntegral.integral_const_mul _ _
    _ ≤ k * V := mul_le_mul_of_nonneg_left
      (integral_prefix_le hsa.le hat.le hv
        (fun r hr => mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))) hk
    _ ≤ 1 := hkV
  rw [intervalIntegral.integral_add ((hc'.const_mul 2).intervalIntegrable_of_Icc hsa.le)
    (hv'.intervalIntegrable_of_Icc hsa.le), intervalIntegral.integral_const_mul]
  linarith only [hcSmall, hfSmall]

/-- The reverse window has length comparable to the smaller of the source
time and the total lag, divided by one plus the weighted curvature control.
The integrated potential and divergence rate stay bounded on this window. -/
theorem exists_source_window_reverse_covariantGradient_rate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∃ a : ℝ, s < a ∧ a ≤ (s + t) / 2 ∧
      a - s = min s (t - s) / (2 * (1 + sourceCovariantGradientControlSq S act B s t)) ∧
      (∫ r in s..a, 2 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
        Real.sqrt (a - r) * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖))) ≤ 3 := by
  have hB' : ContDiffOn ℝ 2 (backwardLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  have hF (i j : Fin 2) : Continuous (fun p : Icc s t × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
      (backward_curvature_contDiff_one S hst hB' i j).continuousOn
  let R (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y
  have hR : Continuous (fun p : Icc s t × Torus2 => R p.1 p.2) :=
    ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)
  let D (r : ℝ) (y : Torus2) := covDivCurvature S (B r) y
  have hD : Continuous (fun p : Icc s t × Torus2 => D p.1 p.2) :=
    continuous_backward_divergence S hst hB'
  have hc := (continuousOn_sup_norm_and_bound hR).1
  obtain ⟨hf, hf'⟩ := continuousOn_sup_norm_and_bound (f := D) hD
  refine small_source_window hs hst hc (hf.const_mul (2 * ‖act.toContinuousBilinearMap‖)) ?_
  intro r hr
  exact mul_nonneg (by positivity) ((norm_nonneg (D r 0)).trans (hf' r hr 0))

private theorem sourceCovariantGradientControlSq_nonneg
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ sourceCovariantGradientControlSq S act B s t :=
  add_nonneg (intervalIntegral.integral_nonneg hst (fun _ hr =>
    mul_nonneg (hs.trans hr.1) (sq_nonneg _))) (sq_nonneg _)

/-- The squared first source derivative of the actual scalar adjoint kernel.
The source margin is `min s (t-s)` and the kernel still has the full-lag
flat heat profile. -/
theorem exists_norm_covariantGradient_adjoint_sq_le_sourceControl :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖ ^ 2 ≤
        C * (1 + sourceCovariantGradientControlSq S act B s t) *
          ‖w‖ ^ 2 * torusHeatKernel (t - s) (x - y) / (min s (t - s) * (t - s)) := by
  obtain ⟨C, hC, hLocal⟩ := exists_lag_mul_norm_covariantGradient_adjoint_sq_le
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨4 * Real.exp 3 * C, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let m := min s d
  let M := sourceCovariantGradientControlSq S act B s t
  let K := torusHeatKernel d (x - y)
  let G := ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  have hm : 0 < m := lt_min hs hd
  have hM : 0 ≤ M := sourceCovariantGradientControlSq_nonneg S act B hs.le hst.le
  have hden : 0 < 1 + M := by positivity
  obtain ⟨a, hsa, hmid, hLen, hSmall⟩ :=
    exists_source_window_reverse_covariantGradient_rate_le S act hB hs hst ht
  have hat : a < t := by linarith
  have hK : 0 ≤ K := (torusHeatKernel_pos hd _).le
  have hφ := hLocal S act hact hskew hB hp hs hsa hat ht hone y x w
  rw [hLen] at hφ
  have hpos : 0 ≤ C * ‖w‖ ^ 2 * K := by positivity
  have hI : C * ‖w‖ ^ 2 * K / (t - a) ≤ 2 * C * ‖w‖ ^ 2 * K / d := calc
    _ ≤ (C * ‖w‖ ^ 2 * K) / (d / 2) :=
      div_le_div_of_nonneg_left hpos (by positivity) (by dsimp only [d]; linarith)
    _ = _ := by field_simp [ne_of_gt hd]
  have h : (m / (2 * (1 + M))) * G ≤
      Real.exp 3 * (2 * C * ‖w‖ ^ 2 * K / d) :=
    hφ.trans (mul_le_mul (Real.exp_le_exp.mpr hSmall) hI
      (div_nonneg hpos (sub_nonneg.mpr hat.le)) (Real.exp_nonneg _))
  change G ≤ 4 * Real.exp 3 * C * (1 + M) * ‖w‖ ^ 2 * K / (m * d)
  apply (le_div_iff₀ (mul_pos hm hd)).mpr
  calc
    G * (m * d) = 2 * (1 + M) * d * ((m / (2 * (1 + M))) * G) := by
      field_simp [ne_of_gt hden]
    _ ≤ 2 * (1 + M) * d * (Real.exp 3 * (2 * C * ‖w‖ ^ 2 * K / d)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [ne_of_gt hd]; ring

/-- First scalar source derivative with the intrinsic Gaussian profile
and the positive source-time margin from the reversed evolution. -/
theorem exists_norm_covariantGradient_adjoint_le_gaussian_sourceControl :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖ ≤
        C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) * ‖w‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
            (Real.sqrt (min s (t - s)) * (t - s)) := by
  obtain ⟨C, hC, hRow⟩ := exists_norm_covariantGradient_adjoint_sq_le_sourceControl
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let m := min s d
  let M := sourceCovariantGradientControlSq S act B s t
  let G := ‖covariantGradient act (B s) (fun z => (p s z t x).adjoint w) y‖
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hm : 0 < m := lt_min hs hd
  have hM : 0 ≤ M := sourceCovariantGradientControlSq_nonneg S act B hs.le hst.le
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have h := hRow S act hact hskew hB hp hs hst ht hone y x w
  have hk : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  change G ≤ Real.sqrt (C * D) * Real.sqrt (1 + M) * ‖w‖ * Q / (Real.sqrt m * d)
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ C * (1 + M) * ‖w‖ ^ 2 * torusHeatKernel d (x - y) / (m * d) := h
    _ ≤ C * (1 + M) * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / (m * d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
    _ = _ := by
      rw [div_pow]
      simp only [mul_pow, Real.sq_sqrt (mul_nonneg hC.le hD.le),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + M), Real.sq_sqrt hm.le]
      field_simp [ne_of_gt hd, ne_of_gt hm]

/-- In dimension two the divergence of the curvature is a signed
permutation of the covariant gradient of the independent component. -/
theorem norm_covDivCurvature_eq_norm_covariantGradient_curvature01
    (S : YMHSetting n 𝔨 V) (A : Torus2 → OneFormVal 𝔨) (y : Torus2) :
    ‖covDivCurvature S A y‖ =
      ‖covariantGradient S.bracket A (fun z => curvature S A z 0 1) y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, covDivCurvature_apply_zero,
    covDivCurvature_apply_one, norm_neg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  exact add_comm _ _

/-- Covariant integration by parts identifies the negative differentiated
adjoint row as the source derivative acting on a test section. -/
theorem integral_inner_isCovHeatKernel_covD_eq_neg_source
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) (w : E) :
    (∫ y, inner ℝ w (p s y t x (covD act (B s) j u y))) =
      -∫ y, inner ℝ (covD act (B s) j (fun z => (p s z t x).adjoint w) y) (u y) := by
  have hB₀ : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift B) (Icc s T ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2⟩, h.2⟩)
  have hA : ContDiff ℝ 1 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hB₀.of_le (by simp)) ⟨le_rfl, hst.le.trans ht⟩
  let row (r : ℝ) (z : Torus2) := (p (s - r) z t x).adjoint w
  have hrow : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift row)
      (Icc (0 : ℝ) 0 ×ˢ univ) := by
    have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (backwardLift B) (Icc (s - 0) T ×ˢ univ) := by
      simpa only [sub_zero] using hB₀
    exact (isClassicalSolOn_isCovHeatKernel_adjoint_reverse act hskew hB' hp
      (by simpa only [sub_zero] using hs) (by simpa only [sub_zero] using hst) ht x w).1
  have hSmooth : ContDiff ℝ 1 ((fun z => (p s z t x).adjoint w) ∘ torusProj) := by
    simpa only [row, sub_zero] using
      contDiff_torusLift_slice (hrow.of_le (by simp)) (left_mem_Icc.mpr le_rfl)
  have h := integral_inner_covD_eq_neg_of_skew act hskew hA hSmooth hu j
  calc
    _ = ∫ y, inner ℝ ((p s y t x).adjoint w) (covD act (B s) j u y) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by rw [h, neg_neg]

section ScalarBackwardWords

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev backwardWord_Term := ℝ × List (Fin 2) × List (Fin 2)

private def backwardWord_split (i : Fin 2) (p : backwardWord_Term) :
    List backwardWord_Term :=
  [(p.1, i :: p.2.1, p.2.2), (p.1, p.2.1, i :: p.2.2)]

/-- The two new terms at each letter are the curvature and divergence contractions. -/
private def backwardWord_terms : List (Fin 2) → List backwardWord_Term
  | [] => []
  | i :: w =>
    let j : Fin 2 := if i = 0 then 1 else 0
    let c : ℝ := if i = 0 then -2 else 2
    (c, [], j :: w) :: (c, [j], w) :: (backwardWord_terms w).flatMap (backwardWord_split i)

private theorem backwardWord_term_properties {w : List (Fin 2)} {p : backwardWord_Term}
    (hp : p ∈ backwardWord_terms w) :
    ‖p.1‖ = 2 ∧ p.2.1.length + p.2.2.length = w.length := by
  induction w generalizing p with
  | nil => simp [backwardWord_terms] at hp
  | cons i w ih =>
    simp only [backwardWord_terms, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | rfl | ⟨q, hq, hp⟩
    · split <;> simp
    · split <;> simp [Nat.add_comm]
    · obtain ⟨hn, hl⟩ := ih hq
      simp only [backwardWord_split, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨hn, by simp only [List.length_cons]; omega⟩

private theorem backwardWord_count (w : List (Fin 2)) :
    (backwardWord_terms w).length ≤ 4 ^ w.length := by
  have h (i : Fin 2) (L : List backwardWord_Term) :
      (L.flatMap (backwardWord_split i)).length = 2 * L.length := by
    simp [List.length_flatMap, backwardWord_split, List.map_const', Nat.mul_comm]
  induction w with
  | nil => decide
  | cons i w ih =>
    simp only [backwardWord_terms, List.length_cons, h, pow_succ]
    have : 1 ≤ (4 : ℕ) ^ w.length := Nat.one_le_pow _ _ (by decide)
    omega

private theorem backwardWord_contDiffOn_word (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ}
    (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (w : List (Fin 2)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantDerivativeWord act (B p.1) (u p.1) w (torusProj p.2)) (Icc a b ×ˢ univ) := by
  induction w with
  | nil => exact hu
  | cons j w ih =>
    exact contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞))
      (u := fun r => covariantDerivativeWord act (B r) (u r) w) hB (by simpa using ih) j

private theorem backwardWord_mem_words {w : List (Fin 2)} {k : ℕ} :
    w ∈ covariantDerivativeWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero => cases w <;> simp [covariantDerivativeWords]
  | succ k ih =>
    cases w with
    | nil => simp [covariantDerivativeWords, List.mem_flatMap]
    | cons i w => fin_cases i <;> simp [covariantDerivativeWords, List.mem_flatMap, ih]

private theorem backwardWord_slice (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A u w ∘ torusProj) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact contDiff_covD_comp_torusProj act hA ih i

private noncomputable def backwardWord_eval (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (p : backwardWord_Term) (y : Torus2) : E :=
  p.1 • act (covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) p.2.1 y)
    (covariantDerivativeWord act A u p.2.2 y)

private theorem backwardWord_sum_rule (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z 0 1) ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (L : List backwardWord_Term) :
    let f := backwardWord_eval S act A u
    let G (y : Torus2) := (L.map (fun p => f p y)).sum
    ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) ∧ ∀ i y,
      covD act A i G y = ((L.flatMap (backwardWord_split i)).map (fun p => f p y)).sum := by
  let f := backwardWord_eval S act A u
  change _ ∧ ∀ i y, covD act A i (fun z => (L.map (fun p => f p z)).sum) y = _
  induction L with
  | nil => exact ⟨contDiff_const, fun _ _ => by simp [covD, torusPartial]⟩
  | cons p L ih =>
    let F := covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) p.2.1
    let W := covariantDerivativeWord act A u p.2.2
    have hF' := backwardWord_slice S.bracket hA hF p.2.1
    have hW := backwardWord_slice act hA hu p.2.2
    have hP : ContDiff ℝ (⊤ : ℕ∞) ((fun z => act (F z) (W z)) ∘ torusProj) :=
      (act.toContinuousBilinearMap.contDiff.comp hF').clm_apply hW
    have hp : ContDiff ℝ (⊤ : ℕ∞) (f p ∘ torusProj) := hP.const_smul p.1
    refine ⟨hp.add ih.1, fun i y => ?_⟩
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    rw [covD_add_of_differentiable act A (hp.differentiable (by simp))
      (ih.1.differentiable (by simp)), ih.2]
    congr 1
    change covD act A i (fun z => p.1 • act (F z) (W z)) y = _
    rw [covD_smul_of_contDiff act A (f := fun _ => p.1) contDiff_const (hP.of_le (by simp)),
      covD_act_apply S act hLie A (hF'.differentiable (by simp)) (hW.differentiable (by simp))]
    simp [torusPartial, smul_add, backwardWord_split, backwardWord_eval,
      covariantDerivativeWord, F, W, add_comm]

private theorem backwardWord_exact (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (ha : 0 < a) (har : a < r) (hrT : r ≤ T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun s f y => -covLap act (B s) f y) (Icc a r) u)
    {s : ℝ} (hs : s ∈ Ioo a r) (w : List (Fin 2)) (y : Torus2) :
    let U (q : ℝ) := covariantDerivativeWord act (B q) (u q)
    HasDerivAt (fun q => U q w y) (-covLap act (B s) (U s w) y +
      ((backwardWord_terms w).map (fun p => backwardWord_eval S act (B s) (u s) p y)).sum)
      s := by
  let U (q : ℝ) := covariantDerivativeWord act (B q) (u q)
  let ev := backwardWord_eval S act (B s) (u s)
  let G (w : List (Fin 2)) (z : Torus2) := ((backwardWord_terms w).map (fun p => ev p z)).sum
  change HasDerivAt (fun q => U q w y) (-covLap act (B s) (U s w) y + G w y) s
  have hs' : s ∈ interior (Icc a r) := by rwa [interior_Icc]
  have hsB : s ∈ interior (Ioc (0 : ℝ) T) := by
    rw [interior_Ioc]
    exact ⟨ha.trans hs.1, hs.2.trans_le hrT⟩
  have hBs := hB.1.mono (prod_mono_left (show Icc a r ⊆ Ioc 0 T from
    fun _ h => ⟨ha.trans_le h.1, h.2.trans hrT⟩))
  have hsI := Ioo_subset_Icc_self hs
  have hA := contDiff_torusLift_slice hBs hsI
  have hF := contDiff_torusLift_slice (f := fun q z => curvature S (B q) z 0 1)
    (contDiffOn_curvature_torusLift S har (m := (⊤ : ℕ∞)) (by simpa using hBs) 0 1) hsI
  have hAs (j : Fin 2) : ContDiff ℝ 2 ((fun z => B s z j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp (hA.of_le (by simp))
  revert y
  induction w with
  | nil => intro y; simpa [U, G, backwardWord_terms, covariantDerivativeWord] using hu.2 s hs' y
  | cons i w ih =>
    intro y
    have hW := backwardWord_contDiffOn_word act har hBs hu.1 w
    have hWs := contDiff_torusLift_slice (f := fun q => U q w) hW hsI
    have hL := contDiff_covLap_comp_torusProj act (m := 1)
      (hA.of_le (by simp)) (hWs.of_le (by simp))
    have hG := backwardWord_sum_rule S act hLie hA hF
      (contDiff_torusLift_slice hu.1 hsI) (backwardWord_terms w)
    have h := hasDerivAt_covD_time act hs' (hW.of_le (by simp)) ih i y (hB.2 s hsB y)
    have hcomm := covLap_covD_sub_covD_covLap S act hLie (B s) hAs (U s w)
      (hWs.of_le (by simp)) i y
    apply h.congr_deriv
    have hLn : Differentiable ℝ ((fun z => -covLap act (B s) (U s w) z) ∘ torusProj) :=
      (hL.differentiable (by simp)).neg
    rw [covD_add_of_differentiable act _ hLn (hG.1.differentiable (by simp))]
    have hneg : covD act (B s) i (fun z => -covLap act (B s) (U s w) z) y =
        -covD act (B s) i (covLap act (B s) (U s w)) y := by
      simp [covD, torusPartial, deriv.fun_neg, neg_add_rev, add_comm]
    rw [hneg, hG.2 i y]
    change _ = -covLap act (B s) (covD act (B s) i (U s w)) y + G (i :: w) y
    rw [sub_eq_iff_eq_add] at hcomm
    rw [hcomm]
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
    rcases hi i with rfl | rfl <;>
      simp [G, backwardWord_terms, ev, backwardWord_eval, U, covariantDerivativeWord,
        PiLp.neg_apply, covDivCurvature_apply_zero, covDivCurvature_apply_one, Fin.sum_univ_two,
        curvature_self, curvature_swap S (B s) y 0 1, two_smul] <;> abel

private theorem backwardWord_le_sum (f : List (Fin 2) → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : List (Fin 2)) :
    f w ≤ ((covariantDerivativeWords w.length).map f).sum :=
  List.single_le_sum (fun z hz => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz; exact hf v)
    _ (List.mem_map_of_mem (backwardWord_mem_words.mpr rfl))

/-- TeX L3027–3034 and L8500–8512. The scalar backward word retains the divergence
contraction, with no zero-order kernel potential. -/
theorem hasDerivAt_covariantDerivativeWord_backward (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < a → a < r → r ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → E},
        IsClassicalSolOn (fun s f y => -covLap act (B s) f y) (Icc a r) u →
        ∀ {s : ℝ}, s ∈ Ioo a r → ∀ (v : List (Fin 2)), v.length = m → ∀ y : Torus2,
          let U := fun (s : ℝ) (v : List (Fin 2)) =>
            covariantDerivativeWord act (B s) (u s) v
          let F := fun j => ((covariantDerivativeWords j).map fun w =>
            ‖covariantDerivativeWord S.bracket (B s)
              (fun y => curvature S (B s) y 0 1) w y‖).sum
          let W := fun j => ((covariantDerivativeWords j).map fun w => ‖U s w y‖).sum
          ∃ A : E,
            HasDerivAt (fun s => U s v y) (-covLap act (B s) (U s v) y + A) s ∧
            ‖A‖ ≤ C * ∑ j ∈ Finset.range (m + 1), F j * W (m - j) := by
  let K := 2 * ‖act.toContinuousBilinearMap‖
  refine ⟨1 + 4 ^ m * K, by positivity, ?_⟩
  intro a r T B ha har hrT hB u hu s hs v hv y U F W
  let L := backwardWord_terms v
  let f (p : backwardWord_Term) := backwardWord_eval S act (B s) (u s) p y
  let M := ∑ j ∈ Finset.range (m + 1), F j * W (m - j)
  have hnon (j : ℕ) : 0 ≤ F j * W (m - j) :=
    mul_nonneg (List.sum_nonneg (by simp)) (List.sum_nonneg (by simp))
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hnon j
  refine ⟨(L.map f).sum, backwardWord_exact S act hLie ha har hrT hB hu hs v y, ?_⟩
  have hterm (p : backwardWord_Term) (hp : p ∈ L) : ‖f p‖ ≤ K * M := by
    obtain ⟨hc, hl⟩ := backwardWord_term_properties hp
    let j := p.2.1.length
    have hj : j + p.2.2.length = m := hl.trans hv
    have hf := backwardWord_le_sum
      (fun q => ‖covariantDerivativeWord S.bracket (B s)
        (fun z => curvature S (B s) z 0 1) q y‖) (fun _ => norm_nonneg _) p.2.1
    have hw := backwardWord_le_sum (fun q => ‖U s q y‖) (fun _ => norm_nonneg _) p.2.2
    have hsingle : F j * W p.2.2.length ≤ M := by
      rw [show p.2.2.length = m - j by omega]
      exact Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_range.mpr (by omega))
    simp only [f, backwardWord_eval, norm_smul, hc]
    refine (mul_le_mul_of_nonneg_left (act.toContinuousBilinearMap.le_opNorm₂ _ _) (by norm_num))
      |>.trans ?_
    have he := mul_le_mul_of_nonneg_left
      ((mul_le_mul hf hw (norm_nonneg _) (List.sum_nonneg (by simp))).trans hsingle)
      (show 0 ≤ K by positivity)
    simpa only [K, mul_assoc, LinearMap.toContinuousBilinearMap_apply] using he
  have hcount : (L.length : ℝ) ≤ 4 ^ m := by exact_mod_cast hv ▸ backwardWord_count v
  calc
    _ ≤ (L.map fun p => ‖f p‖).sum := by
      simpa [Function.comp_def] using norm_multiset_sum_le (↑(L.map f) : Multiset E)
    _ ≤ (L.map fun _ => K * M).sum := List.sum_le_sum hterm
    _ = (L.length : ℝ) * (K * M) := by simp [List.map_const', nsmul_eq_mul]
    _ ≤ 4 ^ m * (K * M) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ (1 + 4 ^ m * K) * M := by
      simpa only [add_mul, one_mul, mul_assoc] using
        (le_add_of_nonneg_left hM : 4 ^ m * K * M ≤ M + 4 ^ m * K * M)

/-- TeX L8402–8404 and L8498–8513. Apply the scalar adjoint equation to one outer source time
letter and bound the Laplacian by spatial words of order two higher. -/
theorem norm_mixedKernelRow_sourceTime_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
      {K : OperatorKernel E},
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B K →
      0 < s → s < t → t ≤ T → ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
        let F := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖covariantDerivativeWord S.bracket (B s) (fun y => curvature S (B s) y 0 1) w y‖).sum
        let W := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖mixedKernelRow act B K T [] w 0 s y t x‖).sum
        ‖mixedKernelRow act B K T [] v 1 s y t x‖ ≤ C *
          (W (m + 2) + ∑ j ∈ Finset.range (m + 1), F j * W (m - j)) := by
  obtain ⟨C, hC, hword⟩ := hasDerivAt_covariantDerivativeWord_backward S act hLie m
  refine ⟨2 + C, by positivity, ?_⟩
  intro B T s t K hB hK hs hst ht v hv y x F W
  let a := s / 2
  let b := (s + t) / 2
  have ha : 0 < a := half_pos hs
  have has : a < s := half_lt_self hs
  have hsb : s < b := by dsimp [b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  have hbT := hbt.le.trans ht
  have hBs := hB.1.mono (prod_mono_left (show Icc a T ⊆ Ioc 0 T from
    fun _ h => ⟨ha.trans_le h.1, h.2⟩))
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  let k (q : ℝ) (z : Torus2) := K q z t x
  let Q (p : ℝ × (Fin 2 → ℝ)) := (p.1, p.2, t, ξ)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    simpa only [Function.comp_def, Q, k, hξ] using
      hK.1.comp hQ.contDiffOn
        (fun p (hp : p ∈ Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) =>
          ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hbt, ht⟩)
  let R (v : List (Fin 2)) := spaceTimeDerivativeWord (kernelSourceAction act) B T k (v.map some)
  let D := mixedKernelRow act B K T [] v 1 s y t x
  have hD : D = derivWithin (fun q => R v q y) (Ioc 0 T) s := rfl
  let M := ∑ j ∈ Finset.range (m + 1), F j * W (m - j)
  have hF (j : ℕ) : 0 ≤ F j := List.sum_nonneg (by simp)
  have hW (j : ℕ) : 0 ≤ W j := List.sum_nonneg (by simp)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (hF _) (hW _)
  change ‖D‖ ≤ (2 + C) * (W (m + 2) + M)
  rw [← ContinuousLinearMap.adjoint.toLinearIsometry.norm_map D]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    (add_nonneg (hW _) hM)) fun w => ?_
  let P := (ContinuousLinearMap.apply ℝ E w).comp
    (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap)
  let u (q : ℝ) (z : Torus2) := P (k q z)
  let U (q : ℝ) := covariantDerivativeWord act (B q) (u q)
  have hsub : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hbT
  have hRow := adjoint_sourceWordRow_eq_covariantDerivativeWord (T := T) act hskew
    (has.trans hsb) (hBs.mono (prod_mono_left hsub)) hk w
  have hu : IsClassicalSolOn (fun q f z => -covLap act (B q) f z) (Icc a b) u := by
    refine ⟨P.contDiff.comp_contDiffOn hk, fun q hq z => ?_⟩
    have hq' := interior_subset hq
    exact hasDerivAt_isCovHeatKernel_adjoint_source act hskew
      (hBs.mono (prod_mono_left (Icc_subset_Icc_left hq'.1))) hK
      (ha.trans_le hq'.1) (hq'.2.trans_lt hbt) ht z x w
  obtain ⟨A, hd, hA⟩ := hword ha (has.trans hsb) hbT hB hu ⟨has, hsb⟩ v hv y
  have hnear : Icc a b ∈ 𝓝 s :=
    mem_of_superset (Ioo_mem_nhds has hsb) Ioo_subset_Icc_self
  have hRs := (hRow v).1
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hSlice : DifferentiableAt ℝ (fun q => R v q (torusProj η)) s :=
    (hRs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq => ⟨hq, mem_univ η⟩)).differentiableOn (by simp) s ⟨has.le, hsb.le⟩
      |>.differentiableAt hnear
  have hDeriv : HasDerivAt (fun q => R v q (torusProj η)) D s := by
    rw [hD, hSlice.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioc 0 T s ⟨hs, hst.le.trans ht⟩)]
    exact hSlice.hasDerivAt
  have he : HasDerivAt (fun q => U q v (torusProj η)) (P D) s :=
    (P.hasFDerivAt.comp_hasDerivAt s hDeriv).congr_of_eventuallyEq
      (eventuallyEq_of_mem hnear fun q hq => ((hRow v).2 q hq (torusProj η)).symm)
  have hval := he.unique hd
  have hbnd (p : List (Fin 2)) : ‖U s p (torusProj η)‖ ≤
      ‖mixedKernelRow act B K T [] p 0 s (torusProj η) t x‖ * ‖w‖ := by
    have hi : (R p s (torusProj η)).adjoint w = U s p (torusProj η) :=
      (hRow p).2 s ⟨has.le, hsb.le⟩ (torusProj η)
    rw [← hi]
    change ‖(R p s (torusProj η)).adjoint w‖ ≤ ‖R p s (torusProj η)‖ * ‖w‖
    exact ((R p s (torusProj η)).adjoint.le_opNorm w).trans_eq (by simp)
  have hwords (j : ℕ) : ((covariantDerivativeWords j).map fun p => ‖U s p (torusProj η)‖).sum
      ≤ W j * ‖w‖ := by
    dsimp only [W]
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun p _ => hbnd p
  have hforce : ‖A‖ ≤ C * M * ‖w‖ := by
    rw [mul_assoc]
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [show M * ‖w‖ = _ from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (hwords _) (hF j)).trans_eq
      (mul_assoc _ _ _).symm
  have hlap (i : Fin 2) : ‖U s (i :: i :: v) (torusProj η)‖ ≤ W (m + 2) * ‖w‖ := by
    have hp := backwardWord_le_sum (fun p => ‖mixedKernelRow act B K T [] p 0 s
      (torusProj η) t x‖) (fun _ => norm_nonneg _) (i :: i :: v)
    have hlen : (i :: i :: v).length = m + 2 := by simp [hv]
    rw [hlen] at hp
    exact (hbnd _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  change ‖P D‖ ≤ _
  rw [hval]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, covLap, Fin.sum_univ_two]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (hlap 0) (hlap 1))) hforce).trans
    (by nlinarith [mul_nonneg (mul_nonneg hC.le (hW (m + 2))) (norm_nonneg w),
      mul_nonneg hM (norm_nonneg w)])

end ScalarBackwardWords

end Proofs
end YangMillsGlobal
