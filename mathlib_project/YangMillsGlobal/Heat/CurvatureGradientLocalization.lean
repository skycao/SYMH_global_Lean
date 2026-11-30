/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # First covariant derivative of the curvature-coupled heat kernel -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The derivative of an E-valued one-form. The outer index is the original
one-form index and the inner index is the derivative direction. -/
@[expose] noncomputable def covariantGradientOneForm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → OneFormVal E) (y : Torus2) :
    OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => covariantGradient act A (fun z => u z i) y)

/-- The derivative of the curvature coefficient acting on the original
one-form, with the derivative direction in the inner index. -/
@[expose] noncomputable def curvatureGradientForcing (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (y : Torus2)
    (u : OneFormVal E) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (2 : ℝ) • ∑ l : Fin 2,
    act (covD S.bracket A j (fun z => curvature S A z i l) y) (u l)))

/-- The weighted (L^1) control of the first curvature derivative in
the curvature-kernel gradient estimate. Time is measured from the source. -/
@[expose] noncomputable def weightedCurvatureGradient01L1 (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  ∫ r in s..t, Real.sqrt (r - s) * (2 * ‖act.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖))

namespace Proofs

private noncomputable abbrev curvatureLift {W : Type*} (f : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W :=
  f p.1 (torusProj p.2)

private theorem contDiffOn_curvature_component_lift
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (m + 1) (curvatureLift B) (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ m (curvatureLift (fun r y => curvature S (B r) y i j))
      (Icc a b ×ˢ univ) := by
  have hBi (i : Fin 2) :
      ContDiffOn ℝ (m + 1) (curvatureLift (fun r y => B r y i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp_contDiffOn hB
  have hp (i j : Fin 2) :=
    contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab (hBi j) i
  exact ((hp i j).sub (hp j i)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hBi i).of_le (by simp))).clm_apply ((hBi j).of_le (by simp)))

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem curvature_covD_add (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) {f g : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (j : Fin 2) (y : Torus2) :
    covD act A j (fun z => f z + g z) y = covD act A j f y + covD act A j g y := by
  unfold covD
  rw [show (fun z => f z + g z) = f + g from rfl, torusPartial_add_lift hf hg]
  simp only [Pi.add_apply, map_add]
  abel

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem curvature_covD_smul (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    {u : Torus2 → E} (hu : Differentiable ℝ (u ∘ torusProj)) (c : ℝ) (j : Fin 2) (y : Torus2) :
    covD act A j (fun z => c • u z) y = c • covD act A j u y := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  have h := (hu ξ).hasFDerivAt.const_smul c
  change HasFDerivAt ((fun z => c • u z) ∘ torusProj) _ ξ at h
  unfold covD
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj (hu ξ), map_smul, smul_add]
  rfl

/-- Covariantly differentiating the actual one-form potential gives its
action on the differentiated section and the covariant derivative of the
curvature on the original section. -/
theorem covD_curvatureHeatPotential_component
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔨) {u : Torus2 → OneFormVal E}
    (hF : ∀ i l : Fin 2, Differentiable ℝ ((fun z => curvature S A z i l) ∘ torusProj))
    (hu : ∀ l : Fin 2, Differentiable ℝ ((fun z => u z l) ∘ torusProj))
    (i j : Fin 2) (y : Torus2) :
    covD act A j (fun z => curvatureHeatPotential S act A z (u z) i) y =
      (2 : ℝ) • (∑ l : Fin 2, act (curvature S A y i l)
        (covariantGradientOneForm act A u y l j)) +
      (2 : ℝ) • (∑ l : Fin 2, act (covD S.bracket A j (fun z => curvature S A z i l) y)
        (u y l)) := by
  let v (l : Fin 2) (z : Torus2) := act (curvature S A z i l) (u z l)
  have hv (l : Fin 2) : Differentiable ℝ (v l ∘ torusProj) :=
    (act.toContinuousBilinearMap.differentiable.comp (hF i l)).clm_apply (hu l)
  have hsum : Differentiable ℝ ((fun z => v 0 z + v 1 z) ∘ torusProj) :=
    (hv 0).add (hv 1)
  simp only [curvatureHeatPotential_apply, curvAct, PiLp.smul_apply, PiLp.toLp_apply,
    covariantGradientOneForm, covariantGradient, Fin.sum_univ_two]
  change covD act A j (fun z => (2 : ℝ) • (v 0 z + v 1 z)) y = _
  rw [curvature_covD_smul act A hsum, curvature_covD_add act A (hv 0) (hv 1)]
  dsimp only [v]
  rw [covD_act_apply S act hact A (hF i 0) (hu 0),
    covD_act_apply S act hact A (hF i 1) (hu 1)]
  simp only [smul_add, two_smul]
  abel

/-- Exact differentiated forward equation for a curvature-coupled solution
on a positive Yang–Mills slab. The inner derivative index sees the heat
commutator curvature, the original form index sees its differentiated
potential, and differentiation of that potential gives the force. -/
theorem covariantGradientOneForm_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u) :
    let g := fun r => covariantGradientOneForm act (B r) (u r)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => g p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (y : Torus2) (i j : Fin 2),
      HasDerivAt (fun v => g v y i j)
        (covLapCurv S act (B r) (fun z => g r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) +
          (2 : ℝ) • (∑ l : Fin 2,
            act (covD S.bracket (B r) j (fun z => curvature S (B r) z i l) y) (u r y l))) r := by
  let g (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let U (i : Fin 2) (r : ℝ) (y : Torus2) := u r y i
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hUi (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureLift (U i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu.1
  have hBi (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (curvatureLift (fun r y => B r y j)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp_contDiffOn hBs
  change ContDiffOn ℝ (⊤ : ℕ∞) (curvatureLift g) (Icc a b ×ˢ univ) ∧ _
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    have hp := contDiffOn_torusPartial_lift (f := U i) hab (m := (⊤ : ℕ∞))
      (by simpa using hUi i) j
    exact hp.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hBi j)).clm_apply
      (hUi i))
  · intro r hr y i j
    have hrI := Ioo_subset_Icc_self hr
    have hr' : r ∈ interior (Icc a b) := by rwa [interior_Icc]
    have hrt : r ∈ interior (Ioc (0 : ℝ) T) := by
      rw [interior_Ioc]
      exact ⟨ha.trans hr.1, hr.2.trans_le hb⟩
    have hA := contDiff_torusLift_slice (f := B) hBs hrI
    have hAt (j : Fin 2) : ContDiff ℝ 2 ((fun z => B r z j) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun t z => B t z j) (hBi j) hrI).of_le (by simp)
    have hUt (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (U i r ∘ torusProj) :=
      contDiff_torusLift_slice (f := U i) (hUi i) hrI
    have hF (i l : Fin 2) :
        ContDiff ℝ 1 ((fun z => curvature S (B r) z i l) ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun t z => curvature S (B t) z i l)
        (contDiffOn_curvature_component_lift S hab
          (m := 1) (hBs.of_le (by simp)) i l) hrI
    let G (z : Torus2) := curvatureHeatPotential S act (B r) z (u r z) i
    have hG : ContDiff ℝ 1 (G ∘ torusProj) := by
      simp only [G, curvatureHeatPotential_apply, curvAct, PiLp.smul_apply, Fin.sum_univ_two]
      exact ((act.toContinuousBilinearMap.contDiff.comp (hF i 0)).clm_apply
        ((hUt 0).of_le (by simp)) |>.add ((act.toContinuousBilinearMap.contDiff.comp
          (hF i 1)).clm_apply ((hUt 1).of_le (by simp)))).const_smul (2 : ℝ)
    have hDU (z : Torus2) : HasDerivAt (fun t => U i t z)
        (covLap act (B r) (U i r) z + G z) r := by
      let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
      have h := proj.hasFDerivAt.comp_hasDerivAt r (hu.2 r hr' z)
      change HasDerivAt (fun t => U i t z) (proj (covLapCurv S act (B r) (u r) z)) r at h
      rw [covLapCurv, map_add] at h
      change HasDerivAt (fun t => U i t z)
        (covLap act (B r) (U i r) z + ((2 : ℝ) • curvAct S act (B r) z (u r z)) i) r at h
      simpa only [G, curvatureHeatPotential_apply] using h
    have hLap : ContDiff ℝ 1 (covLap act (B r) (U i r) ∘ torusProj) :=
      contDiff_covLap_comp_torusProj act (hA.of_le (by simp)) ((hUt i).of_le (by simp))
    have hComm := hasDerivAt_covD_heat_commutator S act hact hr'
      ((hUi i).of_le (by simp)) hDU hAt ((hUt i).of_le (by simp)) j y (hB.2 r hrt y)
    rw [curvature_covD_add act (B r) (hLap.differentiable (by simp))
      (hG.differentiable (by simp)), add_sub_cancel_left,
      covD_curvatureHeatPotential_component S act hact (B r)
        (fun i l => (hF i l).differentiable (by simp))
        (fun l => (hUt l).differentiable (by simp)) i j y] at hComm
    simp only [PiLp.neg_apply, map_neg, LinearMap.neg_apply, add_assoc, neg_add_cancel,
      add_zero] at hComm
    have hEq : covLapCurv S act (B r) (fun z => g r z i) y j =
        covLap act (B r) (covD act (B r) j (U i r)) y + (2 : ℝ) •
          ∑ l : Fin 2, act (curvature S (B r) y j l) (covD act (B r) l (U i r) y) := rfl
    change HasDerivAt (fun v => g v y i j)
      (covLapCurv S act (B r) (fun z => g r z i) y j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) +
        (2 : ℝ) • (∑ l : Fin 2,
          act (covD S.bracket (B r) j (fun z => curvature S (B r) z i l) y) (u r y l))) r
    rw [hEq]
    exact hComm.congr_deriv (by abel)

private theorem continuous_curvature_kernel_pair
    {L : ℝ → (Torus2 → OneFormVal E) → Torus2 → OneFormVal E} {T s t : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsFundamentalSolOn L T q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => q s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hq.1.continuousOn.comp (continuous_const.prodMk
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

/-- A column of the supplied curvature kernel solves its actual curvature
equation on any positive-gap terminal slab. Initialization uses the column
at the earlier endpoint and the genuine kernel composition law. -/
theorem isClassicalSolOn_isCovHeatKernelCurv_column
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Torus2) (w : OneFormVal E) :
    IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b)
      (fun r z => q s y r z w) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hq' : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  let f (z : Torus2) := q s (torusProj η) a z w
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp
      (hq'.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hab.le.trans hb⟩))
  obtain ⟨u, hu, _, hRep⟩ := hq'.2 a ⟨hs.trans hsa, hab.trans_le hb⟩ f hf
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp_contDiffOn
      (hq'.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_fst.prodMk contDiff_snd))).contDiffOn
        (fun _ hp => ⟨hs, hsa.trans_le hp.1.1, hp.1.2.trans hb⟩))
  · have hEq (r : ℝ) (hr : r ∈ Ioo a b) : u r = fun z => q s (torusProj η) r z w := by
      funext z
      rw [hRep r ⟨hr.1, hr.2.le.trans hb⟩ z,
        isCovHeatKernelCurv_comp S act hskew hq hs hsa hr.1 (hr.2.le.trans hb) hB (torusProj η) z]
      have hL : Continuous (fun v => q a v r z) :=
        (continuous_curvature_kernel_pair hq' (hs.trans hsa) hr.1 (hr.2.le.trans hb)).comp
          (continuous_id.prodMk continuous_const)
      have hR : Continuous (fun v => q s (torusProj η) a v) :=
        (continuous_curvature_kernel_pair hq' hs hsa (hab.le.trans hb)).comp
          (continuous_const.prodMk continuous_id)
      have hi : Integrable (fun v => (q a v r z).comp (q s (torusProj η) a v)) volume :=
        (hL.clm_comp hR).integrable_of_hasCompactSupport (.of_compactSpace _)
      simpa only [f, ContinuousLinearMap.comp_apply] using
        (ContinuousLinearMap.integral_apply hi w).symm
    intro r hr z
    rw [interior_Icc] at hr
    have hr' : r ∈ interior (Icc a T) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le hb⟩
    have hd := hu.2 r hr' z
    rw [hEq r hr] at hd
    have hNear : ∀ᶠ r' in 𝓝 r, r' ∈ Ioo a b := Ioo_mem_nhds hr.1 hr.2
    exact hd.congr_of_eventuallyEq (hNear.mono fun r' hr' => congrFun (hEq r' hr').symm z)

/-- The first curvature forcing is controlled by the Hilbert norm of the
covariant gradient of the single independent curvature component. -/
theorem norm_curvatureGradientForcing_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (y : Torus2) (u : OneFormVal E) :
    ‖curvatureGradientForcing S act A y u‖ ≤
      (2 * ‖act.toContinuousBilinearMap‖ *
        ‖covariantGradient S.bracket A (fun z => curvature S A z 0 1) y‖) * ‖u‖ := by
  let D := covariantGradient S.bracket A (fun z => curvature S A z 0 1) y
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let F := curvatureGradientForcing S act A y u
  have hzero (i j : Fin 2) :
      covD S.bracket A j (fun z => curvature S A z i i) y = 0 := by
    simp [curvature_self, covD, torusPartial]
  have hrev (j : Fin 2) :
      covD S.bracket A j (fun z => curvature S A z 1 0) y = -D j := by
    simp only [D, covariantGradient, PiLp.toLp_apply, curvature_swap S A _ 0 1]
    simp [covD, torusPartial, deriv.fun_neg, add_comm]
  have h0 (j : Fin 2) : F 0 j = (2 : ℝ) • act (D j) (u 1) := by
    change (2 : ℝ) • (∑ l : Fin 2, act (covD S.bracket A j (fun z =>
      curvature S A z 0 l) y) (u l)) = _
    rw [Fin.sum_univ_two, hzero, map_zero, LinearMap.zero_apply, zero_add]
    rfl
  have h1 (j : Fin 2) : F 1 j = -((2 : ℝ) • act (D j) (u 0)) := by
    change (2 : ℝ) • (∑ l : Fin 2, act (covD S.bracket A j (fun z =>
      curvature S A z 1 l) y) (u l)) = _
    rw [Fin.sum_univ_two, hzero, hrev, map_zero, LinearMap.zero_apply, add_zero,
      map_neg, LinearMap.neg_apply, smul_neg]
  have hn (j i : Fin 2) : ‖(2 : ℝ) • act (D j) (u i)‖ ^ 2 ≤
      L ^ 2 * ‖D j‖ ^ 2 * ‖u i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      _ ≤ (2 * (‖act.toContinuousBilinearMap‖ * ‖D j‖ * ‖u i‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (act.toContinuousBilinearMap.le_opNorm₂ (D j) (u i))
            (by norm_num)) 2
      _ = _ := by dsimp only [L]; ring
  change ‖F‖ ≤ L * ‖D‖ * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [L]; positivity)).mp
  simp only [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h0, h1, norm_neg]
  calc
    _ ≤ (L ^ 2 * ‖D 0‖ ^ 2 * ‖u 1‖ ^ 2 + L ^ 2 * ‖D 1‖ ^ 2 * ‖u 1‖ ^ 2) +
        (L ^ 2 * ‖D 0‖ ^ 2 * ‖u 0‖ ^ 2 + L ^ 2 * ‖D 1‖ ^ 2 * ‖u 0‖ ^ 2) :=
      add_le_add (add_le_add (hn 0 1) (hn 1 1)) (add_le_add (hn 0 0) (hn 1 0))
    _ = _ := by ring

private noncomputable def transposeCurvatureGradient
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => g i j))

omit [FiniteDimensional ℝ E] in
private theorem norm_transposeCurvatureGradient (g : OneFormVal (OneFormVal E)) :
    ‖transposeCurvatureGradient g‖ = ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, transposeCurvatureGradient]
  ring

omit [FiniteDimensional ℝ E] in
private theorem norm_component_curvature_action_le (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) :
    ‖(WithLp.toLp 2 (fun i => R (g i)) : OneFormVal (OneFormVal E))‖ ≤ ‖R‖ * ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖R (g i)‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖g i‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2

private theorem contDiff_torusPartial_scalar_one {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact h

private theorem flatLap_scalar_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (y : Torus2) :
    flatLap (fun z => f z + g z) y = flatLap f y + flatLap g y := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  have hh := torusPartial_add_lift (differentiable_torusPartial_lift hf j)
    (differentiable_torusPartial_lift hg j) j y
  change torusPartial j (torusPartial j (f + g)) y = _
  rw [funext h]
  exact hh

private theorem flatLap_scalar_mul (c : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    flatLap (fun y => c * f y) x = c * flatLap f x := by
  have h (j : Fin 2) (f : Torus2 → ℝ) :
      torusPartial j (fun y => c * f y) = fun y => c * torusPartial j f y := by
    funext y
    exact deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j f, h j (torusPartial j f)])

private theorem hasDerivAt_flatHeat_scalar_eq_lap {d : ℝ} (hd : 0 < d)
    (f : C(Torus2, ℝ)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal r) f x)
      (flatLap (flatHeatEvolution (Real.toNNReal d) f) x) d := by
  let δ := Real.toNNReal d
  have hδ : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hδ' : (0 : ℝ) < δ := by rwa [hδ]
  have h₁ (j : Fin 2) (g : C(Torus2, ℝ)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
      torusPartial j (flatHeatEvolution δ g) =
        flatHeatEvolution δ ⟨torusPartial j g, continuous_torusPartial hg j⟩ := by
    funext y
    rw [flatHeatEvolution_torusPartial_eq j hδ' g hg,
      flatHeatEvolutionPartial_eq_torusPartial j hδ' g y]
  let g (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j f, continuous_torusPartial (hf.of_le one_le_two) j⟩
  let h (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j (torusPartial j f), continuous_torusPartial
      (contDiff_torusPartial_scalar_one hf j) j⟩
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatEvolution δ f)) x =
      flatHeatEvolution δ (h j) x := by
    rw [h₁ j f (hf.of_le one_le_two)]
    exact congrFun (h₁ j (g j) (contDiff_torusPartial_scalar_one hf j)) x
  apply (hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hd f x hf).congr_deriv
  change _ = flatLap (flatHeatEvolution δ f) x
  simp only [flatLap, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h₂ j, flatHeatEvolution_apply_pos_kernel_sub hδ', hδ]
    rfl
  · intro j _
    have hk : Continuous (fun z => torusHeatKernel d (x - z)) :=
      (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
    exact (hk.smul (h j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem scalar_flat_max_comparison {a b : ℝ} (hab : a < b)
    {P DP : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (curvatureLift P) (Icc a b ×ˢ univ))
    (hder : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun t => P t y) (DP r y) r)
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hsub : ∀ r ∈ Ioo a b, ∀ y, DP r y - flatLap (P r) y ≤ α r * P r y)
    (x : Torus2) :
    P b x ≤ Real.exp (∫ r in a..b, α r) *
      (∫ y, torusHeatKernel (b - a) (x - y) * P a y) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let B : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hab.le B
  have hβ : Continuous β := B.continuous.Icc_extend'
  have hval {t : ℝ} (ht : t ∈ Icc a b) : β t = α t := by
    rw [show β = IccExtend hab.le B from rfl, IccExtend_of_mem _ _ ht]
    rfl
  let γ (r : ℝ) := β (a + r)
  have hγ : Continuous γ := hβ.comp (continuous_const.add continuous_id)
  let μ (r : ℝ) := Real.exp (-(∫ t in 0..r, γ t))
  have hμ : Continuous μ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := volume) (fun u v => hγ.intervalIntegrable u v) 0).neg
  have hμd (r : ℝ) : HasDerivAt μ (-γ r * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 r)
      hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  have hBase := contDiff_torusLift_slice (f := P) hP (left_mem_Icc.mpr hab.le)
  let f : C(Torus2, ℝ) := ⟨P a, continuous_of_continuous_comp_torusProj hBase.continuous⟩
  let H (r : ℝ) (y : Torus2) := flatHeatEvolution (Real.toNNReal r) f y
  let Q (r : ℝ) (y : Torus2) := μ r * P (a + r) y - H r y
  let Q' (r : ℝ) (y : Torus2) :=
    μ r * (DP (a + r) y - γ r * P (a + r) y) - flatLap (H r) y
  have hH : Continuous (curvatureLift H) :=
    continuous_eval.comp ((continuous_flatHeatEvolution f).comp
      (continuous_real_toNNReal.comp continuous_fst) |>.prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd))
  have hm (r : ℝ) (hr : r ∈ Icc 0 d) : a + r ∈ Icc a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hi (r : ℝ) (hr : r ∈ Ioo 0 d) : a + r ∈ Ioo a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hP' : ContinuousOn (curvatureLift (fun r => P (a + r))) (Icc 0 d ×ˢ univ) :=
    hP.continuousOn.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hm p.1 hp.1, hp.2⟩)
  have hQ : ContinuousOn (curvatureLift Q) (Icc 0 d ×ˢ univ) :=
    (((hμ.comp continuous_fst).continuousOn).mul hP').sub hH.continuousOn
  have hHs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (H r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := H) (contDiffOn_flatHeatEvolution_positive f) hr.1).of_le
      (by simp)
  have hPs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (P (a + r) ∘ torusProj) :=
    contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self (hi r hr))
  have hQsp (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (Q r ∘ torusProj) :=
    (contDiff_const.mul (hPs r hr)).sub (hHs r hr)
  have hQder (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      HasDerivAt (fun v => Q v y) (Q' r y) r := by
    have h := (hder (a + r) (hi r hr) y).comp r ((hasDerivAt_id r).const_add a)
    have h' := ((hμd r).mul h).sub (hasDerivAt_flatHeat_scalar_eq_lap hr.1 f hBase y)
    simp only [Function.comp_def, mul_one] at h'
    change HasDerivAt (fun v => Q v y)
      (-γ r * μ r * P (a + r) y + μ r * DP (a + r) y - flatLap (H r) y) r at h'
    exact h'.congr_deriv (by dsimp only [Q']; ring)
  have hineq (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      Q' r y - flatLap (Q r) y ≤ 0 * Q r y + 0 := by
    have hLap : flatLap (Q r) y = μ r * flatLap (P (a + r)) y - flatLap (H r) y := by
      have hPm : ContDiff ℝ 2 ((fun z => μ r * P (a + r) z) ∘ torusProj) :=
        contDiff_const.mul (hPs r hr)
      have hHm : ContDiff ℝ 2 ((fun z => -H r z) ∘ torusProj) := (hHs r hr).neg
      dsimp only [Q]
      simp only [sub_eq_add_neg]
      rw [flatLap_scalar_add hPm hHm,
        flatLap_scalar_mul, show (fun z => -H r z) = (fun z => (-1 : ℝ) * H r z) from
          funext (fun z => by simp), flatLap_scalar_mul]
      ring
    have hsmall := hsub (a + r) (hi r hr) y
    have hres : DP (a + r) y - γ r * P (a + r) y - flatLap (P (a + r)) y ≤ 0 := by
      dsimp only [γ]
      rw [hval (hm r (Ioo_subset_Icc_self hr))]
      linarith only [hsmall]
    rw [hLap]
    dsimp only [Q']
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ r from Real.exp_nonneg _) hres
    nlinarith only [hh]
  have h0 (y : Torus2) : Q 0 y ≤ 0 := by
    simp [Q, H, μ, f]
  have h := heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) (b := d)
    le_rfl le_rfl hQ hQsp hQder hineq h0
  have hlim : ContinuousWithinAt (fun r => Q r x) (Ico 0 d) d := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hcv : ContinuousOn (fun r => Q r (torusProj ξ)) (Icc 0 d) :=
      hQ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    exact (hcv.continuousWithinAt (right_mem_Icc.mpr hd.le)).mono Ico_subset_Icc_self
  have hdmem : d ∈ closure (Ico 0 d) := by
    rw [closure_Ico hd.ne]
    exact ⟨hd.le, le_rfl⟩
  let hn : NeBot (𝓝[Ico 0 d] d) := mem_closure_iff_nhdsWithin_neBot.mp hdmem
  have hmem : ∀ᶠ r in 𝓝[Ico 0 d] d, r ∈ Ico 0 d := self_mem_nhdsWithin
  have hEnd : Q d x ≤ 0 := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (hmem.mono fun r hr => by simpa only [zero_mul, mul_zero, add_zero] using h r hr x)
  have hend : a + d = b := by dsimp only [d]; ring
  have hInt : (∫ t in 0..d, γ t) = ∫ t in a..b, α t := by
    change (∫ t in 0..d, β (a + t)) = _
    rw [intervalIntegral.integral_comp_add_left, add_zero, hend]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hval (by rwa [uIcc_of_le hab.le] at ht)
  have hmul : μ d * P b x ≤ H d x := by
    dsimp only [Q] at hEnd
    rw [hend] at hEnd
    exact sub_nonpos.mp hEnd
  change Real.exp (-(∫ t in 0..d, γ t)) * P b x ≤ H d x at hmul
  rw [hInt] at hmul
  change _ ≤ flatHeatEvolution (Real.toNNReal d) f x at hmul
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hd.le]),
    Real.coe_toNNReal _ hd.le] at hmul
  simp only [f, ContinuousMap.coe_mk, smul_eq_mul] at hmul
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (∫ r in a..b, α r))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_form_of_components
    {f : ℝ → OneFormVal E} {f' : OneFormVal E} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) :
    HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

private theorem hasDerivAt_form_norm_sq_of_components
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u : ℝ → Torus2 → OneFormVal W} {r : ℝ}
    (hu : ContDiff ℝ 2 (u r ∘ torusProj)) (y : Torus2) (d : Fin 2 → ℝ)
    (h : ∀ i : Fin 2, HasDerivAt (fun t => ‖u t y i‖ ^ 2)
      (flatLap (fun z => ‖u r z i‖ ^ 2) y + d i) r) :
    HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y + ∑ i : Fin 2, d i) r := by
  have hsmooth (i : Fin 2) : ContDiff ℝ 2 ((fun z => ‖u r z i‖ ^ 2) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i).contDiff.comp hu).norm_sq (𝕜 := ℝ)
  have hnorm (z : Torus2) (t : ℝ) : ‖u t z‖ ^ 2 = ‖u t z 0‖ ^ 2 + ‖u t z 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [show (fun t => ‖u t y‖ ^ 2) = fun t => ‖u t y 0‖ ^ 2 + ‖u t y 1‖ ^ 2 from
      funext (hnorm y),
    show (fun z => ‖u r z‖ ^ 2) = fun z => ‖u r z 0‖ ^ 2 + ‖u r z 1‖ ^ 2 from
      funext (fun z => hnorm z r), flatLap_scalar_add (hsmooth 0) (hsmooth 1), Fin.sum_univ_two]
  exact ((h 0).add (h 1)).congr_deriv (by ring)

private theorem hasDerivAt_oneForm_norm_sq_curvature_forced
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → OneFormVal E} {r : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u r ∘ torusProj))
    (y : Torus2) {F : OneFormVal E}
    (hd : HasDerivAt (fun t => u t y) (covLapOneForm act A (u r) y + F) r) :
    HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y + (2 * inner ℝ (u r y) F -
        2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act A j (fun z => u r z i) y‖ ^ 2)) r := by
  let d (i : Fin 2) := 2 * inner ℝ (u r y i) (F i) -
    2 * ∑ j : Fin 2, ‖covD act A j (fun z => u r z i) y‖ ^ 2
  have h (i : Fin 2) : HasDerivAt (fun t => ‖u t y i‖ ^ 2)
      (flatLap (fun z => ‖u r z i‖ ^ 2) y + d i) r := by
    let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
    have hi := π.hasFDerivAt.comp_hasDerivAt r hd
    rw [map_add] at hi
    change HasDerivAt (fun t => u t y i) (covLap act A (fun z => u r z i) y + F i) r at hi
    have hu' : ContDiff ℝ 2 ((fun z => u r z i) ∘ torusProj) := π.contDiff.comp hu
    have hh := hasDerivAt_norm_sq_covHeat_of_skew act hskew (u := fun t z => u t z i) hA hu' y hi
    exact hh.congr_deriv (by simp only [d, add_sub_cancel_left]; ring)
  have hc := hasDerivAt_form_norm_sq_of_components hu y d h
  apply hc.congr_deriv
  simp only [d, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private noncomputable def derivativeCurvatureAction (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => R (g i))

private noncomputable def gradientCurvatureCoupling (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  derivativeCurvatureAction R g +
    transposeCurvatureGradient (derivativeCurvatureAction R (transposeCurvatureGradient g))

omit [FiniteDimensional ℝ E] in
private theorem norm_gradientCurvatureCoupling_le (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) :
    ‖gradientCurvatureCoupling R g‖ ≤ 2 * ‖R‖ * ‖g‖ := by
  calc
    _ ≤ ‖derivativeCurvatureAction R g‖ +
        ‖transposeCurvatureGradient (derivativeCurvatureAction R (transposeCurvatureGradient g))‖ :=
      norm_add_le _ _
    _ ≤ ‖R‖ * ‖g‖ + ‖R‖ * ‖g‖ := by
      rw [norm_transposeCurvatureGradient]
      exact add_le_add (norm_component_curvature_action_le R g)
        ((norm_component_curvature_action_le R (transposeCurvatureGradient g)).trans_eq
          (by rw [norm_transposeCurvatureGradient]))
    _ = _ := by ring

private theorem coupled_first_order_quadratic_bound {w c f U G : ℝ}
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    2 * c * U ^ 2 + w * (4 * c * G ^ 2 + 2 * f * G * U) ≤
      (4 * c + Real.sqrt w * f) * (U ^ 2 + w * G ^ 2) := by
  let d := Real.sqrt w
  have hsq : d ^ 2 = w := Real.sq_sqrt hw
  have hD : 0 ≤ d * f := mul_nonneg (Real.sqrt_nonneg _) hf
  have h : w * (2 * f * G * U) ≤ d * f * (U ^ 2 + w * G ^ 2) := calc
    _ = d * f * (2 * U * (d * G)) := by rw [← hsq]; ring
    _ ≤ d * f * (U ^ 2 + (d * G) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (U - d * G)]) hD
    _ = _ := by rw [mul_pow, hsq]
  have hnon : 0 ≤ c * U ^ 2 := mul_nonneg hc (sq_nonneg _)
  change _ ≤ (4 * c + d * f) * (U ^ 2 + w * G ^ 2)
  nlinarith only [h, hnon]

private theorem coupled_bernstein_residual
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a r : ℝ} (har : a ≤ r) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u : ℝ → Torus2 → OneFormVal E} (hB : ContDiff ℝ 1 (B r ∘ torusProj))
    (hU : ContDiff ℝ 2 (u r ∘ torusProj))
    (hG : ContDiff ℝ 2 (covariantGradientOneForm act (B r) (u r) ∘ torusProj))
    (y : Torus2) {c f : ℝ} (hc : ‖curvatureHeatPotential S act (B r) y‖ ≤ c)
    (hf : 2 * ‖act.toContinuousBilinearMap‖ *
        ‖covariantGradient S.bracket (B r) (fun z => curvature S (B r) z 0 1) y‖ ≤ f)
    (hu : HasDerivAt (fun t => u t y) (covLapCurv S act (B r) (u r) y) r)
    (hg : let g := fun t => covariantGradientOneForm act (B t) (u t)
      ∀ i j : Fin 2, HasDerivAt (fun t => g t y i j)
        (covLapCurv S act (B r) (fun z => g r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) +
          (2 : ℝ) • (∑ l : Fin 2,
            act (covD S.bracket (B r) j (fun z => curvature S (B r) z i l) y) (u r y l))) r) :
    let P := fun t z => ‖u t z‖ ^ 2 + (t - a) * ‖covariantGradientOneForm act (B t) (u t) z‖ ^ 2
    deriv (fun t => P t y) r - flatLap (P r) y ≤
      (4 * c + Real.sqrt (r - a) * f) * P r y := by
  let g (t : ℝ) := covariantGradientOneForm act (B t) (u t)
  let R := curvatureHeatPotential S act (B r) y
  let Q := curvatureGradientForcing S act (B r) y (u r y)
  let J := gradientCurvatureCoupling R (g r y) + Q
  let P (t : ℝ) (z : Torus2) := ‖u t z‖ ^ 2 + (t - a) * ‖g t z‖ ^ 2
  let D (i : Fin 2) := ∑ j : Fin 2, ∑ k : Fin 2,
    ‖covD act (B r) k (fun z => g r z i j) y‖ ^ 2
  have hnorm : (∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) =
      ‖g r y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, g, covariantGradientOneForm, covariantGradient]
  have huD : HasDerivAt (fun t => u t y) (covLapOneForm act (B r) (u r) y + R (u r y)) r := by
    simpa only [R, curvatureHeatPotential_apply, covLapCurv] using hu
  have h₁ := hasDerivAt_oneForm_norm_sq_curvature_forced act hskew (u := u) hB hU y huD
  rw [hnorm] at h₁
  have hgi (i : Fin 2) : ContDiff ℝ 2 ((fun z => g r z i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp hG
  have hgD (i : Fin 2) : HasDerivAt (fun t => g t y i)
      (covLapOneForm act (B r) (fun z => g r z i) y + J i) r := by
    apply hasDerivAt_form_of_components
    intro j
    have h := hg i j
    change HasDerivAt (fun t => g t y i j)
      (covLapCurv S act (B r) (fun z => g r z i) y j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) + Q i j) r at h
    have hJ : J i j = R (g r y i) j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) + Q i j := by
      suffices R (transposeCurvatureGradient (g r y) j) i =
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) by
        change (R (g r y i) j + R (transposeCurvatureGradient (g r y) j) i) + Q i j = _
        rw [this]
      dsimp only [R]
      rw [curvatureHeatPotential_apply]
      rfl
    change HasDerivAt (fun t => g t y i j)
      (covLapOneForm act (B r) (fun z => g r z i) y j + J i j) r
    rw [hJ]
    have hL : covLapCurv S act (B r) (fun z => g r z i) y j =
        covLapOneForm act (B r) (fun z => g r z i) y j + R (g r y i) j := rfl
    rw [hL] at h
    exact h.congr_deriv (by abel)
  have hdg (i : Fin 2) : HasDerivAt (fun t => ‖g t y i‖ ^ 2)
      (flatLap (fun z => ‖g r z i‖ ^ 2) y + (2 * inner ℝ (g r y i) (J i) - 2 * D i)) r :=
    hasDerivAt_oneForm_norm_sq_curvature_forced act hskew (u := fun t z => g t z i)
      hB (hgi i) y (hgD i)
  have h₂ := hasDerivAt_form_norm_sq_of_components (u := g) hG y
    (fun i => 2 * inner ℝ (g r y i) (J i) - 2 * D i) hdg
  have h₂' : HasDerivAt (fun t => ‖g t y‖ ^ 2)
      (flatLap (fun z => ‖g r z‖ ^ 2) y + (2 * inner ℝ (g r y) J - 2 * ∑ i, D i)) r := by
    apply h₂.congr_deriv
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hP := h₁.add (((hasDerivAt_id r).sub_const a).mul h₂')
  change HasDerivAt (fun t => P t y)
    (flatLap (fun z => ‖u r z‖ ^ 2) y + (2 * inner ℝ (u r y) (R (u r y)) - 2 * ‖g r y‖ ^ 2) +
      (1 * ‖g r y‖ ^ 2 + (r - a) * (flatLap (fun z => ‖g r z‖ ^ 2) y +
        (2 * inner ℝ (g r y) J - 2 * ∑ i, D i)))) r at hP
  have hLap : flatLap (P r) y = flatLap (fun z => ‖u r z‖ ^ 2) y +
      (r - a) * flatLap (fun z => ‖g r z‖ ^ 2) y := by
    have hNu : ContDiff ℝ 2 ((fun z => ‖u r z‖ ^ 2) ∘ torusProj) :=
      hU.norm_sq (𝕜 := ℝ)
    have hNg : ContDiff ℝ 2 ((fun z => (r - a) * ‖g r z‖ ^ 2) ∘ torusProj) :=
      contDiff_const.mul (hG.norm_sq (𝕜 := ℝ))
    dsimp only [P]
    rw [flatLap_scalar_add hNu hNg, flatLap_scalar_mul]
  change deriv (fun t => P t y) r - flatLap (P r) y ≤
    (4 * c + Real.sqrt (r - a) * f) * P r y
  rw [hP.deriv, hLap]
  simp only [one_mul]
  have hNu : inner ℝ (u r y) (R (u r y)) ≤ c * ‖u r y‖ ^ 2 := calc
    _ ≤ ‖u r y‖ * ‖R (u r y)‖ := real_inner_le_norm _ _
    _ ≤ ‖u r y‖ * (c * ‖u r y‖) := mul_le_mul_of_nonneg_left
      ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have hJnorm : ‖J‖ ≤ 2 * c * ‖g r y‖ + f * ‖u r y‖ := calc
    _ ≤ ‖gradientCurvatureCoupling R (g r y)‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ 2 * c * ‖g r y‖ + f * ‖u r y‖ := add_le_add
      ((norm_gradientCurvatureCoupling_le R _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (norm_nonneg _)))
      ((norm_curvatureGradientForcing_le S act (B r) y _).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))
  have hNg : inner ℝ (g r y) J ≤ 2 * c * ‖g r y‖ ^ 2 + f * ‖g r y‖ * ‖u r y‖ := calc
    _ ≤ ‖g r y‖ * ‖J‖ := real_inner_le_norm _ _
    _ ≤ ‖g r y‖ * (2 * c * ‖g r y‖ + f * ‖u r y‖) :=
      mul_le_mul_of_nonneg_left hJnorm (norm_nonneg _)
    _ = _ := by ring
  have hD : 0 ≤ ∑ i, D i :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hW : 0 ≤ r - a := sub_nonneg.mpr har
  have hG' := mul_le_mul_of_nonneg_left hNg (show 0 ≤ 2 * (r - a) by positivity)
  have hD' := mul_nonneg hW hD
  have hbound := coupled_first_order_quadratic_bound (U := ‖u r y‖) (G := ‖g r y‖) hW
    ((norm_nonneg _).trans hc) ((by positivity : 0 ≤ 2 * ‖act.toContinuousBilinearMap‖ *
      ‖covariantGradient S.bracket (B r) (fun z => curvature S (B r) z 0 1) y‖).trans hf)
  dsimp only [P]
  nlinarith only [hNu, hG', hD', hbound, sq_nonneg ‖g r y‖]

private theorem localization_continuous_sup_norm {W : Type*} [NormedAddCommGroup W]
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
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) y

private theorem continuous_curvatureGradient_coefficients
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 2 (curvatureLift B) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => curvatureHeatPotential S act (B p.1) p.2) ∧
    Continuous (fun p : Icc a b × Torus2 =>
      covariantGradient S.bracket (B p.1) (fun z => curvature S (B p.1) z 0 1) p.2) := by
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 1 (curvatureLift (fun r y => curvature S (B r) y i j)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_component_lift S hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hB) i j
  have hFc (i j : Fin 2) : Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j) (hF i j).continuousOn
  refine ⟨((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hFc i))).const_smul (2 : ℝ), ?_⟩
  have hd (j : Fin 2) : Continuous (fun p : Icc a b × Torus2 =>
      covD S.bracket (B p.1) j (F p.1) p.2) := by
    apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (F r))
    have hp := contDiffOn_torusPartial_lift (f := F) hab (m := 0)
      (by simpa only [zero_add] using hF 0 1) j
    have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp_continuousOn
      hB.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hb).clm_apply (hF 0 1).continuousOn)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔨)).symm.continuous.comp
    (continuous_pi hd)

private theorem hasDerivAt_time_slice_of_contDiffOn {a b : ℝ}
    {P : ℝ → Torus2 → ℝ} (hP : ContDiffOn ℝ 2 (curvatureLift P) (Icc a b ×ˢ univ))
    (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
    HasDerivAt (fun v => P v y) (deriv (fun v => P v y) r) r := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  have hp : ContDiffOn ℝ 2 (fun t => P t (torusProj ξ)) (Icc a b) :=
    hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)
  exact ((hp.differentiableOn (by simp) r (Ioo_subset_Icc_self hr)).differentiableAt
    (Icc_mem_nhds hr.1 hr.2)).hasDerivAt

/-- Pointwise first-derivative smoothing for the homogeneous curved heat
equation. Both curvature actions contribute to the exponent. The derivative
of the curvature has weight equal to the square root of the elapsed time. -/
theorem lag_mul_norm_covariantGradientOneForm_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u) (x : Torus2) :
    (b - a) * ‖covariantGradientOneForm act (B b) (u b) x‖ ^ 2 ≤
      Real.exp (∫ r in a..b,
        4 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
        Real.sqrt (r - a) * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
            (fun y => curvature S (B r) y 0 1) z‖))) *
        (∫ y, torusHeatKernel (b - a) (x - y) * ‖u a y‖ ^ 2) := by
  let g (r : ℝ) := covariantGradientOneForm act (B r) (u r)
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let F (r : ℝ) (z : Torus2) := covariantGradient S.bracket (B r)
    (fun y => curvature S (B r) y 0 1) z
  let c (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let f (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖F r z‖
  let α (r : ℝ) := 4 * c r + Real.sqrt (r - a) * f r
  let P (r : ℝ) (z : Torus2) := ‖u r z‖ ^ 2 + (r - a) * ‖g r z‖ ^ 2
  have hBs : ContDiffOn ℝ 2 (curvatureLift B) (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hg := covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hu
  have hc := continuous_curvatureGradient_coefficients S act hab hBs
  obtain ⟨hR, hR'⟩ := localization_continuous_sup_norm (f := R) hc.1
  obtain ⟨hF, hF'⟩ := localization_continuous_sup_norm (f := F) hc.2
  have hα : ContinuousOn α (Icc a b) := (hR.const_mul _).add
    ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hF.const_mul _))
  have hGs : ContDiffOn ℝ 2 (curvatureLift g) (Icc a b ×ˢ univ) := hg.1.of_le (by simp)
  have hUs : ContDiffOn ℝ 2 (curvatureLift u) (Icc a b ×ˢ univ) := hu.1.of_le (by simp)
  have hTime : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => q.1 - a) (Icc a b ×ˢ univ) :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hP : ContDiffOn ℝ 2 (curvatureLift P) (Icc a b ×ˢ univ) :=
    (hUs.norm_sq (𝕜 := ℝ)).add (hTime.mul (hGs.norm_sq (𝕜 := ℝ)))
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      deriv (fun v => P v y) r - flatLap (P r) y ≤ α r * P r y := by
    have hrI := Ioo_subset_Icc_self hr
    have hA := (contDiff_torusLift_slice (f := B) hBs hrI).of_le one_le_two
    have hu' := contDiff_torusLift_slice (f := u) hUs hrI
    have hg' := contDiff_torusLift_slice (f := g) hGs hrI
    exact coupled_bernstein_residual S act hskew (a := a) (B := B) (u := u)
      (c := c r) (f := f r) hr.1.le hA hu' hg' y
      (hR' r hrI y) (mul_le_mul_of_nonneg_left (hF' r hrI y) (by positivity))
      (hu.2 r (by rwa [interior_Icc]) y) (hg.2 r hr y)
  have h := scalar_flat_max_comparison hab hP (hasDerivAt_time_slice_of_contDiffOn hP) hα hsub x
  have h0 : P a = fun z => ‖u a z‖ ^ 2 := funext (fun z => by simp [P])
  rw [h0] at h
  exact (le_add_of_nonneg_left (sq_nonneg ‖u b x‖)).trans h

private theorem terminal_window_from_weighted_force {s t : ℝ} (hst : s < t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    let M := ∫ r in s..t, Real.sqrt (r - s) * f r
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + M ^ 2)) ∧
      (∫ r in a..t, Real.sqrt (r - a) * f r) ≤ 1 := by
  let d := t - s
  let F (r : ℝ) := Real.sqrt (r - s) * f r
  let M := ∫ r in s..t, F r
  let δ := d / (2 * (1 + M ^ 2))
  let a := t - δ
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))
  have hden : 0 < 1 + M ^ 2 := by positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδhalf : δ ≤ d / 2 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by nlinarith [sq_nonneg M])
  have hmid : (s + t) / 2 ≤ a := by dsimp [a, d] at *; linarith
  have hsa : s ≤ a := by linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hlen : t - a = δ := by dsimp only [a]; ring
  refine ⟨a, hmid, hat, hlen, ?_⟩
  let k := Real.sqrt (2 * δ / d)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hksq : k ^ 2 = 2 * δ / d := Real.sq_sqrt (by positivity)
  have hkM : k * M ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hk hM) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    rw [mul_pow, hksq, one_pow]
    have heq : 2 * δ / d = 1 / (1 + M ^ 2) := by
      dsimp only [δ]
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [heq]
    exact (div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg M]))
  have hScale (r : ℝ) (hr : r ∈ Icc a t) :
      Real.sqrt (r - a) ≤ k * Real.sqrt (r - s) := by
    have hrs : 0 ≤ r - s := sub_nonneg.mpr (hsa.trans hr.1)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hksq, Real.sq_sqrt (sub_nonneg.mpr hr.1), Real.sq_sqrt hrs]
    have heq : δ = (2 * δ / d) * (d / 2) := by field_simp [ne_of_gt hd]
    calc
      _ ≤ δ := by linarith [hr.2]
      _ = _ := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [d]; linarith [hr.1]) (by positivity)
  have hF : ContinuousOn F (Icc s t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul (hf.mono hsub)
  have hM' : (∫ r in a..t, F r) ≤ M := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((hF.mono (Icc_subset_Icc_right hat.le)).intervalIntegrable_of_Icc (μ := volume) hsa)
      ((hF.mono hsub).intervalIntegrable_of_Icc (μ := volume) hat.le)
    have hnon : 0 ≤ ∫ r in s..a, F r := intervalIntegral.integral_nonneg hsa (fun r hr =>
      mul_nonneg (Real.sqrt_nonneg _) (hfn r (Icc_subset_Icc_right hat.le hr)))
    change _ ≤ ∫ r in s..t, F r
    linarith only [h, hnon]
  calc
    _ ≤ ∫ r in a..t, k * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul k).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ k * (Real.sqrt (r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = k * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ k * M := mul_le_mul_of_nonneg_left hM' hk
    _ ≤ 1 := hkM

private theorem flat_curvature_column_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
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

omit [FiniteDimensional ℝ E] in
private theorem integrate_curvature_column_sq {d e C J : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) (w : OneFormVal E) {u : Torus2 → OneFormVal E} (hu : Continuous u)
    (h : ∀ z, ‖u z‖ ≤ (J * torusHeatKernel d (z - y)) * ‖w‖)
    (hC : ∀ z, torusHeatKernel d z ≤ C) :
    (∫ z, torusHeatKernel e (x - z) * ‖u z‖ ^ 2) ≤
      J ^ 2 * (C * ‖w‖ ^ 2 * torusHeatKernel (d + e) (x - y)) := by
  let F (z : Torus2) := torusHeatKernel e (x - z)
  let G (z : Torus2) := torusHeatKernel d (z - y)
  have hF : Continuous F := (continuous_torusHeatKernel he).comp
    (continuous_const.sub continuous_id)
  have hG : Continuous G := (continuous_torusHeatKernel hd).comp
    (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ z, (J ^ 2 * (C * ‖w‖ ^ 2)) * (F z * G z) := by
      refine integral_mono
        ((hF.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hF.mul hG).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have hFn : 0 ≤ F z := (torusHeatKernel_pos he _).le
      have hGn : 0 ≤ G z := (torusHeatKernel_pos hd _).le
      have hsq : ‖u z‖ ^ 2 ≤ J ^ 2 * G z ^ 2 * ‖w‖ ^ 2 := by
        simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      have hGsq : G z ^ 2 ≤ C * G z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hC (z - y)) hGn
      calc
        _ ≤ F z * (J ^ 2 * G z ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hFn
        _ ≤ F z * (J ^ 2 * (C * G z) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGsq (sq_nonneg _)) (sq_nonneg _)) hFn
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul,
        show (∫ z, F z * G z) = _ from flat_curvature_column_convolution hd he x y]
      ring

/-- First terminal derivative of the actual curvature kernel. The weighted
curvature derivative enters polynomially, the zeroth-order potential
contributes its ordinary Gronwall factor, and the spatial profile has the
full flat heat lag. -/
theorem exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantGradientOneForm act (B t) (fun z => q s y t z w) x‖ ^ 2 ≤
        Real.exp (4 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
          (C * (1 + (weightedCurvatureGradient01L1 S act B s t) ^ 2) * ‖w‖ ^ 2 *
            torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨4 * C * Real.exp 1, by positivity, ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let F (r : ℝ) (z : Torus2) :=
    covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let f (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖F r z‖
  let M := weightedCurvatureGradient01L1 S act B s t
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have hBs : ContDiffOn ℝ 2 (curvatureLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  have hc := continuous_curvatureGradient_coefficients S act hst hBs
  obtain ⟨hκ, hκ'⟩ := localization_continuous_sup_norm (f := R) hc.1
  obtain ⟨hF, hF'⟩ := localization_continuous_sup_norm (f := F) hc.2
  have hfn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ f r :=
    mul_nonneg (by positivity) ((norm_nonneg (F r 0)).trans (hF' r hr 0))
  obtain ⟨a, hmid, hat, hLen, hSmall⟩ :=
    terminal_window_from_weighted_force hst (hF.const_mul (2 * ‖act.toContinuousBilinearMap‖)) hfn
  have hsa : s < a := by linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  let u (r : ℝ) (z : Torus2) := q s y r z w
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa hat ht hBa hq y w
  let J := ∫ r in s..a, κ r
  let L := ∫ r in a..t, 4 * κ r + Real.sqrt (r - a) * f r
  let K := torusHeatKernel d (x - y)
  let G := ‖covariantGradientOneForm act (B t) (u t) x‖ ^ 2
  have hLoc : (t - a) * G ≤ Real.exp L *
      (∫ z, torusHeatKernel (t - a) (x - z) * ‖u a z‖ ^ 2) :=
    lag_mul_norm_covariantGradientOneForm_sq_le S act hact hskew
      (hs.trans hsa) hat ht hB hu x
  have hU (z : Torus2) : ‖u a z‖ ≤ (Real.exp J * torusHeatKernel (a - s) (z - y)) * ‖w‖ :=
    ((q s y a z).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew (hB.1.of_le (by simp))
        hq hs hsa (hat.le.trans ht) y z) (norm_nonneg _))
  have hUc : Continuous (u a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hat.le)).continuous
  have hSup (z : Torus2) : torusHeatKernel (a - s) z ≤ 2 * C / d := calc
    _ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * (a - s))) / (a - s) :=
      hFlat (sub_pos.mpr hsa) (by linarith) z
    _ ≤ C / (a - s) := by
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hsa.le)
      exact mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    _ ≤ C / (d / 2) :=
      div_le_div_of_nonneg_left hC.le (by positivity) (by dsimp only [d]; linarith)
    _ = _ := by field_simp [ne_of_gt hd]
  have hI := integrate_curvature_column_sq (sub_pos.mpr hsa) (sub_pos.mpr hat) x y w hUc hU hSup
  rw [show a - s + (t - a) = d by dsimp only [d]; ring] at hI
  have hκsa := (hκ.mono (Icc_subset_Icc_right hat.le)).intervalIntegrable_of_Icc
    (μ := volume) hsa.le
  have hκat := (hκ.mono (Icc_subset_Icc_left hsa.le)).intervalIntegrable_of_Icc
    (μ := volume) hat.le
  have hF_at : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      ((hF.const_mul _).mono (Icc_subset_Icc_left hsa.le))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hκsa hκat
  have hJn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hsa.le (fun r hr =>
      (norm_nonneg (R r 0)).trans (hκ' r (Icc_subset_Icc_right hat.le hr) 0))
  have hLt : L ≤ 4 * (∫ r in a..t, κ r) + 1 := by
    dsimp only [L]
    rw [intervalIntegral.integral_add (hκat.const_mul _) (hF_at.intervalIntegrable_of_Icc hat.le),
      intervalIntegral.integral_const_mul]
    exact add_le_add le_rfl hSmall
  have hExp : Real.exp L * (Real.exp J) ^ 2 ≤ Real.exp (4 * (∫ r in s..t, κ r) + 1) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change J + _ = _ at hAdd
    linarith only [hLt, hAdd, hJn]
  have hh := hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg L))
  rw [← mul_assoc] at hh
  have hKn : 0 ≤ K := (torusHeatKernel_pos hd _).le
  have hmul : d / (2 * (1 + M ^ 2)) * G ≤
      Real.exp (4 * (∫ r in s..t, κ r) + 1) * ((2 * C / d) * ‖w‖ ^ 2 * K) := by
    rw [hLen] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hExp (by positivity))
  change G ≤ Real.exp (4 * ∫ r in s..t, κ r) *
    (4 * C * Real.exp 1 * (1 + M ^ 2) * ‖w‖ ^ 2 * K / d ^ 2)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hd 2)).mpr
  calc
    G * d ^ 2 = 2 * (1 + M ^ 2) * d * ((d / (2 * (1 + M ^ 2))) * G) := by
      field_simp [show 1 + M ^ 2 ≠ 0 by positivity]
    _ ≤ 2 * (1 + M ^ 2) * d *
        (Real.exp (4 * (∫ r in s..t, κ r) + 1) * ((2 * C / d) * ‖w‖ ^ 2 * K)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      field_simp [ne_of_gt hd]
      ring

/-- First terminal derivative of the actual curvature kernel, with an intrinsic Gaussian
profile and linear loss in the source-relative weighted curvature derivative. -/
theorem exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantGradientOneForm act (B t) (fun z => q s y t z w) x‖ ≤
        Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
          (C * (1 + weightedCurvatureGradient01L1 S act B s t) * ‖w‖ *
            Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / ((t - s) * Real.sqrt (t - s))) := by
  obtain ⟨C, hC, hColumn⟩ := exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_sq_le
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let d := t - s
  let M := weightedCurvatureGradient01L1 S act B s t
  let J := ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  let F (r : ℝ) (z : Torus2) :=
    covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z
  have hd : 0 < d := sub_pos.mpr hst
  have hBs : ContDiffOn ℝ 2 (curvatureLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨_, hF⟩ := localization_continuous_sup_norm (f := F)
    (continuous_curvatureGradient_coefficients S act hst hBs).2
  have hM : 0 ≤ M := by
    apply intervalIntegral.integral_nonneg hst.le
    intro r hr
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      ((norm_nonneg _).trans (hF r hr 0)))
  have hM' : 1 + M ^ 2 ≤ (1 + M) ^ 2 := by nlinarith only [hM]
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hJ : (Real.exp (2 * J)) ^ 2 = Real.exp (4 * J) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hK : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  have hK' : 0 ≤ torusHeatKernel d (x - y) := (torusHeatKernel_pos hd _).le
  change _ ≤ Real.exp (2 * J) *
    (Real.sqrt (C * D) * (1 + M) * ‖w‖ * Q / (d * Real.sqrt d))
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ Real.exp (4 * J) * (C * (1 + M ^ 2) * ‖w‖ ^ 2 *
        torusHeatKernel d (x - y) / d ^ 2) := hColumn S act hact hskew hB hq hs hst ht hone y x w
    _ ≤ Real.exp (4 * J) * (C * (1 + M) ^ 2 * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / d ^ 2) := by
      gcongr
    _ = _ := by
      simp only [mul_pow, div_pow, hJ, Real.sq_sqrt (mul_nonneg hC.le hD.le), Real.sq_sqrt hd.le]
      field_simp [ne_of_gt hd]

end Proofs
end YangMillsGlobal
