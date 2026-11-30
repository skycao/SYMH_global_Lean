/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundComponentRepresentation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Curved heat differences in orthogonal representations

The pulled-back curved heat equation has a directional flux and lower-order terms built from
the connection perturbation. This module proves the split equation and its regularity on
positive time slabs for the curved clause of the heat comparison (TeX L6357–6365).
-/

public section

open Filter Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Internal. The directional flux of the curved heat difference for a linear action. -/
@[expose] noncomputable def roughCurvedDifferenceFluxGeneral
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (U : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal W) (j : Fin 2) (x : Torus2) : OneFormVal W :=
  (2 : ℝ) • oneFormAct a (U x j) (u x)

/-- Internal. The lower-order forcing, with the curvature difference expanded in dimension two. -/
@[expose] noncomputable def roughCurvedDifferenceLowerOrderGeneral (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (Bs U : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal W) (x : Torus2) : OneFormVal W :=
  -((2 : ℝ) • oneFormAct a (backgroundCovDivergence S Bs U x) (u x)) +
    (∑ j : Fin 2, oneFormAct a (U x j) (oneFormAct a (U x j) (u x))) +
    (2 : ℝ) • rotBlock (a (covariantCurl S Bs U x + S.bracket (U x 0) (U x 1))) (u x)

/-- Internal. The raw forcing before integrating the directional flux by parts. -/
@[expose] noncomputable def roughCurvedDifferenceForcingGeneral (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (Bs U : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal W) (x : Torus2) : OneFormVal W :=
  (∑ j : Fin 2, covD (oneFormAct a) Bs j (roughCurvedDifferenceFluxGeneral a U u j) x) +
    roughCurvedDifferenceLowerOrderGeneral S a Bs U u x

omit [FiniteDimensional ℝ W] in
private theorem curvedDiffGeneral_curvAct_add (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) {A U : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (x : Torus2) (u : OneFormVal W) :
    curvAct S a (A + U) x u = curvAct S a A x u +
      rotBlock (a (covariantCurl S A U x + S.bracket (U x 0) (U x 1))) u := by
  have hcomp {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => f (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hf.differentiable (by simp))
  rw [curvAct_eq_rotBlock, curvAct_eq_rotBlock,
    curvature_zero_one_add_covariantCurl S (hcomp hA) (hcomp hU)]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [map_add, add_assoc, neg_add_rev, add_comm, add_left_comm]

private theorem curvedDiffGeneral_covD_flux (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal W}
    (hU : ContDiff ℝ 1 (U ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD (oneFormAct a) A j (roughCurvedDifferenceFluxGeneral a U u j) x =
      (2 : ℝ) • covD (oneFormAct a) A j (fun y => oneFormAct a (U y j) (u y)) x := by
  let L := (oneFormAct a).toContinuousBilinearMap
  have hUj : ContDiff ℝ 1 ((fun y => U y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hU
  let f : Torus2 → OneFormVal W := fun y => oneFormAct a (U y j) (u y)
  have hLu : ContDiff ℝ 1 (f ∘ torusProj) := L.isBoundedBilinearMap.contDiff.comp₂ hUj hu
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := (hLu.differentiable (by simp) y).hasFDerivAt
  have hs := hd.const_smul (2 : ℝ)
  change HasFDerivAt (roughCurvedDifferenceFluxGeneral a U u j ∘ torusProj) _ y at hs
  unfold covD
  rw [torusPartial_torusProj hs.differentiableAt, torusPartial_torusProj hd.differentiableAt,
    hs.fderiv, hd.fderiv]
  simp [roughCurvedDifferenceFluxGeneral, smul_add]

private theorem curvedDiffGeneral_generator_sub (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    (ha : ∀ X Y z, a (S.bracket X Y) z = a X (a Y z) - a Y (a X z))
    {A U : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal W}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S a (A + U) u x -
        oneFormAct a (backgroundCovDivergence S A U x) (u x) -
        covLapCurv S a A v x =
      covLapCurv S a A (u - v) x + roughCurvedDifferenceForcingGeneral S a A U u x := by
  let act := oneFormAct a
  have hAU : ContDiff ℝ 1 ((A + U) ∘ torusProj) := hA.add hU
  have huv : ContDiff ℝ 2 ((u - v) ∘ torusProj) := hu.sub hv
  have hdiv := S.covLap_add_sub_backgroundCovDivergence_eq_divergenceForm act
    (oneFormAct_bracket S a ha) hA hU hu x
  have hsub := congrFun (covLap_sub_of_contDiff act hA hu hv) x
  change covLap act A (u - v) x = covLap act A u x - covLap act A v x at hsub
  have hcurv : curvAct S a A x (u x - v x) = curvAct S a A x (u x) - curvAct S a A x (v x) := by
    apply PiLp.ext
    intro i
    simp only [curvAct, WithLp.ofLp_toLp, PiLp.sub_apply, map_sub, Finset.sum_sub_distrib]
  have h₁ := covLap_oneFormAct_eq_covLapOneForm a hAU hu x
  have h₂ := covLap_oneFormAct_eq_covLapOneForm a hA hv x
  have h₃ := covLap_oneFormAct_eq_covLapOneForm a hA huv x
  simp only [covLapCurv, ← h₁, ← h₂, ← h₃, Pi.sub_apply, hcurv,
    curvedDiffGeneral_curvAct_add S a hA hU, smul_sub, smul_add,
    roughCurvedDifferenceForcingGeneral, roughCurvedDifferenceLowerOrderGeneral,
    curvedDiffGeneral_covD_flux a hU (hu.of_le (by simp)), ← Finset.smul_sum]
  rw [hsub, ← sub_add_cancel (covLap _ (A + U) u x) (act (backgroundCovDivergence S A U x) (u x)),
    hdiv]
  dsimp only [act]
  abel

/-- Internal. The raw forcing expressed using the covariant derivative at the pulled connection. -/
theorem roughCurvedDifferenceForcingGeneral_eq_on_gaugedConnection (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    (ha : ∀ X Y z, a (S.bracket X Y) z = a X (a Y z) - a Y (a X z))
    {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal W}
    (hU : ContDiff ℝ 1 (U ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) :
    let act := oneFormAct a
    roughCurvedDifferenceForcingGeneral S a A U u x =
      (∑ j : Fin 2, ((2 : ℝ) • act (U x j) (covD act (A + U) j u x) -
        act (U x j) (act (U x j) (u x)))) +
      (2 : ℝ) • rotBlock (a (covariantCurl S A U x + S.bracket (U x 0) (U x 1))) (u x) := by
  let act := oneFormAct a
  have hD (j : Fin 2) := covD_act_apply S act (oneFormAct_bracket S a ha) A
    (φ := fun y => U y j) (ψ := u)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hU.differentiable (by simp))) (hu.differentiable (by simp)) j x
  have hSum : act (backgroundCovDivergence S A U x) (u x) =
      ∑ j : Fin 2, act (covD S.bracket A j (fun y => U y j) x) (u x) := by
    simp only [backgroundCovDivergence, map_sum, LinearMap.sum_apply]
  dsimp only [act] at hD hSum
  dsimp only
  simp only [roughCurvedDifferenceForcingGeneral, roughCurvedDifferenceLowerOrderGeneral,
    curvedDiffGeneral_covD_flux a hU hu, hSum, hD, covD_add_connection,
    map_add, smul_add, two_smul, Fin.sum_univ_two]
  abel

section GaugeCovariance

variable (R : YMHSetting n 𝔤 W)

local notation "R₂" => componentSetting R

private theorem curvedDiffGeneral_eq_matrixGaugeActionConn {k : Torus2 → R.G}
    {A A' : Torus2 → OneFormVal 𝔤} (hk : IsSmoothGaugeActionConn R k A A') :
    A' = R.matrixGaugeActionConn k A := by
  funext x
  refine PiLp.ext fun i => R.ι_injective ?_
  exact (hk.2 x i).trans ((R.isSmoothGaugeActionConn_matrixGaugeActionConn k hk.1 A).2 x i).symm

/-- Internal. The componentwise smooth gauge action transports the covariant derivative. -/
theorem covD_componentSetting_of_smoothGaugeAction {k : Torus2 → R.G}
    {A A' : Torus2 → OneFormVal 𝔤} {w : Torus2 → OneFormVal W}
    (hk : IsSmoothGaugeActionConn R k A A') (hw : ContDiff ℝ 1 (w ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD (oneFormAct (higgsAct R)) A' j (fun y => (R₂).ρ (k y) (w y)) x =
      (R₂).ρ (k x) (covD (oneFormAct (higgsAct R)) A j w x) := by
  rw [curvedDiffGeneral_eq_matrixGaugeActionConn R hk, ← higgsAct_componentSetting R]
  exact (R₂).covD_ρStar_matrixGaugeActionConn k hk.1 A (hw.differentiable (by simp)) j x

/-- Internal. The componentwise smooth gauge action transports the covariant Laplacian. -/
theorem covLap_componentSetting_of_smoothGaugeAction {k : Torus2 → R.G}
    {A A' : Torus2 → OneFormVal 𝔤} {w : Torus2 → OneFormVal W}
    (hk : IsSmoothGaugeActionConn R k A A') (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hw : ContDiff ℝ 2 (w ∘ torusProj)) (x : Torus2) :
    covLap (oneFormAct (higgsAct R)) A' (fun y => (R₂).ρ (k y) (w y)) x =
      (R₂).ρ (k x) (covLap (oneFormAct (higgsAct R)) A w x) := by
  rw [curvedDiffGeneral_eq_matrixGaugeActionConn R hk, ← higgsAct_componentSetting R]
  exact (R₂).covLap_ρStar_matrixGaugeActionConn k hk.1 A hA hw x

/-- Internal. The componentwise smooth gauge action transports the generator with curvature. -/
theorem covLapCurv_componentSetting_of_smoothGaugeAction {k : Torus2 → R.G}
    {A A' : Torus2 → OneFormVal 𝔤} {w : Torus2 → OneFormVal W}
    (hk : IsSmoothGaugeActionConn R k A A') (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hA' : ContDiff ℝ 1 (A' ∘ torusProj)) (hw : ContDiff ℝ 2 (w ∘ torusProj)) (x : Torus2) :
    covLapCurv R (higgsAct R) A' (fun y => (R₂).ρ (k y) (w y)) x =
      (R₂).ρ (k x) (covLapCurv R (higgsAct R) A w x) := by
  have hρ := (R₂).contDiff_representationOperator_of_isSmoothGauge (g := k) hk.1
  have hw' : ContDiff ℝ 2 ((fun y => (R₂).ρ (k y) (w y)) ∘ torusProj) :=
    (hρ.of_le (by simp)).clm_apply hw
  simp only [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm _ hA' hw',
    ← covLap_oneFormAct_eq_covLapOneForm _ hA hw, map_add, map_smul,
    covLap_componentSetting_of_smoothGaugeAction R hk hA hw]
  congr 2
  apply PiLp.ext
  intro i
  simp only [curvAct, componentSetting_ρ_apply, PiLp.toLp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [curvedDiffGeneral_eq_matrixGaugeActionConn R hk,
    R.curvature_matrixGaugeActionConn k hk.1 A (hA.differentiable (by simp))]
  exact R.ρStar_matrixAdjointOperator_ρ (k x) _ _

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- Internal. Pulling back a curved heat residual adds the infinitesimal gauge ODE term. -/
theorem hasDerivAt_componentSetting_gaugeInv_covLapCurv
    {B Bs U : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → OneFormVal W}
    {g : ℝ → Torus2 → R.G} {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (hg : IsSmoothGaugeActionConn R (g t)⁻¹ (B t) (Bs t + U t))
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hC : ContDiff ℝ 1 ((Bs t + U t) ∘ torusProj))
    (hw : ContDiff ℝ 2 (w t ∘ torusProj)) (x : Torus2)
    (hODE : GaugeMatrixDerivWithinAt (fun s => R.matrixOf (g s x))
      (R.matrixOf (g t x) * R.ι (backgroundCovDivergence R (Bs t) (U t) x)) J t)
    {d : OneFormVal W} (hd : HasDerivAt (fun s => w s x) d t) :
    let pull := fun s y => (R₂).ρ (g s y)⁻¹ (w s y)
    HasDerivAt (fun s => pull s x)
      (covLapCurv R (higgsAct R) (Bs t + U t) (pull t) x +
        (R₂).ρ (g t x)⁻¹ (d - covLapCurv R (higgsAct R) (B t) (w t) x) -
        oneFormAct (higgsAct R) (backgroundCovDivergence R (Bs t) (U t) x) (pull t x)) t := by
  dsimp only
  refine ((R₂).hasDerivAt_ρ_gaugeInv_apply hJ (W := backgroundCovDivergence R (Bs t) (U t) x)
    (g := g) hODE hd).congr_deriv ?_
  have hLap := covLapCurv_componentSetting_of_smoothGaugeAction R hg hB hC hw x
  simp only [Pi.inv_apply] at hLap
  erw [hLap, map_sub, ← higgsAct_componentSetting R]
  change _ - higgsAct R₂ _ _ = _
  erw [← add_sub_assoc, add_sub_cancel_left]

end GaugeCovariance

private noncomputable abbrev curvedDiffGeneral_lift {E : Type*} (f : ℝ → Torus2 → E)
    (z : ℝ × (Fin 2 → ℝ)) : E := f z.1 (torusProj z.2)

private theorem curvedDiffGeneral_covD_lift {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift B) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift u) (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s => covD act (B s) j (u s))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ha : t / 2 < T := (half_lt_self ht.1).trans_le ht.2
  have hSub : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨(half_pos ht.1).trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hD := contDiffOn_covD_torusLift act ha (m := (⊤ : ℕ∞)) (hB.mono hSub) (hu.mono hSub) j
  refine ⟨Ioi (t / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
    ⟨half_lt_self ht.1, mem_univ _⟩, hD.mono ?_⟩
  exact fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩

private theorem curvedDiffGeneral_contDiffOn_act {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Set (ℝ × (Fin 2 → ℝ))}
    {f : ℝ × (Fin 2 → ℝ) → 𝔤} {u : ℝ × (Fin 2 → ℝ) → E}
    (hf : ContDiffOn ℝ ∞ f A) (hu : ContDiffOn ℝ ∞ u A) :
    ContDiffOn ℝ ∞ (fun z => act (f z) (u z)) A :=
  act.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf hu

private theorem curvedDiffGeneral_contDiffOn_rot (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    {A : Set (ℝ × (Fin 2 → ℝ))} {f : ℝ × (Fin 2 → ℝ) → 𝔤}
    {u : ℝ × (Fin 2 → ℝ) → OneFormVal W}
    (hf : ContDiffOn ℝ ∞ f A) (hu : ContDiffOn ℝ ∞ u A) :
    ContDiffOn ℝ ∞ (fun z => rotBlock (a (f z)) (u z)) A := by
  have hcomp (j : Fin 2) : ContDiffOn ℝ ∞ (fun z => u z j) A :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) j).contDiff.comp_contDiffOn hu
  apply (contDiffOn_piLp 2).2
  intro j
  fin_cases j
  · exact curvedDiffGeneral_contDiffOn_act a hf (hcomp 1)
  · exact (curvedDiffGeneral_contDiffOn_act a hf (hcomp 0)).neg

/-- Internal. The flux, lower-order terms, and raw forcing have smooth positive-time lifts. -/
theorem roughCurvedDifferenceForcingGeneral_smooth (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) {T : ℝ} {Bs U : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → OneFormVal W}
    (hBs : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Bs z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFluxGeneral a (U z.1) (u z.1) j (torusProj z.2)) (Ioc 0 T ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceLowerOrderGeneral S a (Bs z.1) (U z.1) (u z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceForcingGeneral S a (Bs z.1) (U z.1) (u z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  let act := oneFormAct a
  have hUj (j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s x => U s x j) (Ioc 0 T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU
  have hD (i j : Fin 2) :
      ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s =>
        covD S.bracket (Bs s) i (fun y => U s y j)) (Ioc 0 T ×ˢ univ) :=
    curvedDiffGeneral_covD_lift S.bracket hBs (hUj j) i
  have hDiv : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s =>
      backgroundCovDivergence S (Bs s) (U s)) (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => hD j j
  have hCurl : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s x =>
      covariantCurl S (Bs s) (U s) x + S.bracket (U s x 0) (U s x 1)) (Ioc 0 T ×ˢ univ) :=
    ((hD 0 1).sub (hD 1 0)).add (curvedDiffGeneral_contDiffOn_act S.bracket (hUj 0) (hUj 1))
  have hAct (j : Fin 2) := curvedDiffGeneral_contDiffOn_act act (hUj j) hu
  have hFlux (j : Fin 2) : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s =>
      roughCurvedDifferenceFluxGeneral a (U s) (u s) j) (Ioc 0 T ×ˢ univ) :=
    (hAct j).const_smul _
  have hQ : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s x =>
      ∑ j : Fin 2, act (U s x j) (act (U s x j) (u s x))) (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiffGeneral_contDiffOn_act act (hUj j) (hAct j)
  have hLo : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s =>
      roughCurvedDifferenceLowerOrderGeneral S a (Bs s) (U s) (u s)) (Ioc 0 T ×ˢ univ) :=
    (((curvedDiffGeneral_contDiffOn_act act hDiv hu).const_smul (2 : ℝ)).neg.add hQ).add
      ((curvedDiffGeneral_contDiffOn_rot a hCurl hu).const_smul (2 : ℝ))
  have hFluxDiv : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s x =>
      ∑ j : Fin 2, covD act (Bs s) j (roughCurvedDifferenceFluxGeneral a (U s) (u s) j) x)
      (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiffGeneral_covD_lift act hBs (hFlux j) j
  exact ⟨hFlux, hLo, hFluxDiv.add hLo⟩

/-- Internal. The curved generator applied to a smooth field is jointly continuous
on the positive slab. -/
theorem continuous_covLapCurv_positiveSlab (S : YMHSetting n 𝔤 V)
    (a : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) {T : ℝ} (hT : 0 < T)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal W}
    (hBs : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Bs z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    Continuous (fun p : Ioc 0 T × Torus2 => covLapCurv S a (Bs p.1) (u p.1) p.2) := by
  let act := oneFormAct a
  have hBs' := hBs.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hLap : ContDiffOn ℝ ∞ (curvedDiffGeneral_lift fun s => covLap act (Bs s) (u s))
      (Ioc 0 T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => curvedDiffGeneral_covD_lift act hBs'
      (curvedDiffGeneral_covD_lift act hBs' hu j) j
  have hF := (contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) hBs 0 1).mono
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hP := (curvedDiffGeneral_contDiffOn_rot a hF hu).const_smul (2 : ℝ)
  let gen (s : ℝ) (x : Torus2) := covLap act (Bs s) (u s) x +
    (2 : ℝ) • rotBlock (a (curvature S (Bs s) x 0 1)) (u s x)
  exact (continuous_torusLift_slab (f := gen) (hLap.add hP).continuousOn).congr fun p => by
    have hBs₁ : ContDiff ℝ 1 (Bs p.1 ∘ torusProj) :=
      (contDiff_torusLift_slice hBs' p.1.property).of_le (by simp)
    have hu₂ : ContDiff ℝ 2 (u p.1 ∘ torusProj) :=
      (contDiff_torusLift_slice hu p.1.property).of_le (by simp)
    change gen p.1 p.2 = covLapCurv S a (Bs p.1) (u p.1) p.2
    rw [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm a hBs₁ hu₂, curvAct_eq_rotBlock]

private theorem curvedDiffGeneral_continuousOn_uncurry {E : Type*} [TopologicalSpace E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (h : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) :
    ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := ↑(Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2))
  have h₁ : Continuous (fun p : X => (⟨p.1.1, p.2.1⟩ : Ioc (0 : ℝ) T)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h₂ : Continuous (fun p : X => p.1.2) := continuous_snd.comp continuous_subtype_val
  exact h.comp (h₁.prodMk h₂)

private theorem curvedDiffGeneral_hasDerivWithinAt_Ioc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f D : ℝ → E}
    (hf : ContinuousOn f (Ioc 0 T)) (hD : ContinuousOn D (Ioc 0 T))
    (h : ∀ s ∈ Ioo 0 T, HasDerivAt f (D s) s) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt f (D t) (Ioc 0 T) t := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact (h t ⟨ht.1, hlt⟩).hasDerivWithinAt
  have hNhds : 𝓝[Ioo 0 t] t = 𝓝[<] t := nhdsWithin_Ioo_eq_nhdsLT ht.1
  have hMem : Ioo (0 : ℝ) t ∈ 𝓝[Ioo 0 t] t := self_mem_nhdsWithin
  have hWithin := (hf t ht).mono Ioo_subset_Ioc_self
  have hLim := (hD t ht).mono Ioo_subset_Ioc_self
  have hDeriv : D =ᶠ[𝓝[Ioo 0 t] t] deriv f := by
    filter_upwards [hMem] with s hs
    exact (h s hs).deriv.symm
  have hLim' := hLim.congr' hDeriv
  rw [hNhds] at hLim'
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) hWithin
    (hNhds ▸ hMem) hLim').mono fun _ hs => hs.2

section Representation

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

local notation "R" => S.withRepresentation ρW hρW dρW hExp
local notation "R₂" => componentSetting R

/-- Internal. The pullback difference solves the forced reference equation at interior times. -/
theorem roughCurvedDifferenceGeneral_classical
    {κ C₀ T K C : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    {v w : ℝ → Torus2 → OneFormVal W} {u₀ : TestDual (OneFormVal 𝔤)}
    {v₀ w₀ : TestDual (OneFormVal W)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w) :
    let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
    IsClassicalSolOn
      (fun t z x => covLapCurv R (higgsAct R) (Bs t) z x +
        roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs t) (U t) (pull t) x)
      (Ioc 0 T) (pull - v) := by
  let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
  obtain ⟨_, _, _, hg, hODE, ⟨_, _, _, _, hB⟩, hU, hAction, _⟩ := hA
  have hp := (R₂).contDiffOn_ρ_gaugeInv_apply_lift (g := g) hg hw.1.1
  refine ⟨hp.sub hv.1.1, ?_⟩
  intro t ht x
  have ht' := interior_subset ht
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.2.1.1 ht').of_le (by simp)
  have hBs₁ : ContDiff ℝ 1 (Bs t ∘ torusProj) :=
    (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht')).of_le (by simp)
  have hU₁ : ContDiff ℝ 1 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice hU ht').of_le (by simp)
  have hw₂ : ContDiff ℝ 2 (w t ∘ torusProj) :=
    (contDiff_torusLift_slice hw.1.1 ht').of_le (by simp)
  have hv₂ : ContDiff ℝ 2 (v t ∘ torusProj) :=
    (contDiff_torusLift_slice hv.1.1 ht').of_le (by simp)
  have hp₂ : ContDiff ℝ 2 (pull t ∘ torusProj) :=
    (contDiff_torusLift_slice hp ht').of_le (by simp)
  have hd := hasDerivAt_componentSetting_gaugeInv_covLapCurv R
    (mem_interior_iff_mem_nhds.mp ht) (hAction t ht') hB₁ (hBs₁.add hU₁)
    hw₂ x (hODE t ht' x) (hw.1.2 t ht x)
  dsimp only at hd
  simp only [sub_self, map_zero, add_zero] at hd
  exact (hd.sub (hv.1.2 t ht x)).congr_deriv
    (curvedDiffGeneral_generator_sub S (higgsAct R) (R).ρStar_act hBs₁ hU₁ hp₂ hv₂ x)

/-- Internal. The pointwise difference equation holds with the within-slab time derivative. -/
theorem roughCurvedDifferenceGeneral_hasDerivWithinAt
    {κ C₀ T K C : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    {v w : ℝ → Torus2 → OneFormVal W} {u₀ : TestDual (OneFormVal 𝔤)}
    {v₀ w₀ : TestDual (OneFormVal W)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let pull := fun s y => (R₂).ρ (g s y)⁻¹ (w s y)
    let ψ := pull - v
    HasDerivWithinAt (fun s => ψ s x) (covLapCurv R (higgsAct R) (Bs t) (ψ t) x +
      roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs t) (U t) (pull t) x) (Ioc 0 T) t := by
  let pull := fun s y => (R₂).ρ (g s y)⁻¹ (w s y)
  let ψ := pull - v
  let F := fun s => roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs s) (U s) (pull s)
  let P := fun s => covLapCurv R (higgsAct R) (Bs s) (ψ s)
  have hEq := roughCurvedDifferenceGeneral_classical S ρW hρW dρW hExp hA hBs hv hw
  obtain ⟨_, _, _, hg, _, _, hU, _⟩ := hA
  have hPull := (R₂).contDiffOn_ρ_gaugeInv_apply_lift (g := g) hg hw.1.1
  have hFs := (roughCurvedDifferenceForcingGeneral_smooth S (higgsAct R) (u := pull)
    (hBs.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hU hPull).2.2
  have hF := continuous_torusLift_slab (f := F) hFs.continuousOn
  have hP := continuous_covLapCurv_positiveSlab R (higgsAct R)
    (ht.1.trans_le ht.2) hBs.1 (u := ψ) hEq.1
  have hψ := continuous_torusLift_slab (f := ψ) hEq.1.continuousOn
  have hAtX {f : ℝ → Torus2 → OneFormVal W}
      (hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) :
      ContinuousOn (fun s => f s x) (Ioc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.comp (continuous_id.prodMk continuous_const))
  exact curvedDiffGeneral_hasDerivWithinAt_Ioc (hAtX hψ) ((hAtX hP).add (hAtX hF))
    (fun s hs => hEq.2 s (by simpa only [interior_Ioc] using hs) x) ht

/-- Internal. The split forcing has the joint regularity needed for curved kernel estimates. -/
theorem roughCurvedDifferenceGeneral_forcingRegularity
    {κ C₀ T K C : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    {w : ℝ → Torus2 → OneFormVal W} {u₀ : TestDual (OneFormVal 𝔤)}
    {w₀ : TestDual (OneFormVal W)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w) :
    let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
    (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFluxGeneral (higgsAct R) (U z.1) (pull z.1) j (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) ∧
    ContinuousOn (Function.uncurry (fun s =>
      roughCurvedDifferenceLowerOrderGeneral S (higgsAct R) (Bs s) (U s) (pull s)))
      (Ioc 0 T ×ˢ univ) := by
  obtain ⟨_, _, _, hg, _, _, hU, _⟩ := hA
  have hp := (R₂).contDiffOn_ρ_gaugeInv_apply_lift (g := g) hg hw.1.1
  let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
  obtain ⟨hFlux, hLo, _⟩ := roughCurvedDifferenceForcingGeneral_smooth S (higgsAct R) (u := pull)
    (hBs.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hU hp
  let f (s : ℝ) := roughCurvedDifferenceLowerOrderGeneral S (higgsAct R) (Bs s) (U s)
    (pull s)
  exact ⟨hFlux, curvedDiffGeneral_continuousOn_uncurry (f := f)
    (continuous_torusLift_slab (f := f) hLo.continuousOn)⟩

end Representation

end YangMillsGlobal.Proofs
