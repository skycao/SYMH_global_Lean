/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import YangMillsGlobal.Deterministic.SystemShortTime
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundMild
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedSecondJetTrace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The scalar large Higgs equation

The flat first-jet formulation and short-time construction for the prescribed connection
correction in `Yang-Mills_Global.tex`, L6745–6749.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "D" => (Fin 2 → ℝ)

noncomputable local instance largeHiggsDirectionGroup : NormedAddCommGroup (D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance largeHiggsDirectionSpace : NormedSpace ℝ (D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance largeHiggsDerivativeGroup :
    NormedAddCommGroup C(Torus2, D →L[ℝ] V) := inferInstance

noncomputable local instance largeHiggsDerivativeSpace :
    NormedSpace ℝ C(Torus2, D →L[ℝ] V) := inferInstance

local instance largeHiggsDerivativeNormSMul : NormSMulClass ℝ C(Torus2, D →L[ℝ] V) :=
  @NormedSpace.toNormSMulClass ℝ _ _ _ largeHiggsDerivativeSpace

noncomputable local instance largeHiggsJetSpace :
    NormedSpace ℝ (C(Torus2, V) × C(Torus2, D →L[ℝ] V)) := inferInstance

noncomputable local instance largeHiggsValueSpace : NormedSpace ℝ C(Torus2, V) := inferInstance

private abbrev LargeHiggsCoefficients (𝔤 V : Type*) [NormedAddCommGroup 𝔤]
    [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × OneFormVal 𝔤 × 𝔤 × V × (Fin 2 → V) × ℝ

-- The regularity theorem needs the parameter and solution types in the same universe.
private abbrev LargeHiggsActionCoefficients (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (Fin 2 → V →L[ℝ] V) × (Fin 2 → V →L[ℝ] V) × (V →L[ℝ] V) × V × (Fin 2 → V) × ℝ

private def largeHiggsActionCoefficients (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (a : LargeHiggsCoefficients 𝔤 V) : LargeHiggsActionCoefficients V :=
  (fun j => act (a.1 j), fun j => act (a.2.1 j), act a.2.2.1, a.2.2.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_largeHiggsActionCoefficients (act : 𝔤 →L[ℝ] V →L[ℝ] V) :
    ContDiff ℝ ∞ (largeHiggsActionCoefficients act) := by
  have h (j : Fin 2) : ContDiff ℝ ∞ (fun A : OneFormVal 𝔤 => act (A j)) :=
    act.contDiff.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff
  refine (contDiff_pi.mpr fun j => (h j).comp contDiff_fst).prodMk ?_
  refine (contDiff_pi.mpr fun j => (h j).comp (contDiff_fst.comp contDiff_snd)).prodMk ?_
  exact (act.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

private noncomputable def largeHiggsActionPolynomial (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (z : LargeHiggsActionCoefficients V × (V × (D →L[ℝ] V))) : V :=
  let (B, C, divB, L, DL, w) := z.1
  let (u, du) := z.2
  let H := L + u
  (∑ j : Fin 2, (2 : ℝ) • (B j (du (Pi.single j 1)) + C j (du (Pi.single j 1)) + C j (DL j))) +
    w • (divB u + (∑ j : Fin 2, (B j (B j u) + (2 : ℝ) • C j (B j u) + C j (C j H))) -
      metric H H • H)

omit [FiniteDimensional ℝ V] in
private theorem contDiff_largeHiggsActionPolynomial (metric : V →L[ℝ] V →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (largeHiggsActionPolynomial metric) := by
  unfold largeHiggsActionPolynomial
  dsimp only
  exact (ContDiff.sum fun j _ => by fun_prop).add (by fun_prop)

private noncomputable def largeHiggsPolynomial (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (z : LargeHiggsCoefficients 𝔤 V × (V × (D →L[ℝ] V))) : V :=
  largeHiggsActionPolynomial metric (largeHiggsActionCoefficients act z.1, z.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_largeHiggsPolynomial (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (metric : V →L[ℝ] V →L[ℝ] ℝ) : ContDiff ℝ ∞ (largeHiggsPolynomial act metric) :=
  (contDiff_largeHiggsActionPolynomial metric).comp
    (((contDiff_largeHiggsActionCoefficients act).comp contDiff_fst).prodMk contDiff_snd)

private noncomputable def largeHiggsCoefficients (S : YMHSetting n 𝔤 V)
    (p s w : ℝ) (B C : Torus2 → OneFormVal 𝔤) (L : Torus2 → V) (x : Torus2) :
    LargeHiggsCoefficients 𝔤 V :=
  (p • B x, p • C x, (p * p) • divFlat B x, p • L x,
    fun j => (p * s) • covD (higgsAct S) B j L x, w)

private theorem largeHiggsPolynomial_scale (S : YMHSetting n 𝔤 V)
    (p s w : ℝ) (hw : w * p = s) (B C : Torus2 → OneFormVal 𝔤)
    (L : Torus2 → V) (x : Torus2) (u : V) (du : D →L[ℝ] V) :
    largeHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (largeHiggsCoefficients S p s w B C L x, p • u, (p * s) • du) =
      (p * (p * s)) • largeHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (largeHiggsCoefficients S 1 1 1 B C L x, u, du) := by
  subst s
  simp only [largeHiggsPolynomial, largeHiggsActionPolynomial, largeHiggsActionCoefficients,
    largeHiggsCoefficients, PiLp.smul_apply,
    map_smul, one_mul, one_smul, smul_apply, ← smul_add, smul_smul, Fin.sum_univ_two, smul_sub]
  simp only [smul_add, smul_smul]
  module

private theorem largeHiggsPolynomial_eq_flatForce (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} {L : Torus2 → V}
    (hL : ContDiff ℝ 1 (L ∘ torusProj)) (J : torusC1Submodule V) (x : Torus2) :
    largeHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (largeHiggsCoefficients S 1 1 1 B C L x, J.1.1 x, J.1.2 x) =
      shortTimeHiggsFlatForce S B C J.1.1 (L + J.1.1) x := by
  have hj (j : Fin 2) : J.1.2 x (Pi.single j 1) = torusPartial j J.1.1 x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    rw [torusPartial_torusProj (J.2 y).differentiableAt, (J.2 y).fderiv]
  have hDL (j : Fin 2) : covD (higgsAct S) B j (L + J.1.1) x =
      covD (higgsAct S) B j L x + torusPartial j J.1.1 x + S.ρStar (B x j) (J.1.1 x) := by
    have h := covD_add_of_differentiable (higgsAct S) B (hL.differentiable one_ne_zero)
      (fun y => (J.2 y).differentiableAt) j x
    change covD (higgsAct S) B j (L + J.1.1) x = covD (higgsAct S) B j L x +
      (torusPartial j J.1.1 x + S.ρStar (B x j) (J.1.1 x)) at h
    rw [← add_assoc] at h
    exact h
  simp only [largeHiggsPolynomial, largeHiggsActionPolynomial, largeHiggsActionCoefficients,
    largeHiggsCoefficients, one_mul, one_smul, hj,
    shortTimeHiggsFlatForce, covLapFirstOrder, covLapZerothOrder,
    deterministicHiggsForce_eq_perturbation_sub_cube, deterministicHiggsPerturbation, hDL,
    higgsCube, divFlat, Fin.sum_univ_two, Pi.add_apply, add_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [show innerSL ℝ (L x + J.1.1 x) (L x + J.1.1 x) = ‖L x + J.1.1 x‖ ^ 2 from
    real_inner_self_eq_norm_sq _]
  simp only [map_add, add_apply, smul_add, two_smul]
  abel

private abbrev LargeHiggsPathJets (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  TorusJetFields V × TorusJetFields V

private theorem exists_largeHiggs_forceBounds {K : ℝ}
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) :
    ∃ M Q : ℝ, 0 ≤ M ∧ 0 ≤ Q ∧
      (∀ (a : LargeHiggsCoefficients 𝔤 V) (z : V × (D →L[ℝ] V)),
        ‖a‖ ≤ K → ‖z‖ ≤ K → ‖largeHiggsPolynomial act (innerSL ℝ) (a, z)‖ ≤ M) ∧
      ∀ (a : LargeHiggsCoefficients 𝔤 V) (z w : V × (D →L[ℝ] V)),
        ‖a‖ ≤ K → ‖z‖ ≤ K → ‖w‖ ≤ K →
        ‖largeHiggsPolynomial act (innerSL ℝ) (a, z) -
          largeHiggsPolynomial act (innerSL ℝ) (a, w)‖ ≤ Q * ‖z - w‖ := by
  let Ψ := largeHiggsPolynomial act (innerSL ℝ)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_largeHiggsPolynomial _ _
  let ball := Metric.closedBall (0 : LargeHiggsCoefficients 𝔤 V × (V × (D →L[ℝ] V))) K
  have hball : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hball.exists_bound_of_continuousOn hΨ.continuous.continuousOn
  obtain ⟨Q, hQ⟩ := hΨ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) hball
  have hmem (a : LargeHiggsCoefficients 𝔤 V) (z : V × (D →L[ℝ] V))
      (ha : ‖a‖ ≤ K) (hz : ‖z‖ ≤ K) : (a, z) ∈ ball := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ha hz
  refine ⟨max 0 M, Q, le_max_left _ _, Q.2, fun a z ha hz =>
    (hM _ (hmem a z ha hz)).trans (le_max_right _ _), ?_⟩
  intro a z w ha hz hw
  have h := hQ.dist_le_mul _ (hmem a z ha hz) _ (hmem a w ha hw)
  rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk] at h
  change ‖Ψ (a, z) - Ψ (a, w)‖ ≤ (Q : ℝ) * max ‖a - a‖ ‖z - w‖ at h
  simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg (z - w))] using h

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem continuous_largeHiggs_weightedForce {T β : ℝ}
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) (bg : ℝ → Torus2 → LargeHiggsCoefficients 𝔤 V)
    (hbg : Continuous (fun q : Ioc (0 : ℝ) T × Torus2 => bg q.1 q.2)) :
    Continuous (fun q : (Ioc (0 : ℝ) T × LargeHiggsPathJets V) × Torus2 =>
      (q.1.1 : ℝ) ^ (-β) • largeHiggsPolynomial act (innerSL ℝ)
        (bg q.1.1 q.2, q.1.2.2.1 q.2, q.1.2.2.2 q.2)) := by
  let X := (Ioc (0 : ℝ) T × LargeHiggsPathJets V) × Torus2
  have ht : Continuous (fun q : X => (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hcoeff : Continuous (fun q : X => bg q.1.1 q.2) :=
    hbg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hleft : Continuous (fun q : X => q.1.2.2.1 q.2) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).eval
      continuous_snd
  have hright : Continuous (fun q : X => q.1.2.2.2 q.2) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).eval
      continuous_snd
  have hΨ := (contDiff_largeHiggsPolynomial act (innerSL ℝ)).continuous
  exact (ht.rpow_const (fun q => Or.inl q.1.1.2.1.ne')).smul
    (hΨ.comp (hcoeff.prodMk (hleft.prodMk hright)))

private theorem exists_largeHiggs_unweightedForceMap {T β K : ℝ} (hK : 1 ≤ K)
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) (bg : ℝ → Torus2 → LargeHiggsCoefficients 𝔤 V)
    (hbg : Continuous (fun q : Ioc (0 : ℝ) T × Torus2 => bg q.1 q.2))
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x, ‖bg t x‖ ≤ K) :
    ∃ A : ℝ × LargeHiggsPathJets V → C(Torus2, V) × C(Torus2, V),
      ∃ M Q : ℝ, 0 ≤ M ∧ 0 ≤ Q ∧ ContinuousOn A (Ioc 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β)) ∧
        (∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
          ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖) ∧
        ∀ t ∈ Ioc 0 T, ∀ z x, (A (t, z)).2 x = t ^ (-β) •
          largeHiggsPolynomial act (innerSL ℝ) (bg t x, z.2.1 x, z.2.2 x) := by
  let I := Ioc (0 : ℝ) T
  let Z := LargeHiggsPathJets V
  let X := V × (D →L[ℝ] V)
  let P := LargeHiggsCoefficients 𝔤 V
  let Ψ : P × X → V := largeHiggsPolynomial act (innerSL ℝ)
  obtain ⟨M, Q, hM, hQ, hval, hlip⟩ := exists_largeHiggs_forceBounds (K := K) act
  let ev (z : Z) (x : Torus2) : X := (z.2.1 x, z.2.2 x)
  have hev (z : Z) (x : Torus2) : ‖ev z x‖ ≤ ‖z‖ :=
    (max_le_max (z.2.1.norm_coe_le_norm x) (z.2.2.norm_coe_le_norm x)).trans (le_max_right _ _)
  let φ (q : (I × Z) × Torus2) := (q.1.1 : ℝ) ^ (-β) • Ψ (bg q.1.1 q.2, ev q.1.2 q.2)
  have hφ : Continuous φ := continuous_largeHiggs_weightedForce act bg hbg
  let F : C(I × Z, C(Torus2, V)) := (⟨φ, hφ⟩ : C((I × Z) × Torus2, V)).curry
  let A (q : ℝ × Z) : C(Torus2, V) × C(Torus2, V) :=
    if ht : q.1 ∈ I then (0, F (⟨q.1, ht⟩, q.2)) else 0
  have hA : ContinuousOn A (Ioc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i (q : ↑(Ioc (0 : ℝ) T ×ˢ (univ : Set Z))) : I × Z := (⟨q.1.1, q.2.1⟩, q.1.2)
    have hi : Continuous i := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      |>.prodMk (continuous_snd.comp continuous_subtype_val)
    have h := (continuous_const (y := (0 : C(Torus2, V)))).prodMk (F.continuous.comp hi)
    apply h.congr
    intro q
    change (0, F (i q)) = A q.1
    unfold A
    rw [dite_eq_left q.2.1]
  have hAn (t : ℝ) (ht : t ∈ I) (z : Z) (hz : ‖z‖ ≤ 1) : ‖A (t, z)‖ ≤ M * t ^ (-β) := by
    let q : I := ⟨t, ht⟩
    rw [show A (t, z) = (0, F (q, z)) from dite_eq_left ht, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)]
    refine (ContinuousMap.norm_le _ (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))).2 fun x => ?_
    change ‖t ^ (-β) • Ψ (bg t x, ev z x)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hval _ _ (hbound t ht x) ((hev z x).trans (hz.trans hK)))
      (Real.rpow_nonneg ht.1.le _)
  have hAl (t : ℝ) (ht : t ∈ I) (z w : Z) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖ := by
    let q : I := ⟨t, ht⟩
    rw [show A (t, z) = (0, F (q, z)) from dite_eq_left ht,
      show A (t, w) = (0, F (q, w)) from dite_eq_left ht,
      Prod.mk_sub_mk, Prod.norm_def, sub_zero, norm_zero, max_eq_right (norm_nonneg _)]
    change ‖F (q, z) - F (q, w)‖ ≤ _
    refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hQ
      (Real.rpow_nonneg ht.1.le (-β))) (norm_nonneg (z - w)))).2 fun x => ?_
    have h := hlip _ _ _ (hbound t ht x) ((hev z x).trans (hz.trans hK))
      ((hev w x).trans (hw.trans hK))
    change ‖t ^ (-β) • Ψ (bg t x, ev z x) - t ^ (-β) • Ψ (bg t x, ev w x)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      mul_comm Q (t ^ (-β)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (hev (z - w) x) hQ)) (Real.rpow_nonneg ht.1.le _)
  refine ⟨A, M, Q, hM, hQ, hA, hAn, hAl, fun t ht z x => ?_⟩
  change (A (t, z)).2 x = _
  rw [show A (t, z) = (0, F (⟨t, ht⟩, z)) from dite_eq_left ht]
  rfl

private theorem exists_largeHiggs_boundedForce {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T β b M Q : ℝ} (hT₁ : T ≤ 1) (hβ : β < b) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (A : ℝ × P → E × E) (hA : ContinuousOn A (Ioc 0 T ×ˢ univ))
    (hAn : ∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β))
    (hAl : ∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖) :
    ∃ N : C(Icc 0 T × P, E × E),
      (∀ t z, ‖z‖ ≤ 1 → ‖N (t, z)‖ ≤ M) ∧
      (∀ t z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖N (t, z) - N (t, w)‖ ≤ Q * ‖z - w‖) ∧
      ∀ (t : Icc 0 T) z, 0 < (t : ℝ) → ‖z‖ ≤ 1 → N (t, z) = (t : ℝ) ^ b • A (t, z) := by
  obtain ⟨N, _, hN, hNb, hNl⟩ := exists_shortTime_weightedForce hβ hM hQ A hA hAn hAl
  have hpow (t : Icc 0 T) : (t : ℝ) ^ (b - β) ≤ 1 :=
    Real.rpow_le_one t.2.1 (t.2.2.trans hT₁) (sub_nonneg.mpr hβ.le)
  refine ⟨N, ?_, ?_, hN⟩
  · intro t z _
    exact (hNb t z).trans (mul_le_of_le_one_right hM (hpow t))
  · intro t z w hz hw
    exact (hNl t z w hz hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hQ (hpow t)) (norm_nonneg _))

private theorem exists_largeHiggs_mildCorrection {T β b γ M Q : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hβ : β < b) (hb : b < 1) (hγ : 0 ≤ γ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (A : ℝ × LargeHiggsPathJets V → C(Torus2, V) × C(Torus2, V))
    (hA : ContinuousOn A (Ioc 0 T ×ˢ univ))
    (hAn : ∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β))
    (hAl : ∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖) :
    ∃ U : Ioc 0 T, ∃ f : C(Icc 0 (U : ℝ), C(Torus2, V)),
      ∀ t ∈ Ioc 0 (U : ℝ), ∃ z : LargeHiggsPathJets V,
        ‖z‖ ≤ 1 ∧ z.2 = roughJetWeight γ t (roughFlatJetDuhamel U.2.1.le b f t) ∧
          roughHeatUnweight U.2.1.le b f t = (A (t, z)).2 := by
  have hN' := exists_largeHiggs_boundedForce
    (P := LargeHiggsPathJets V) (E := C(Torus2, V)) hT₁ hβ hM hQ A
  obtain ⟨N, hNb, hNl, hN⟩ := hN' hA hAn hAl
  obtain ⟨U, g, f, hfix⟩ := exists_shortTime_weightedFlatJet_pair hT hT₁ hb hγ N hM hQ hNb hNl
  refine ⟨U, f, fun t ht => ?_⟩
  let q : Icc 0 (U : ℝ) := ⟨t, Ioc_subset_Icc_self ht⟩
  let p : Icc 0 T := ⟨t, ht.1.le, ht.2.trans U.2.2⟩
  let z := (roughJetWeight 0 t (roughFlatJetDuhamel U.2.1.le b g t),
    roughJetWeight γ t (roughFlatJetDuhamel U.2.1.le b f t))
  obtain ⟨hz, he⟩ := hfix q
  refine ⟨z, hz, rfl, ?_⟩
  have he' : f q = (t ^ b) • (A (t, z)).2 := congrArg Prod.snd (he.trans (hN p z ht.1 hz))
  rw [roughHeatUnweight, IccExtend_of_mem U.2.1.le f q.2, he', smul_smul,
    ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, one_smul]

private theorem contDiffOn_largeHiggsCoefficients (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {L : ℝ → Torus2 → V} {p s w : ℝ → ℝ}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Ioc 0 T)) (hs : ContDiffOn ℝ ∞ s (Ioc 0 T))
    (hw : ContDiffOn ℝ ∞ w (Ioc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D =>
      largeHiggsCoefficients S (p z.1) (s z.1) (w z.1) (B z.1) (C z.1) (L z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  let J := Ioc (0 : ℝ) T ×ˢ (univ : Set D)
  have hsub (z : ℝ × D) (hz : z ∈ J) : Icc (z.1 / 2) T ×ˢ (univ : Set D) ⊆ J :=
    prod_mono (fun _ h => ⟨(half_pos hz.1.1).trans_le h.1, h.2⟩) Subset.rfl
  have hslab (z : ℝ × D) (hz : z ∈ J) : Icc (z.1 / 2) T ×ˢ (univ : Set D) ∈ 𝓝[J] z := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (half_lt_self hz.1.1))), self_mem_nhdsWithin] with q hq hq'
    exact ⟨⟨hq, hq'.1.2⟩, mem_univ _⟩
  have hdiv : ContDiffOn ℝ ∞ (fun z : ℝ × D => divFlat (B z.1) (torusProj z.2)) J := by
    unfold divFlat
    refine ContDiffOn.sum fun j _ z hz => ?_
    have h' : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2) j) J :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB
    have h := contDiffOn_torusPartial_lift (f := fun t x => B t x j)
      ((half_lt_self hz.1.1).trans_le hz.1.2) (m := (⊤ : ℕ∞))
      (by simpa only [ENat.coe_top_add_one] using h'.mono (hsub z hz)) j
    exact (h z ⟨⟨half_le_self hz.1.1.le, hz.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin (hslab z hz)
  have hDL (j : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × D => covD (higgsAct S) (B z.1) j (L z.1) (torusProj z.2)) J := by
    intro z hz
    have h := contDiffOn_covD_torusLift (higgsAct S) ((half_lt_self hz.1.1).trans_le hz.1.2)
      (m := (⊤ : ℕ∞)) (hB.mono (hsub z hz))
      (by simpa only [ENat.coe_top_add_one] using hL.mono (hsub z hz)) j
    exact (h z ⟨⟨half_le_self hz.1.1.le, hz.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin (hslab z hz)
  have hp' := hp.comp contDiff_fst.contDiffOn (fun _ hz => hz.1 : MapsTo Prod.fst J (Ioc 0 T))
  have hs' := hs.comp contDiff_fst.contDiffOn (fun _ hz => hz.1 : MapsTo Prod.fst J (Ioc 0 T))
  have hw' := hw.comp contDiff_fst.contDiffOn (fun _ hz => hz.1 : MapsTo Prod.fst J (Ioc 0 T))
  exact (hp'.smul hB).prodMk ((hp'.smul hC).prodMk (((hp'.mul hp').smul hdiv).prodMk
    ((hp'.smul hL).prodMk ((contDiffOn_pi.mpr fun j => (hp'.mul hs').smul (hDL j)).prodMk hw'))))

private theorem exists_largeHiggs_weightedCoefficients_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {L : ℝ → Torus2 → V} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖largeHiggsCoefficients S (t ^ (κ / 2)) (t ^ (1 / 2 : ℝ)) (t ^ ((1 - κ) / 2))
        (B t) (C t) (L t) x‖ ≤ K := by
  obtain ⟨M, hM₀, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let NC := (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal
  let NL := (deterministicContinuityNorm (higgsAct S) B T κ L).toReal
  have hNC : 0 ≤ NC := ENNReal.toReal_nonneg
  have hNL : 0 ≤ NL := ENNReal.toReal_nonneg
  let K := 1 + M + NC + NL
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, fun t ht x => ?_⟩
  have hBs := hB.1.2.1.1
  have hCv : ‖C t x‖ ≤ NC := by
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
      shortTime_weightedForceJet_le_of_continuityNorm _ hT hBs hC hM t ht x 0
  have hLv : t ^ (κ / 2) * ‖L t x‖ ≤ NL := by
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
      shortTime_weightedForceJet_le_of_continuityNorm _ hT hBs hL hLfin t ht x 0
  have hLd (j : Fin 2) : t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (L t) x‖ ≤ NL := by
    have h := shortTime_weightedForceJet_le_of_continuityNorm _ hT hBs hL hLfin t ht x 1
    have he : deterministicForceJetSize (higgsAct S) (B t) (L t) x 1 =
        ‖covD (higgsAct S) (B t) 0 (L t) x‖ + ‖covD (higgsAct S) (B t) 1 (L t) x‖ := by
      simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
    simp only [Fin.val_one, Nat.cast_one, he] at h
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)).trans h
    fin_cases j
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hp (a : ℝ) : 0 ≤ t ^ a := Real.rpow_nonneg ht.1.le _
  obtain ⟨hBt, hD, _⟩ := hBg t ht x
  simp only [largeHiggsCoefficients, Prod.norm_def, max_le_iff, norm_smul, Real.norm_of_nonneg
    (hp _), Real.norm_of_nonneg (mul_nonneg (hp _) (hp _))]
  refine ⟨hBt.trans ?_, ?_, ?_, hLv.trans ?_, ?_, ?_⟩
  · dsimp [K]; linarith
  · exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le
      (ht.2.trans hT₁) (by linarith))).trans hCv).trans (by dsimp [K]; linarith)
  · rw [← Real.rpow_add ht.1, show κ / 2 + κ / 2 = κ by ring]
    exact hD.trans (by dsimp [K]; linarith)
  · dsimp [K]; linarith
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hK)).2 fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hp _) (hp _)), ← Real.rpow_add ht.1,
      show κ / 2 + 1 / 2 = (1 + κ) / 2 by ring]
    exact (hLd j).trans (by dsimp [K]; linarith)
  · exact (Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by linarith)).trans hK

private theorem exists_largeHiggs_flatCorrection (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {L : ℝ → Torus2 → V} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤) :
    ∃ b < 1, ∃ U : Ioc 0 T, ∃ f : C(Icc 0 (U : ℝ), C(Torus2, V)),
      let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel U.2.1.le b f t).1.1
      IsClassicalSolOn (fun t v x =>
        flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x)
        (Ioc 0 (U : ℝ)) R ∧
      ∀ t ∈ Ioc 0 (U : ℝ), ‖roughJetWeight (κ / 2) t (roughFlatJetDuhamel U.2.1.le b f t)‖ ≤ 1 := by
  let β := 1 / 2 + κ
  let b := (1 + β) / 2
  have hβ : β < b := by dsimp [b, β]; linarith
  have hb : b < 1 := by dsimp [b, β]; linarith
  let p (t : ℝ) := t ^ (κ / 2)
  let s (t : ℝ) := t ^ (1 / 2 : ℝ)
  let w (t : ℝ) := t ^ ((1 - κ) / 2)
  let bg (t : ℝ) (x : Torus2) := largeHiggsCoefficients S (p t) (s t) (w t) (B t) (C t) (L t) x
  let raw (t : ℝ) := largeHiggsCoefficients S 1 1 1 (B t) (C t) (L t)
  let Ψ := largeHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
  have hBs := hB.1.2.1.1
  have hpow (a : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ a) (Ioc 0 T) :=
    fun _ ht => (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
  have hbg := contDiffOn_largeHiggsCoefficients S hBs hC hL (hpow (κ / 2)) (hpow (1 / 2))
    (hpow ((1 - κ) / 2))
  obtain ⟨K, hK, hKd⟩ := exists_largeHiggs_weightedCoefficients_bound S hκ hκ' hT hT₁ hB hC hM hL
    hLfin
  obtain ⟨A, M, Q, hM₀, hQ₀, hA, hAn, hAl, hAp⟩ := exists_largeHiggs_unweightedForceMap (β := β) hK
    S.ρStar.toContinuousLinearMap bg (continuous_torusLift_slab (f := bg) hbg.continuousOn) hKd
  obtain ⟨U, f, hFix⟩ := exists_largeHiggs_mildCorrection hT hT₁ hβ hb
    (by linarith : 0 ≤ κ / 2) hM₀ hQ₀ A hA hAn hAl
  let J (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
  have hSub : Ioc 0 (U : ℝ) ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right U.2.2) Subset.rfl
  have hraw := (contDiffOn_largeHiggsCoefficients S hBs hC hL
    (p := fun _ => 1) (s := fun _ => 1) (w := fun _ => 1)
    contDiffOn_const contDiffOn_const contDiffOn_const).mono hSub
  have hForce (t : ℝ) (ht : t ∈ Ioc 0 (U : ℝ)) (x : Torus2) :
      roughHeatUnweight U.2.1.le b f t x = Ψ (raw t x, (J t).1.1 x, (J t).1.2 x) := by
    have hs : w t * p t = s t := by
      dsimp only [w, p, s]
      rw [← Real.rpow_add ht.1, show (1 - κ) / 2 + κ / 2 = 1 / 2 by ring]
    have hps : t ^ (κ / 2 + 1 / 2) = p t * s t := Real.rpow_add ht.1 _ _
    have hβt : p t * (p t * s t) = t ^ β := by
      dsimp only [p, s]
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      congr 1
      dsimp [β]
      ring
    obtain ⟨z, _, hz, heq⟩ := hFix t ht
    rw [heq, hAp t (Ioc_subset_Ioc_right U.2.2 ht) z x, hz]
    change t ^ (-β) • Ψ (bg t x, (roughJetWeight (κ / 2) t (J t)).1 x,
      (roughJetWeight (κ / 2) t (J t)).2 x) = _
    simp only [roughJetWeight, ContinuousMap.smul_apply, hps]
    have hScale : Ψ (bg t x, p t • (J t).1.1 x, (p t * s t) • (J t).1.2 x) =
        (p t * (p t * s t)) • Ψ (raw t x, (J t).1.1 x, (J t).1.2 x) :=
      largeHiggsPolynomial_scale S _ _ _ hs _ _ _ _ _ _
    rw [hScale, hβt, smul_smul, ← Real.rpow_add ht.1,
      neg_add_cancel, Real.rpow_zero, one_smul]
  let coeff (t : ℝ) (x : Torus2) := largeHiggsActionCoefficients S.ρStar.toContinuousLinearMap
    (raw t x)
  have hJ := isClassicalSolOn_shortTime_of_roughFlatJetDuhamel U.2.1 (U.2.2.trans hT₁) hb
    (largeHiggsActionPolynomial (innerSL ℝ)) (contDiff_largeHiggsActionPolynomial _) coeff
    ((contDiff_largeHiggsActionCoefficients _).comp_contDiffOn hraw) f hForce
  refine ⟨b, hb, U, f, ⟨hJ.1, ?_⟩, ?_⟩
  · intro t ht x
    refine (hJ.2 t ht x).congr_deriv (congrArg (flatLap (J t).1.1 x + ·) ?_)
    exact largeHiggsPolynomial_eq_flatForce S
      (contDiff_torusLift_slice (hL.of_le (by simp))
        (Ioc_subset_Ioc_right U.2.2 (interior_subset ht))) (J t) x
  · intro t ht
    obtain ⟨z, hz, heq, _⟩ := hFix t ht
    rw [← heq]
    exact (le_max_right _ _).trans hz

private theorem largeHiggs_lpTrace_add_correction {r U b : ℝ} (hr : 1 ≤ r) (hU : 0 < U)
    (hU₁ : U ≤ 1) (hb : b < 1) (f : C(Icc 0 U, C(Torus2, V)))
    {L : ℝ → Torus2 → V} {h₀ : Torus2 → V} (hL : HasLpInitialTrace r U L h₀) :
    HasLpInitialTrace r U (fun t x => L t x + (roughFlatJetDuhamel hU.le b f t).1.1 x) h₀ := by
  obtain ⟨P, hP₀, hP⟩ := exists_roughFlatDuhamel_valuePath hU.le hU₁ hb f
  let g := IccExtend hU.le P
  have hg : Continuous g := P.continuous.Icc_extend'
  have hg₀ : g 0 = 0 := (IccExtend_left hU.le P).trans hP₀
  let p := ENNReal.ofReal r
  let m := volume (univ : Set Torus2) ^ p.toReal⁻¹
  have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (measure_ne_top _ _)
  have hLim : Tendsto (fun t => m * ENNReal.ofReal ‖g t‖) (𝓝[Ioc 0 U] (0 : ℝ)) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg.norm.tendsto 0)
    rw [hg₀, norm_zero, ENNReal.ofReal_zero] at h
    simpa only [mul_zero, Function.comp_apply] using
      (ENNReal.Tendsto.const_mul h (Or.inr hm)).mono_left nhdsWithin_le_nhds
  have hSum : Tendsto (fun t => eLpNorm (L t - h₀) p volume + m * ENNReal.ofReal ‖g t‖)
      (𝓝[Ioc 0 U] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using hL.2.add hLim
  refine ⟨hL.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : g t = (roughFlatJetDuhamel hU.le b f t).1.1 :=
    (IccExtend_of_mem hU.le P (Ioc_subset_Icc_self ht)).trans (hP ⟨t, Ioc_subset_Icc_self ht⟩)
  have hAdd : (fun x => L t x + (roughFlatJetDuhamel hU.le b f t).1.1 x) - h₀ =
      (L t - h₀) + (g t : Torus2 → V) := by
    rw [he]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [hAdd]
  refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hr)).trans
    (add_le_add_right ?_ _)
  exact eLpNorm_le_of_ae_bound (g t).continuous.aestronglyMeasurable
    (ae_of_all _ (g t).norm_coe_le_norm)

private theorem isClassical_largeHiggs_add_correction (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {L R : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hL : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) L)
    (hR : IsClassicalSolOn (fun t v x =>
      flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x) (Ioc 0 T) R) :
    IsClassicalSolOn (fun t u x => deterministicHiggsOperator S (B t) (C t) u x - higgsCube (u x))
      (Ioc 0 T) (L + R) := by
  refine ⟨hL.1.add hR.1, fun t ht x => ?_⟩
  have ht' := interior_subset ht
  have hBs := contDiff_torusLift_slice (hB.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht'
  have hCs := contDiff_torusLift_slice (hC.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht'
  have hLs := contDiff_torusLift_slice (hL.1.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht'
  have hRs := contDiff_torusLift_slice (hR.1.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht'
  let Δ := covLap (higgsAct S) (B t)
  have hAdd : Δ (L t + R t) = Δ (L t) + Δ (R t) := by
    have h := covLap_sub_of_contDiff (higgsAct S) (u := L t + R t) hBs (hLs.add hRs) hRs
    change Δ (L t + R t - R t) = Δ (L t + R t) - Δ (R t) at h
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hLap := covLap_eq_sum_torusPartial_add S.ρStar.toContinuousLinearMap hBs hRs x
  change Δ (R t) x = _ at hLap
  have hEq : flatLap (R t) x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x =
      Δ (R t) x + deterministicHiggsForce S (B t) (C t) ((L + R) t) x := by
    rw [hLap, Finset.sum_add_distrib]
    dsimp only [flatLap, shortTimeHiggsFlatForce]
    abel
  refine ((hL.2 t ht x).add (hR.2 t ht x)).congr_deriv ?_
  change Δ (L t) x +
    (flatLap (R t) x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x) =
      deterministicHiggsOperator S (B t) (C t) (L t + R t) x - higgsCube ((L t + R t) x)
  rw [hEq, deterministicHiggsOperator_sub_higgsCube_eq S (u := L t + R t) hBs hCs (hLs.add hRs) x]
  change _ = Δ (L t + R t) x + _
  rw [hAdd]
  change _ = Δ (L t) x + Δ (R t) x + _
  rw [add_assoc]
  rfl

/-- Internal (L6748–6749). Start the large Higgs equation with the strong `Lʳ` trace.
The difference from the regular linear field has bounded weighted flat first jets. -/
theorem exists_largeHiggs_shortTime (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {Lreg : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hreg : IsRegularLinearHiggs S r T B h₀ Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ U ∈ Ioc 0 T, ∃ h : ℝ → Torus2 → V, h 0 = h₀ ∧ IsLargeHiggs S r U B C h₀ h ∧
      ∀ t ∈ Ioc 0 U, ∀ x,
        t ^ (κ / 2) * ‖h t x - Lreg t x‖ ≤ 1 ∧ ∀ j : Fin 2,
          t ^ ((1 + κ) / 2) * ‖torusPartial j (h t - Lreg t) x‖ ≤ 1 := by
  have hBs := hB.1.2.1.1
  obtain ⟨b, hb, U, f, hR, hJet⟩ := exists_largeHiggs_flatCorrection S hκ hκ' hT hT₁ hB hC hM
    hreg.1.1 hLfin
  let J (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
  let R (t : ℝ) : Torus2 → V := (J t).1.1
  let H := Lreg + R
  let h (t : ℝ) : Torus2 → V := if t = 0 then h₀ else H t
  let I := Ioc (0 : ℝ) (U : ℝ)
  have heq (t : ℝ) (ht : t ∈ I) : h t = H t := ite_eq_right ht.1.ne'
  have hI : I ⊆ Ioc 0 T := Ioc_subset_Ioc_right U.2.2
  have hsub : I ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ := prod_mono hI Subset.rfl
  have hL : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) I Lreg :=
    ⟨hreg.1.1.mono hsub, fun t ht x => hreg.1.2 t (interior_mono hI ht) x⟩
  have hcl := isClassical_largeHiggs_add_correction S (hBs.mono hsub) (hC.mono hsub) hL hR
  have htr : HasLpInitialTrace r (U : ℝ) Lreg h₀ :=
    ⟨hreg.2.1, hreg.2.2.mono_left (nhdsWithin_mono _ hI)⟩
  have htrace := largeHiggs_lpTrace_add_correction hr U.2.1 (U.2.2.trans hT₁) hb f htr
  refine ⟨U, U.2, h, ite_eq_left rfl, ⟨⟨hcl.1.congr (fun z hz => congrFun (heq _ hz.1) _), ?_⟩,
    htrace.1, ?_⟩, ?_⟩
  · intro t ht x
    rw [heq t (interior_subset ht)]
    apply (hcl.2 t ht x).congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_interior ht] with s hs
    exact congrFun (heq s (interior_subset hs)) x
  · apply htrace.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heq t ht]
    rfl
  · intro t ht x
    rw [heq t ht]
    have he : H t - Lreg t = R t := by dsimp [H]; abel
    rw [← Pi.sub_apply, he]
    obtain ⟨hv, hd⟩ := pointwise_le_of_norm_roughJetWeight_le ht.1.le (J t) (hJet t ht) x
    refine ⟨hv, fun j => ?_⟩
    rw [show (1 + κ) / 2 = κ / 2 + 1 / 2 by ring]
    exact hd j

private theorem largeHiggs_covariantSlab (S : YMHSetting n 𝔤 V) {a b T : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun t v x =>
      deterministicHiggsOperator S (B t) (C t) v x - higgsCube (v x)) (Ioc 0 T) u) :
    let G (t : ℝ) := deterministicHiggsForce S (B t) (C t) (u t)
    ContDiffOn ℝ ∞ (fun z : ℝ × D => G z.1 (torusProj z.2)) (Icc a b ×ˢ univ) ∧
      IsClassicalSolOn (fun t v x => covLap (higgsAct S) (B t) v x + G t x) (Icc a b) u := by
  intro G
  have hsub : Icc a b ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hprod := prod_mono hsub (Subset.rfl (s := (univ : Set D)))
  have hBs := hB.mono hprod
  have hCs := hC.mono hprod
  have hs := hu.1.mono hprod
  have hρ (j : Fin 2) := (S.ρStar.toContinuousLinearMap.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)).contDiff.comp_contDiffOn hCs
  have hD (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) hab (m := (⊤ : ℕ∞)) hBs hs j
  refine ⟨?_, hs, ?_⟩
  · refine ((ContDiffOn.sum (s := Finset.univ) (fun j _ =>
        ((hρ j).clm_apply (hD j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ) (fun j _ =>
        (hρ j).clm_apply ((hρ j).clm_apply hs)))).sub ?_
    simpa only [real_inner_self_eq_norm_sq] using (hs.inner ℝ hs).fun_smul hs
  · intro t ht x
    have ht' := interior_subset ht
    refine (hu.2 t (interior_mono hsub ht) x).congr_deriv ?_
    exact deterministicHiggsOperator_sub_higgsCube_eq S
      (contDiff_torusLift_slice (hBs.of_le (by simp)) ht')
      (contDiff_torusLift_slice (hCs.of_le (by simp)) ht')
      (contDiff_torusLift_slice (hs.of_le (by simp)) ht') x

private noncomputable def largeHiggs_gradient (S : YMHSetting n 𝔤 V) (κ t : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u : ℝ → Torus2 → V)
    (s : ℝ) (x : Torus2) (j : Fin 2) : V :=
  t ^ ((1 + κ) / 2) • covD (higgsAct S) (B s) j (u s) x

private noncomputable def largeHiggs_gradientForce (S : YMHSetting n 𝔤 V) (κ t : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (u : ℝ → Torus2 → V)
    (s : ℝ) (x : Torus2) (j : Fin 2) : V :=
  let act := S.ρStar.toContinuousLinearMap
  let v := largeHiggs_gradient S κ t B u s
  (∑ i, covLapFirstOrder act (B s) i x (torusPartial i (fun y => v y j) x)) +
    covLapZerothOrder act (B s) x (v x j) + t ^ ((1 + κ) / 2) •
      covD (higgsAct S) (B s) j (deterministicHiggsForce S (B s) (C s) (u s)) x +
    curvatureContraction (higgsAct S) (fun i => curvature S (B s) x j i) (v x)

private theorem largeHiggs_gradient_classical (S : YMHSetting n 𝔤 V) {κ t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun s f x =>
      deterministicHiggsOperator S (B s) (C s) f x - higgsCube (f x)) (Ioc 0 T) u) :
    let v := largeHiggs_gradient S κ t B u
    let F := largeHiggs_gradientForce S κ t B C u
    IsClassicalSolOn (fun s w x => flatLap w x + F s x) (Icc (t / 2) t) v ∧
      ContinuousOn (fun z : ℝ × D => F z.1 (torusProj z.2)) (Icc (t / 2) t ×ˢ univ) := by
  intro v F
  have hab := half_lt_self ht
  obtain ⟨hG, hU⟩ := largeHiggs_covariantSlab S (half_pos ht) hab htT hB.1 hC hu
  have hj (j : Fin 2) := isClassicalSolOn_shortTime_normalizedCovD_flat S
    S.ρStar.toContinuousLinearMap S.ρStar_act (half_pos ht) hab htT hB hG hU
    (t ^ ((1 + κ) / 2)) j
  have hv : ContDiffOn ℝ ∞ (fun z : ℝ × D => v z.1 (torusProj z.2))
      (Icc (t / 2) t ×ˢ univ) := contDiffOn_pi.mpr fun j => (hj j).1.1
  refine ⟨⟨hv, ?_⟩, continuousOn_pi.mpr fun j => (hj j).2⟩
  intro s hs x
  apply hasDerivAt_pi.mpr
  intro j
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V) j
  have he (i : Fin 2) : torusPartial i (fun y => v s y j) =
      fun y => p (torusPartial i (v s) y) :=
    funext (torusPartial_clm_comp p
      (contDiff_torusLift_slice (hv.of_le (by simp)) (interior_subset hs)) i)
  have hLap : flatLap (v s) x j = flatLap (fun y => v s y j) x := by
    change p (flatLap (v s) x) = _
    unfold flatLap
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hP := contDiffOn_torusPartial_lift (f := v) hab (m := 1) (hv.of_le (by simp)) i
    rw [he i]
    exact (torusPartial_clm_comp p (contDiff_torusLift_slice
      (f := fun r => torusPartial i (v r)) hP (interior_subset hs)) i x).symm
  change HasDerivAt (fun r => v r x j) (flatLap (v s) x j + F s x j) s
  rw [hLap]
  exact (hj j).1.2 s hs x

omit [FiniteDimensional ℝ 𝔤] in
private theorem largeHiggs_word_le_sum {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → W)
    (x : Torus2) (w : List (Fin 2)) :
    ‖covariantDerivativeWord act B u w x‖ ≤ deterministicForceJetSize act B u x w.length := by
  unfold deterministicForceJetSize
  have hw : w ∈ covariantDerivativeWords w.length := mem_covariantDerivativeWords_iff.mpr rfl
  apply List.single_le_sum _ _ (List.mem_map_of_mem hw)
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

omit [FiniteDimensional ℝ 𝔤] in
private theorem largeHiggs_jetSize_nonneg {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → W)
    (x : Torus2) (j : ℕ) : 0 ≤ deterministicForceJetSize act B u x j := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact norm_nonneg _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem largeHiggs_jetSize_le (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → V) (x : Torus2) {a₀ a₁ a₂ : ℝ}
    (h₀ : ‖u x‖ ≤ a₀) (h₁ : ∀ i, ‖covD act B i u x‖ ≤ a₁)
    (h₂ : ∀ i j, ‖covD act B i (covD act B j u) x‖ ≤ a₂) :
    deterministicForceJetSize act B u x 0 ≤ a₀ ∧
      deterministicForceJetSize act B u x 1 ≤ 2 * a₁ ∧
      deterministicForceJetSize act B u x 2 ≤ 4 * a₂ := by
  have h0 : covariantDerivativeWords 0 = [[]] := rfl
  have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
  have h2 : covariantDerivativeWords 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] := rfl
  simp only [deterministicForceJetSize, h0, h1, h2, covariantDerivativeWord, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨h₀, (add_le_add (h₁ 0) (h₁ 1)).trans_eq (by ring),
    (add_le_add (h₂ 0 0) (add_le_add (h₂ 1 0) (add_le_add (h₂ 0 1) (h₂ 1 1)))).trans_eq
      (by ring)⟩

private theorem exists_largeHiggs_gradientForce_pointwise (S : YMHSetting n 𝔤 V)
    {M : ℝ} (hM : 1 ≤ M) (hAct : ‖S.ρStar.toContinuousLinearMap‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ t s P Q : ℝ}, 0 < t → 1 ≤ P → P ^ 2 ≤ Q →
      (P * Q) * t ^ ((1 + κ) / 2) = 1 →
      ∀ (B C : ℝ → Torus2 → OneFormVal 𝔤) (u : ℝ → Torus2 → V) (x : Torus2),
      ContDiff ℝ 1 (B s ∘ torusProj) → ContDiff ℝ 2 (C s ∘ torusProj) →
      ContDiff ℝ 2 (u s ∘ torusProj) →
      ‖B s x‖ ≤ M * P → ‖divFlat (B s) x‖ ≤ M * P ^ 2 →
      (∀ i j, ‖curvature S (B s) x i j‖ ≤ M * P * Q) →
      deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 0 ≤ M →
      deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 1 ≤ M * Q →
      deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 2 ≤ M * Q ^ 2 →
      ‖u s x‖ ≤ M * P →
      (∀ j, ‖covD (higgsAct S) (B s) j (u s) x‖ ≤ M * (P * Q)) →
      let v := largeHiggs_gradient S κ t B u s
      let J := max ‖v x‖ (⨆ i : Fin 2, ‖torusPartial i v x‖)
      ‖largeHiggs_gradientForce S κ t B C u s x‖ ≤ K * (P ^ 2 * J + Q ^ 2) := by
  obtain ⟨k, hk, hpoly⟩ := exists_deterministicForces_jetSize_le S
  let N := 4 * M ^ 3
  let K := 5 * k * N ^ 3
  have hM₀ := zero_le_one.trans hM
  refine ⟨4 * M ^ 2 + M ^ 3 + 2 * M ^ 5 + 4 * M ^ 3 + K, by dsimp [K, N]; positivity, ?_⟩
  intro κ t s P Q ht hP hPQ hq B C u x hB hC hu hBg hDiv hCurv hC₀ hC₁ hC₂ hu₀ hu₁ v J
  let act := S.ρStar.toContinuousLinearMap
  let ρ := higgsAct S
  let q := t ^ ((1 + κ) / 2)
  have hP₀ := zero_le_one.trans hP
  have hP_le : P ≤ Q := (by nlinarith : P ≤ P ^ 2).trans hPQ
  have hQ₀ := hP₀.trans hP_le
  have hJ : 0 ≤ J := (norm_nonneg _).trans (le_max_left _ _)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg ht.le _
  have hNd : 2 * M ≤ N := by
    dsimp only [N]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hM : 1 ≤ M ^ 2) hM₀]
  have hMN : M ≤ N := (by linarith only [hM] : M ≤ 2 * M).trans hNd
  have hv (j : Fin 2) : ‖v x j‖ ≤ M := by
    change ‖q • covD ρ (B s) j (u s) x‖ ≤ M
    rw [norm_smul, Real.norm_of_nonneg hq₀]
    exact (mul_le_mul_of_nonneg_left (hu₁ j) hq₀).trans_eq (by
      rw [mul_left_comm, mul_comm q _, hq, mul_one])
  have hw (j : Fin 2) : ContDiff ℝ 1 (covD ρ (B s) j (u s) ∘ torusProj) :=
    contDiff_covD_comp_torusProj ρ (m := 1) hB (by simpa only [one_add_one_eq_two] using hu) j
  have hv' : ContDiff ℝ 1 (v ∘ torusProj) := contDiff_pi.mpr fun j => (hw j).const_smul q
  have hD (i j : Fin 2) : ‖torusPartial i (fun y => v y j) x‖ ≤ J := by
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V) j
    change ‖torusPartial i (fun y => p (v y)) x‖ ≤ J
    rw [torusPartial_clm_comp p hv']
    exact (norm_le_pi_norm (torusPartial i v x) j).trans
      ((le_ciSup (Finite.bddAbove_range (fun l : Fin 2 => ‖torusPartial l v x‖)) i).trans
        (le_max_right _ _))
  have h₂ (i j : Fin 2) : ‖covD ρ (B s) i (covD ρ (B s) j (u s)) x‖ ≤
      M ^ 3 * (P * Q) * (J + Q) := by
    let w := covD ρ (B s) j (u s)
    have hScale : q • covD ρ (B s) i w x = torusPartial i (fun y => v y j) x +
        act (B s x i) (v x j) := by
      rw [show torusPartial i (fun y => v y j) x = q • torusPartial i w x from
        torusPartial_clm_comp (q • ContinuousLinearMap.id ℝ V) (hw j) i x]
      change q • (_ + act _ (w x)) = _ + act _ (q • w x)
      rw [smul_add, map_smul]
    have hOp : ‖act (B s x i) (v x j)‖ ≤ M ^ 3 * Q := by
      refine (act.le_opNorm₂ _ _).trans ?_
      calc
        _ ≤ M * (M * Q) * M := by
          gcongr
          · exact (PiLp.norm_apply_le (B s x) i).trans (hBg.trans (by gcongr))
          · exact hv j
        _ = _ := by ring
    calc
      _ = (P * Q) * ‖q • covD ρ (B s) i w x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hq₀, ← mul_assoc, hq, one_mul]
      _ ≤ (P * Q) * (J + M ^ 3 * Q) := by
        rw [hScale]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (hD i j) hOp)
      _ ≤ _ := by
        have hJM := le_mul_of_one_le_left hJ (one_le_pow₀ hM : 1 ≤ M ^ 3)
        nlinarith [mul_le_mul_of_nonneg_right hJM (mul_nonneg hP₀ hQ₀)]
  let b (j : Fin 3) := deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x j
  let h (j : Fin 3) := deterministicForceJetSize ρ (B s) (u s) x j
  obtain ⟨hu0, hu1, hu2⟩ := largeHiggs_jetSize_le ρ (B s) (u s) x hu₀ hu₁ h₂
  have hC2 : b 2 ≤ N * Q * (J + Q) := hC₂.trans (calc
    M * Q ^ 2 = M * Q * Q := by ring
    _ ≤ N * Q * (J + Q) := by gcongr; linarith)
  have hbpos (j : Fin 3) : 0 ≤ b j := largeHiggs_jetSize_nonneg (oneFormAct S.bracket) _ _ _ _
  have hhpos (j : Fin 3) : 0 ≤ h j := largeHiggs_jetSize_nonneg ρ _ _ _ _
  have hu1' : h 1 ≤ N * P * Q := hu1.trans (by
    rw [← mul_assoc 2, mul_assoc N]
    exact mul_le_mul_of_nonneg_right hNd (mul_nonneg hP₀ hQ₀))
  have hpoly' := shortTime_forcePolynomials_first_le (b := b) (h := h) (hM.trans hMN) hP hPQ hJ
    hbpos hhpos (hC₀.trans hMN)
    (hC₁.trans (mul_le_mul_of_nonneg_right hMN hQ₀)) hC2
    (hu0.trans (mul_le_mul_of_nonneg_right hMN hP₀)) hu1'
    (hu2.trans_eq (by dsimp only [N]; ring))
  have hz (j : Fin 2) : ‖q • covD ρ (B s) j (deterministicHiggsForce S (B s) (C s) (u s)) x‖ ≤
      K * (P ^ 2 * J + Q ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hq₀]
    have hbnd := (largeHiggs_word_le_sum ρ (B s)
      (deterministicHiggsForce S (B s) (C s) (u s)) x [j]).trans
      ((hpoly hB hC hu x).2.2.2.trans (mul_le_mul_of_nonneg_left hpoly'.2 hk.le))
    exact (mul_le_mul_of_nonneg_left hbnd hq₀).trans_eq (by
      rw [show q * (k * (5 * N ^ 3 * (P * Q) * (P ^ 2 * J + Q ^ 2))) =
        (P * Q * q) * (K * (P ^ 2 * J + Q ^ 2)) by dsimp only [K]; ring, hq, one_mul])
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  exact shortTime_normalizedFlatForce_le act (B s) (fun j y => v y j)
    (fun i => curvature S (B s) x j i) _ x j hM hAct hP hPQ hJ hBg hDiv (hCurv j) hv
      (fun i => hD i j) (hz j)

private theorem exists_largeHiggs_gradientForce_le (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × D => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    {R : ℝ} (hR : 0 ≤ R)
    (hfirst : ∀ s ∈ Ioc 0 T, ∀ x,
      s ^ (κ / 2) * ‖u s x‖ ≤ R ∧ ∀ j,
        s ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B s) j (u s) x‖ ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc (t / 2) t, ∀ x,
      let v := largeHiggs_gradient S κ t B u s
      ‖largeHiggs_gradientForce S κ t B C u s x‖ ≤
        K * t ^ (-κ) * max ‖v x‖ (⨆ i : Fin 2, ‖torusPartial i v x‖) + K / t := by
  obtain ⟨L, hL, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let A := (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal
  let M := 1 + 4 * (L + R + A) + ‖S.ρStar.toContinuousLinearMap‖
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hop := ContinuousLinearMap.opNorm_nonneg S.ρStar.toContinuousLinearMap
  have hi : 1 ≤ M := by dsimp [M]; linarith
  have hML : 4 * L ≤ M := by dsimp [M]; linarith
  have hMR : 4 * R ≤ M := by dsimp [M]; linarith
  have hMA : 4 * A ≤ M := by dsimp [M]; linarith
  obtain ⟨K, hK, hf⟩ := exists_largeHiggs_gradientForce_pointwise S hi
    (show ‖S.ρStar.toContinuousLinearMap‖ ≤ M by dsimp [M]; linarith)
  refine ⟨K, hK, fun t ht s hs x => ?_⟩
  have hsT : s ∈ Ioc 0 T := ⟨(half_pos ht.1).trans_le hs.1, hs.2.trans ht.2⟩
  have ht₁ := ht.2.trans hT₁
  let P := t ^ (-(κ / 2))
  let Q := t ^ (-(1 / 2 : ℝ))
  have hP : 1 ≤ P := by
    change 1 ≤ t ^ (-(κ / 2))
    rw [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith)
  have hP₂ : P ^ 2 = t ^ (-κ) := by
    dsimp only [P]
    rw [pow_two, ← Real.rpow_add ht.1, show -(κ / 2) + -(κ / 2) = -κ by ring]
  have hQ₂ : Q ^ 2 = t ^ (-(1 : ℝ)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.rpow_add ht.1]
    norm_num
  have hPQ : P * Q = t ^ (-((1 + κ) / 2)) := by
    dsimp only [P, Q]
    rw [← Real.rpow_add ht.1, show -(κ / 2) + -(1 / 2) = -((1 + κ) / 2) by ring]
  have hInv : P * Q * t ^ ((1 + κ) / 2) = 1 := by
    rw [hPQ, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero]
  have hRaw {d y m : ℝ} (hd : 0 ≤ d) (hd₂ : d ≤ 2) (hm : 0 ≤ m) (hmM : 4 * m ≤ M)
      (hy : s ^ d * y ≤ m) : y ≤ M * t ^ (-d) :=
    (shortTime_le_terminal_inverseScale ht.1 hs hd hd₂ hm hy).trans
      (mul_le_mul_of_nonneg_right hmM (Real.rpow_nonneg ht.1.le _))
  have hCjet (j : Fin 3) := shortTime_weightedForceJet_le_of_continuityNorm _ hT
    hB.1.2.1.1 hC hM s hsT x j
  obtain ⟨hBv, hBd, hF, _⟩ := hBg s hsT x
  obtain ⟨huv, hud⟩ := hfirst s hsT x
  have hCv : deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 0 ≤ M := by
    have h := hCjet 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_div, Real.rpow_zero, one_mul] at h
    exact h.trans (by linarith)
  have hCd : deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 1 ≤ M * Q := by
    have h := hCjet 1
    simp only [Fin.val_one, Nat.cast_one, add_zero] at h
    exact hRaw (by norm_num) (by norm_num) hA hMA h
  have hCd₂ : deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x 2 ≤ M * Q ^ 2 := by
    have h := hCjet 2
    simp only [Fin.val_two, Nat.cast_ofNat, add_zero, show (2 : ℝ) / 2 = 1 by norm_num] at h
    rw [hQ₂]
    exact hRaw zero_le_one (by norm_num) hA hMA h
  have hc := hf ht.1 hP (show P ^ 2 ≤ Q by
    rw [hP₂]; exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith)) hInv B C u x
    (contDiff_torusLift_slice (hB.1.2.1.1.of_le (by simp)) hsT)
    (contDiff_torusLift_slice (hC.of_le (by simp)) hsT)
    (contDiff_torusLift_slice (hu.of_le (by simp)) hsT)
    (hRaw (by linarith) (by linarith) hL hML hBv)
    (by rw [hP₂]; exact hRaw hκ.le (by linarith) hL hML hBd)
    (fun i j => by rw [mul_assoc, hPQ]; exact hRaw (by linarith) (by linarith) hL hML (hF i j))
    hCv hCd hCd₂ (hRaw (by linarith) (by linarith) hR hMR huv)
    (fun j => by rw [hPQ]; exact hRaw (by linarith) (by linarith) hR hMR (hud j))
  refine hc.trans_eq ?_
  rw [hP₂, hQ₂, Real.rpow_neg ht.1.le (1 : ℝ), Real.rpow_one]
  ring

/-- Internal (L6748–6749). A short classical scalar branch with weighted first jets has
finite continuity norm on a shorter prefix by commuting one covariant derivative. -/
theorem exists_largeHiggs_finiteJet_prefix (S : YMHSetting n 𝔤 V) {κ r T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hu : IsLargeHiggs S r T B C h₀ u) {R : ℝ} (hR : 0 ≤ R)
    (hfirst : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖u t x‖ ≤ R ∧ ∀ j,
        t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (u t) x‖ ≤ R) :
    ∃ U ∈ Ioc 0 T, deterministicContinuityNorm (higgsAct S) B U κ u < ⊤ := by
  let v := fun t => largeHiggs_gradient S κ t B u
  let F := fun t => largeHiggs_gradientForce S κ t B C u
  have hSol (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    largeHiggs_gradient_classical (κ := κ) S ht.1 ht.2 hB.1.2.1 hC hu.1
  obtain ⟨A, hA, hForce⟩ := exists_largeHiggs_gradientForce_le S hκ hκ' hT hT₁ hB hC hM hu.1.1
    hR hfirst
  have hLeft (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖v t (t / 2) x‖ ≤ 4 * R := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    have hs : t / 2 ∈ Ioc 0 T := ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩
    have hb := shortTime_le_terminal_inverseScale ht.1
      (show t / 2 ∈ Icc (t / 2) t from ⟨le_rfl, half_le_self ht.1.le⟩)
      (by linarith) (by linarith) hR ((hfirst _ hs x).2 j)
    simp only [v, largeHiggs_gradient, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨U, hU, K, hK, hterm⟩ := exists_shortTime_terminalPartials_le_of_flat hT hT₁
    (sub_pos.mpr hκ') hA hA (mul_nonneg (by norm_num) hR) v F
    (fun t ht => (hSol t ht).1.1) (fun t ht => (hSol t ht).2)
    (fun t ht s hs x => (hSol t ht).1.2 s (by rwa [interior_Icc]) x) hLeft (by
      intro t ht s hs x
      rw [show 1 / 2 - κ - 1 / 2 = -κ by ring]
      exact hForce t ht s hs x)
  obtain ⟨L, hL, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let act := S.ρStar.toContinuousLinearMap
  have hsub : Ioc 0 U ⊆ Ioc 0 T := Ioc_subset_Ioc_right hU.2
  have hprod := prod_mono hsub (Subset.rfl (s := (univ : Set D)))
  refine ⟨U, hU, shortTime_finiteJets_of_terminalCovGradient act (a := κ) (B := B) (v := u)
    hU.1 (hB.1.2.1.1.mono hprod) (hu.1.1.mono hprod) hK
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg act) hL) hR
    (fun t ht x => (hfirst t (hsub ht) x).1) ?_ (fun t ht x j => (hfirst t (hsub ht) x).2 j) ?_⟩
  · intro t ht x i
    have h₁ := Real.rpow_le_rpow_of_exponent_ge ht.1 ((hsub ht).2.trans hT₁)
      (show κ / 2 ≤ 1 / 2 by linarith)
    have h₂ := (act.le_opNorm (B t x i)).trans (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (B t x) i) (ContinuousLinearMap.opNorm_nonneg act))
    calc
      _ ≤ t ^ (κ / 2) * (‖act‖ * ‖B t x‖) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
      _ = ‖act‖ * (t ^ (κ / 2) * ‖B t x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBg t (hsub ht) x).1
        (ContinuousLinearMap.opNorm_nonneg act)
  · intro t ht x i j
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V) j
    have hv : ContDiff ℝ 1 (v t t ∘ torusProj) := contDiff_torusLift_slice
      ((hSol t (hsub ht)).1.1.of_le (by simp)) ⟨half_le_self ht.1.le, le_rfl⟩
    change t ^ (1 / 2 : ℝ) * ‖torusPartial i (fun y => p (v t t y)) x‖ ≤ K
    rw [torusPartial_clm_comp p hv]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (torusPartial i (v t t) x) j)
      (Real.rpow_nonneg ht.1.le _)).trans (hterm t ht x i)

private theorem exists_largeHiggs_first_profile (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {L u : ℝ → Torus2 → V} (hB : IsDeterministicBackground S κ T B₀ B)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × D => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤)
    (hjet : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖u t x - L t x‖ ≤ 1 ∧ ∀ j : Fin 2,
        t ^ ((1 + κ) / 2) * ‖torusPartial j (u t - L t) x‖ ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖u t x‖ ≤ R ∧ ∀ j,
        t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (u t) x‖ ≤ R := by
  obtain ⟨N, hN, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let M := (deterministicContinuityNorm (higgsAct S) B T κ L).toReal
  let act := S.ρStar.toContinuousLinearMap
  let R := 1 + M + ‖act‖ * N
  have hMN : 0 ≤ M := ENNReal.toReal_nonneg
  have hAN := mul_nonneg (ContinuousLinearMap.opNorm_nonneg act) hN
  refine ⟨R, by dsimp [R]; linarith, fun t ht x => ?_⟩
  have hLv : t ^ (κ / 2) * ‖L t x‖ ≤ M := by
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
      shortTime_weightedForceJet_le_of_continuityNorm _ hT hB.1.2.1.1 hL hLfin t ht x 0
  have hLd (j : Fin 2) : t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (L t) x‖ ≤ M := by
    refine (mul_le_mul_of_nonneg_left
      (largeHiggs_word_le_sum (higgsAct S) (B t) (L t) x [j]) (Real.rpow_nonneg ht.1.le _)).trans ?_
    simpa only [Fin.val_one, Nat.cast_one, List.length_singleton] using
      shortTime_weightedForceJet_le_of_continuityNorm _ hT hB.1.2.1.1 hL hLfin t ht x 1
  obtain ⟨hv, hd⟩ := hjet t ht x
  have hnorm : ‖u t x‖ ≤ ‖u t x - L t x‖ + ‖L t x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u t x - L t x) (L t x)
  refine ⟨(mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg ht.1.le _)).trans ?_, fun j => ?_⟩
  · rw [mul_add]
    dsimp only [R]
    linarith
  · let w := u t - L t
    let p := κ / 2
    let q := (1 + κ) / 2
    have hAct : t ^ q * ‖act (B t x j) (w x)‖ ≤ ‖act‖ * N := by
      have hop := (act.le_opNorm₂ (B t x j) (w x)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B t x) j)
          (ContinuousLinearMap.opNorm_nonneg act)) (norm_nonneg _))
      calc
        _ ≤ t ^ q * (‖act‖ * ‖B t x‖ * ‖w x‖) :=
          mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg ht.1.le _)
        _ = (t ^ (q - p - p) * ‖act‖) * (t ^ p * ‖B t x‖) * (t ^ p * ‖w x‖) := by
          rw [show t ^ q = t ^ (q - p - p) * t ^ p * t ^ p by
            rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; congr 1; ring]
          ring
        _ ≤ (1 * ‖act‖) * N * 1 := by
          have hsmall := Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
            (show 0 ≤ q - p - p by dsimp [q, p]; linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hBg t ht x).1
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (ContinuousLinearMap.opNorm_nonneg act))
            |>.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall
              (ContinuousLinearMap.opNorm_nonneg act)) hN)) hv
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
            (mul_nonneg (mul_nonneg zero_le_one (ContinuousLinearMap.opNorm_nonneg act)) hN)
        _ = _ := by ring
    have hUs := (contDiff_torusLift_slice (hu.of_le (by simp)) ht).differentiable one_ne_zero
    have hLs := (contDiff_torusLift_slice (hL.of_le (by simp)) ht).differentiable one_ne_zero
    have he : covD (higgsAct S) (B t) j (u t) x =
        covD (higgsAct S) (B t) j (L t) x + (torusPartial j w x + act (B t x j) (w x)) := by
      have hadd := covD_add_of_differentiable (higgsAct S) (B t) (v := w) hLs (hUs.sub hLs) j x
      change covD (higgsAct S) (B t) j (L t + w) x = _ at hadd
      rwa [show L t + w = u t by dsimp [w]; abel] at hadd
    rw [he]
    have h := mul_le_mul_of_nonneg_left
      ((norm_add_le (covD (higgsAct S) (B t) j (L t) x) _).trans (add_le_add le_rfl
        (norm_add_le (torusPartial j w x) (act (B t x j) (w x)))))
      (Real.rpow_nonneg ht.1.le q)
    dsimp only [q] at h hAct
    rw [mul_add, mul_add] at h
    exact h.trans (by dsimp only [R]; linarith [hLd j, hd j])

/-- Internal (L6748–6749). Start the prescribed-connection Higgs equation with finite
weighted continuity norm, including the two ordered covariant derivatives. -/
theorem exists_largeHiggs_shortTime_finite (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {Lreg : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hreg : IsRegularLinearHiggs S r T B h₀ Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ U ∈ Ioc 0 T, ∃ h : ℝ → Torus2 → V, h 0 = h₀ ∧ IsLargeHiggs S r U B C h₀ h ∧
      deterministicContinuityNorm (higgsAct S) B U κ h < ⊤ := by
  obtain ⟨U, hU, h, h₀eq, hh, hj⟩ := exists_largeHiggs_shortTime S hκ hκ' hr hT hT₁ hB hC hM
    hreg hLfin
  have hsub : Ioc 0 U ⊆ Ioc 0 T := Ioc_subset_Ioc_right hU.2
  have hprod := prod_mono hsub (Subset.rfl (s := (univ : Set D)))
  have hBU := isDeterministicBackground_mono_horizon hB hU.1 hU.2
  have hCU := (deterministicContinuityNorm_mono_horizon (oneFormAct S.bracket) B 0 C
    hU.2).trans_lt hM
  have hLU := (deterministicContinuityNorm_mono_horizon (higgsAct S) B κ Lreg hU.2).trans_lt hLfin
  obtain ⟨R, hR, hp⟩ := exists_largeHiggs_first_profile S hκ hκ' hU.1 (hU.2.trans hT₁) hBU
    (hreg.1.1.mono hprod) hh.1.1 hLU hj
  obtain ⟨W, hW, hf⟩ := exists_largeHiggs_finiteJet_prefix S hκ hκ' hU.1 (hU.2.trans hT₁)
    hBU (hC.mono hprod) hCU hh hR hp
  have hI : Ioc 0 W ⊆ Ioc 0 U := Ioc_subset_Ioc_right hW.2
  exact ⟨W, ⟨hW.1, hW.2.trans hU.2⟩, h, h₀eq, ⟨⟨hh.1.1.mono (prod_mono hI Subset.rfl),
    fun t ht x => hh.1.2 t (interior_mono hI ht) x⟩,
    hh.2.1, hh.2.2.mono_left (nhdsWithin_mono _ hI)⟩, hf⟩

omit [FiniteDimensional ℝ V] in
private theorem largeHiggs_cube_monotone (u v : V) :
    0 ≤ inner ℝ (u - v) (higgsCube u - higgsCube v) := by
  have h := mul_nonneg (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)) (sq_nonneg ‖u - v‖)
  rw [norm_sub_sq_real] at h
  simp only [higgsCube, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  rw [real_inner_comm v u] at h
  nlinarith only [h, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

private theorem largeHiggs_difference_subsolution (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → V} {t : ℝ} (x : Torus2)
    (hA : ContDiff ℝ 1 ((B + C) ∘ torusProj))
    (hu : ContDiff ℝ 2 (u t ∘ torusProj)) (hv : ContDiff ℝ 2 (v t ∘ torusProj))
    (hdu : HasDerivAt (fun r => u r x)
      (deterministicHiggsOperator S B C (u t) x - higgsCube (u t x)) t)
    (hdv : HasDerivAt (fun r => v r x)
      (deterministicHiggsOperator S B C (v t) x - higgsCube (v t x)) t) :
    ∃ d : ℝ, HasDerivAt (fun r => ‖u r x - v r x‖ ^ 2) d t ∧
      d - flatLap (fun y => ‖u t y - v t y‖ ^ 2) x ≤ 0 := by
  let w := u - v
  let P := S.ρStar (backgroundCovDivergence S B C x)
  have hw : ContDiff ℝ 2 (w t ∘ torusProj) := hu.sub hv
  have hdiff : HasDerivAt (fun r => w r x)
      (covLap (higgsAct S) (B + C) (w t) x - P (w t x) -
        (higgsCube (u t x) - higgsCube (v t x))) t := by
    change HasDerivAt _ (covLap (higgsAct S) (B + C) (u t - v t) x - _ - _) t
    rw [covLap_sub_of_contDiff (higgsAct S) hA hu hv, Pi.sub_apply]
    change HasDerivAt _ (_ - P (u t x - v t x) - _) t
    rw [map_sub]
    refine (hdu.sub hdv).congr_deriv ?_
    simp only [deterministicHiggsOperator, P]
    abel
  have hd := hasDerivAt_norm_sq_covHeat_ρStar S hA hw x hdiff
  dsimp only at hd
  refine ⟨_, hd, ?_⟩
  have hskew := S.inner_rhoStar_left (backgroundCovDivergence S B C x) (w t x) (w t x)
  change inner ℝ (P (w t x)) (w t x) = -inner ℝ (w t x) (P (w t x)) at hskew
  have hzero : inner ℝ (w t x) (P (w t x)) = 0 := by
    have he := (real_inner_comm (P (w t x)) (w t x)).trans hskew
    linarith
  change _ + 2 * inner ℝ (w t x) (_ - P (w t x) - _ - _) - _ - _ ≤ 0
  rw [show ∀ a b c : V, a - b - c - a = -b - c by intros; abel, inner_sub_right,
    inner_neg_right, hzero, neg_zero, zero_sub]
  have hs : 0 ≤ ∑ j : Fin 2, ‖covD (higgsAct S) (B + C) j (w t) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmono := largeHiggs_cube_monotone (u t x) (v t x)
  change 0 ≤ inner ℝ (w t x) (higgsCube (u t x) - higgsCube (v t x)) at hmono
  let L := flatLap (fun y => ‖w t y‖ ^ 2) x
  change L + 2 * -inner ℝ (w t x) (higgsCube (u t x) - higgsCube (v t x)) -
    2 * (∑ j : Fin 2, ‖covD (higgsAct S) (B + C) j (w t) x‖ ^ 2) - L ≤ 0
  linarith only [hs, hmono]

/-- Internal (L6748–6749). Scalar branches coincide across a positive restart overlap
when they have the same continuous left slice. -/
theorem largeHiggs_eqOn_of_eq_left (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → V}
    (hA : ∀ t ∈ Ioo a b, ContDiff ℝ 1 ((B t + C t) ∘ torusProj))
    (hu : IsClassicalSolOn (fun t h x =>
      deterministicHiggsOperator S (B t) (C t) h x - higgsCube (h x)) (Ioc a b) u)
    (hv : IsClassicalSolOn (fun t h x =>
      deterministicHiggsOperator S (B t) (C t) h x - higgsCube (h x)) (Ioc a b) v)
    (hc : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2) - v z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) (h₀ : u a = v a) : EqOn u v (Icc a b) := by
  let q (s : ℝ) (x : Torus2) := ‖u (a + s) x - v (a + s) x‖ ^ 2
  have hq := hc.comp
    (((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn)
    (show MapsTo (fun z : ℝ × D => (a + z.1, z.2)) (Icc 0 (b - a) ×ˢ univ)
      (Icc a b ×ˢ univ) from fun _ hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
  have hqd (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) (x : Torus2) :
      HasDerivAt (fun r => q r x) (deriv (fun r => q r x) s) s ∧
        deriv (fun r => q r x) s - flatLap (q s) x ≤ 0 := by
    have ht : a + s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : a + s ∈ interior (Ioc a b) := by rwa [interior_Ioc]
    obtain ⟨d, hd, hle⟩ := largeHiggs_difference_subsolution S x (hA _ ht)
      (contDiff_torusLift_slice (hu.1.of_le (by simp)) (interior_subset ht'))
      (contDiff_torusLift_slice (hv.1.of_le (by simp)) (interior_subset ht'))
      (hu.2 _ ht' x) (hv.2 _ ht' x)
    have hshift : HasDerivAt (fun r => q r x) d s := by
      simpa only [q, Function.comp_def, one_smul] using
        hd.scomp s ((hasDerivAt_id s).const_add a)
    rw [hshift.deriv]
    exact ⟨hshift, hle⟩
  have hle (s : ℝ) (hs : s ∈ Ico 0 (b - a)) (x : Torus2) : q s x ≤ 0 := by
    simpa only [zero_mul, add_zero, Real.exp_zero, one_mul] using
      heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) le_rfl le_rfl (hq.norm.pow 2)
        (fun t ht => by
          have ht' : a + t ∈ Ioc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact ((contDiff_torusLift_slice (hu.1.of_le (by simp)) ht').sub
            (contDiff_torusLift_slice (hv.1.of_le (by simp)) ht')).norm_sq ℝ)
        (fun t ht y => (hqd t ht y).1)
        (fun t ht y => by simpa only [zero_mul, add_zero] using (hqd t ht y).2)
        (fun y => by simp [q, h₀]) s hs x
  intro t ht
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd : 0 < b - a := sub_pos.mpr hab
  have hqc : ContinuousOn (fun s => q s (torusProj y)) (Icc 0 (b - a)) :=
    (hq.norm.pow 2).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ y⟩)
  have hqt : q (t - a) (torusProj y) ≤ 0 := by
    rw [← closure_Ico hd.ne] at hqc
    exact le_on_closure (fun s hs => hle s hs _) hqc continuousOn_const
      (by rw [closure_Ico hd.ne]; exact ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩)
  dsimp only [q] at hqt
  rw [show a + (t - a) = t by ring] at hqt
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hqt (sq_nonneg _))))

/-- Internal (L6748–6749, L7033–7035). A uniform value bound away from zero on all
classical prefixes with the same strong initial trace. -/
theorem exists_largeHiggs_awayZero_value_bound (S : YMHSetting n 𝔤 V) {r d T : ℝ}
    (hr : 2 ≤ r) (hd : 0 < d) (hT₁ : T ≤ 1)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (h₀Lp : MemLp h₀ (ENNReal.ofReal r) volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U ∈ Ioc 0 T, ∀ {u : ℝ → Torus2 → V},
      IsLargeHiggs S r U B C h₀ u → ∀ t ∈ Icc d U, ∀ x, ‖u t x‖ ≤ M := by
  obtain ⟨K, _, hbounds⟩ := exists_largeHiggs_bounds_of_lp_trace S hr
  let A := ENNReal.ofReal K * eLpNorm h₀ (ENNReal.ofReal r) volume
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₀Lp.eLpNorm_lt_top
  let p := 1 / r
  refine ⟨A.toReal * d ^ (-p), mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hd.le _), ?_⟩
  intro U hU u hu t ht x
  have hsub : Ioc 0 U ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right hU.2) Subset.rfl
  have hBC : ∀ F ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
      ContDiffOn ℝ ∞ (fun z : ℝ × D => F z.1 (torusProj z.2)) (Ioc 0 U ×ˢ univ) := by
    intro F hF
    rcases mem_insert_iff.mp hF with rfl | hF
    · exact hB.mono hsub
    · rw [mem_singleton_iff.mp hF]
      exact hC.mono hsub
  have ht₀ := hd.trans_le ht.1
  have hb : t ^ p * ‖u t x‖ ≤ A.toReal := (ENNReal.ofReal_le_iff_le_toReal hA.ne).mp
    ((hbounds hU.1 (hU.2.trans hT₁) hBC hu).2.1 t ⟨ht₀, ht.2⟩ x)
  have he : t ^ (-p) * t ^ p = 1 := by
    rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
  calc
    _ = t ^ (-p) * (t ^ p * ‖u t x‖) := by rw [← mul_assoc, he, one_mul]
    _ ≤ t ^ (-p) * A.toReal := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht₀.le _)
    _ ≤ _ := by
      rw [mul_comm A.toReal]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd ht.1
        (neg_nonpos.mpr (one_div_nonneg.mpr (by linarith)))) ENNReal.toReal_nonneg

end YangMillsGlobal.Proofs
