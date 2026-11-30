/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf

import YangMillsGlobal.Deterministic.LargeHiggsContinuation
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemShortTime
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Start-up for the large Higgs component

In the expanded Higgs equation the derivatives of the connection correction cancel.
The uniform zero trace supplies the bound for the flat Duhamel construction in
`Yang-Mills_Global.tex`, L6745–6749. Restarting strictly inside the short-time solution
gives a smooth closed slab on which the landed continuation theorem applies.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "D" => (Fin 2 → ℝ)

/-! ## Weighted flat Duhamel equation -/

private noncomputable local instance startupHiggsDirectionGroup :
    NormedAddCommGroup (D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance startupHiggsDirectionSpace :
    NormedSpace ℝ (D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance startupHiggsDerivativeGroup :
    NormedAddCommGroup C(Torus2, D →L[ℝ] V) := inferInstance

private noncomputable local instance startupHiggsDerivativeSpace :
    NormedSpace ℝ C(Torus2, D →L[ℝ] V) := inferInstance

private local instance startupHiggsDerivativeNormSMul : NormSMulClass ℝ C(Torus2, D →L[ℝ] V) :=
  @NormedSpace.toNormSMulClass ℝ _ _ _ startupHiggsDerivativeSpace

private noncomputable local instance startupHiggsJetSpace :
    NormedSpace ℝ (C(Torus2, V) × C(Torus2, D →L[ℝ] V)) := inferInstance

private noncomputable local instance startupHiggsValueSpace :
    NormedSpace ℝ C(Torus2, V) := inferInstance

private abbrev StartupHiggsCoefficients (𝔤 V : Type*) [NormedAddCommGroup 𝔤]
    [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × OneFormVal 𝔤 × 𝔤 × V × (Fin 2 → V) × ℝ

-- The regularity theorem needs the parameter and solution types in the same universe.
private abbrev StartupHiggsActionCoefficients (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (Fin 2 → V →L[ℝ] V) × (Fin 2 → V →L[ℝ] V) × (V →L[ℝ] V) × V × (Fin 2 → V) × ℝ

private def startupHiggsActionCoefficients (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (a : StartupHiggsCoefficients 𝔤 V) : StartupHiggsActionCoefficients V :=
  (fun j => act (a.1 j), fun j => act (a.2.1 j), act a.2.2.1, a.2.2.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_startupHiggsActionCoefficients (act : 𝔤 →L[ℝ] V →L[ℝ] V) :
    ContDiff ℝ ∞ (startupHiggsActionCoefficients act) := by
  have h (j : Fin 2) : ContDiff ℝ ∞ (fun A : OneFormVal 𝔤 => act (A j)) :=
    act.contDiff.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff
  refine (contDiff_pi.mpr fun j => (h j).comp contDiff_fst).prodMk ?_
  refine (contDiff_pi.mpr fun j => (h j).comp (contDiff_fst.comp contDiff_snd)).prodMk ?_
  exact (act.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

private noncomputable def startupHiggsActionPolynomial (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (z : StartupHiggsActionCoefficients V × (V × (D →L[ℝ] V))) : V :=
  let (B, C, divB, L, DL, w) := z.1
  let (u, du) := z.2
  let H := L + u
  (∑ j : Fin 2, (2 : ℝ) • (B j (du (Pi.single j 1)) + C j (du (Pi.single j 1)) + C j (DL j))) +
    w • (divB u + (∑ j : Fin 2, (B j (B j u) + (2 : ℝ) • C j (B j u) + C j (C j H))) -
      metric H H • H)

omit [FiniteDimensional ℝ V] in
private theorem contDiff_startupHiggsActionPolynomial (metric : V →L[ℝ] V →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (startupHiggsActionPolynomial metric) := by
  unfold startupHiggsActionPolynomial
  dsimp only
  exact (ContDiff.sum fun j _ => by fun_prop).add (by fun_prop)

private noncomputable def startupHiggsPolynomial (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (z : StartupHiggsCoefficients 𝔤 V × (V × (D →L[ℝ] V))) : V :=
  startupHiggsActionPolynomial metric (startupHiggsActionCoefficients act z.1, z.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_startupHiggsPolynomial (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (metric : V →L[ℝ] V →L[ℝ] ℝ) : ContDiff ℝ ∞ (startupHiggsPolynomial act metric) :=
  (contDiff_startupHiggsActionPolynomial metric).comp
    (((contDiff_startupHiggsActionCoefficients act).comp contDiff_fst).prodMk contDiff_snd)

private noncomputable def startupHiggsCoefficients (S : YMHSetting n 𝔤 V)
    (p s w : ℝ) (B C : Torus2 → OneFormVal 𝔤) (L : Torus2 → V) (x : Torus2) :
    StartupHiggsCoefficients 𝔤 V :=
  (p • B x, p • C x, (p * p) • divFlat B x, p • L x,
    fun j => (p * s) • covD (higgsAct S) B j L x, w)

private theorem startupHiggsPolynomial_scale (S : YMHSetting n 𝔤 V)
    (p s w : ℝ) (hw : w * p = s) (B C : Torus2 → OneFormVal 𝔤)
    (L : Torus2 → V) (x : Torus2) (u : V) (du : D →L[ℝ] V) :
    startupHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (startupHiggsCoefficients S p s w B C L x, p • u, (p * s) • du) =
      (p * (p * s)) • startupHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (startupHiggsCoefficients S 1 1 1 B C L x, u, du) := by
  subst s
  simp only [startupHiggsPolynomial, startupHiggsActionPolynomial, startupHiggsActionCoefficients,
    startupHiggsCoefficients, PiLp.smul_apply,
    map_smul, one_mul, one_smul, smul_apply, ← smul_add, smul_smul, Fin.sum_univ_two, smul_sub]
  simp only [smul_add, smul_smul]
  module

private theorem startupHiggsPolynomial_eq_flatForce (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} {L : Torus2 → V}
    (hL : ContDiff ℝ 1 (L ∘ torusProj)) (J : torusC1Submodule V) (x : Torus2) :
    startupHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
        (startupHiggsCoefficients S 1 1 1 B C L x, J.1.1 x, J.1.2 x) =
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
  simp only [startupHiggsPolynomial, startupHiggsActionPolynomial, startupHiggsActionCoefficients,
    startupHiggsCoefficients, one_mul, one_smul, hj,
    shortTimeHiggsFlatForce, covLapFirstOrder, covLapZerothOrder,
    deterministicHiggsForce_eq_perturbation_sub_cube, deterministicHiggsPerturbation, hDL,
    higgsCube, divFlat, Fin.sum_univ_two, Pi.add_apply, add_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [show innerSL ℝ (L x + J.1.1 x) (L x + J.1.1 x) = ‖L x + J.1.1 x‖ ^ 2 from
    real_inner_self_eq_norm_sq _]
  simp only [map_add, add_apply, smul_add, two_smul]
  abel

private abbrev StartupHiggsPathJets (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  TorusJetFields V × TorusJetFields V

private theorem exists_startupHiggs_forceBounds {K : ℝ}
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) :
    ∃ M Q : ℝ, 0 ≤ M ∧ 0 ≤ Q ∧
      (∀ (a : StartupHiggsCoefficients 𝔤 V) (z : V × (D →L[ℝ] V)),
        ‖a‖ ≤ K → ‖z‖ ≤ K → ‖startupHiggsPolynomial act (innerSL ℝ) (a, z)‖ ≤ M) ∧
      ∀ (a : StartupHiggsCoefficients 𝔤 V) (z w : V × (D →L[ℝ] V)),
        ‖a‖ ≤ K → ‖z‖ ≤ K → ‖w‖ ≤ K →
        ‖startupHiggsPolynomial act (innerSL ℝ) (a, z) -
          startupHiggsPolynomial act (innerSL ℝ) (a, w)‖ ≤ Q * ‖z - w‖ := by
  let Ψ := startupHiggsPolynomial act (innerSL ℝ)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_startupHiggsPolynomial _ _
  let ball := Metric.closedBall (0 : StartupHiggsCoefficients 𝔤 V × (V × (D →L[ℝ] V))) K
  have hball : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hball.exists_bound_of_continuousOn hΨ.continuous.continuousOn
  obtain ⟨Q, hQ⟩ := hΨ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) hball
  have hmem (a : StartupHiggsCoefficients 𝔤 V) (z : V × (D →L[ℝ] V))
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
private theorem continuous_startupHiggs_weightedForce {T β : ℝ}
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) (bg : ℝ → Torus2 → StartupHiggsCoefficients 𝔤 V)
    (hbg : Continuous (fun q : Ioc (0 : ℝ) T × Torus2 => bg q.1 q.2)) :
    Continuous (fun q : (Ioc (0 : ℝ) T × StartupHiggsPathJets V) × Torus2 =>
      (q.1.1 : ℝ) ^ (-β) • startupHiggsPolynomial act (innerSL ℝ)
        (bg q.1.1 q.2, q.1.2.2.1 q.2, q.1.2.2.2 q.2)) := by
  let X := (Ioc (0 : ℝ) T × StartupHiggsPathJets V) × Torus2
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
  have hΨ := (contDiff_startupHiggsPolynomial act (innerSL ℝ)).continuous
  exact (ht.rpow_const (fun q => Or.inl q.1.1.2.1.ne')).smul
    (hΨ.comp (hcoeff.prodMk (hleft.prodMk hright)))

private theorem exists_startupHiggs_unweightedForceMap {T β K : ℝ} (hK : 1 ≤ K)
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) (bg : ℝ → Torus2 → StartupHiggsCoefficients 𝔤 V)
    (hbg : Continuous (fun q : Ioc (0 : ℝ) T × Torus2 => bg q.1 q.2))
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x, ‖bg t x‖ ≤ K) :
    ∃ A : ℝ × StartupHiggsPathJets V → C(Torus2, V) × C(Torus2, V),
      ∃ M Q : ℝ, 0 ≤ M ∧ 0 ≤ Q ∧ ContinuousOn A (Ioc 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β)) ∧
        (∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
          ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖) ∧
        ∀ t ∈ Ioc 0 T, ∀ z x, (A (t, z)).2 x = t ^ (-β) •
          startupHiggsPolynomial act (innerSL ℝ) (bg t x, z.2.1 x, z.2.2 x) := by
  let I := Ioc (0 : ℝ) T
  let Z := StartupHiggsPathJets V
  let X := V × (D →L[ℝ] V)
  let P := StartupHiggsCoefficients 𝔤 V
  let Ψ : P × X → V := startupHiggsPolynomial act (innerSL ℝ)
  obtain ⟨M, Q, hM, hQ, hval, hlip⟩ := exists_startupHiggs_forceBounds (K := K) act
  let ev (z : Z) (x : Torus2) : X := (z.2.1 x, z.2.2 x)
  have hev (z : Z) (x : Torus2) : ‖ev z x‖ ≤ ‖z‖ :=
    (max_le_max (z.2.1.norm_coe_le_norm x) (z.2.2.norm_coe_le_norm x)).trans (le_max_right _ _)
  let φ (q : (I × Z) × Torus2) := (q.1.1 : ℝ) ^ (-β) • Ψ (bg q.1.1 q.2, ev q.1.2 q.2)
  have hφ : Continuous φ := continuous_startupHiggs_weightedForce act bg hbg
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

private theorem exists_startupHiggs_boundedForce {P E : Type*}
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

private theorem exists_startupHiggs_mildCorrection {T β b γ M Q : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hβ : β < b) (hb : b < 1) (hγ : 0 ≤ γ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (A : ℝ × StartupHiggsPathJets V → C(Torus2, V) × C(Torus2, V))
    (hA : ContinuousOn A (Ioc 0 T ×ˢ univ))
    (hAn : ∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β))
    (hAl : ∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖A (t, z) - A (t, w)‖ ≤ (Q * t ^ (-β)) * ‖z - w‖) :
    ∃ U : Ioc 0 T, ∃ f : C(Icc 0 (U : ℝ), C(Torus2, V)),
      ∀ t ∈ Ioc 0 (U : ℝ), ∃ z : StartupHiggsPathJets V,
        ‖z‖ ≤ 1 ∧ z.2 = roughJetWeight γ t (roughFlatJetDuhamel U.2.1.le b f t) ∧
          roughHeatUnweight U.2.1.le b f t = (A (t, z)).2 := by
  have hN' := exists_startupHiggs_boundedForce
    (P := StartupHiggsPathJets V) (E := C(Torus2, V)) hT₁ hβ hM hQ A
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

private theorem contDiffOn_startupHiggsCoefficients (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {L : ℝ → Torus2 → V} {p s w : ℝ → ℝ}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Ioc 0 T)) (hs : ContDiffOn ℝ ∞ s (Ioc 0 T))
    (hw : ContDiffOn ℝ ∞ w (Ioc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D =>
      startupHiggsCoefficients S (p z.1) (s z.1) (w z.1) (B z.1) (C z.1) (L z.1) (torusProj z.2))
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

-- The right trace bounds the correction near zero. Compactness handles the rest of the slab.
private theorem exists_startupHiggs_connection_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {C : ℝ → Torus2 → E}
    (hT : 0 < T)
    (hC : ContinuousOn (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hTrace : HasUniformZeroInitialTrace T C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖C t x‖ ≤ M := by
  have hSmall : ∀ᶠ t in 𝓝[Ioc 0 T] (0 : ℝ), (⨆ x, ‖C t x‖ₑ) < (1 : ℝ≥0∞) :=
    hTrace.eventually (gt_mem_nhds (by norm_num))
  rw [nhdsWithin_Ioc_eq_nhdsGT hT] at hSmall
  obtain ⟨a, ha, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmall
  obtain ⟨M, hM, hfar⟩ := exists_bound_torusLift_slab (f := C) (a := a) (b := T)
    (hC.mono (prod_mono (fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩) Subset.rfl))
  refine ⟨max 1 M, zero_le_one.trans (le_max_left _ _), fun t ht x => ?_⟩
  by_cases hta : t < a
  · have hNorm : ‖C t x‖ₑ ≤ (1 : ℝ≥0∞) :=
      (le_iSup (fun y => ‖C t y‖ₑ) x).trans (hnear ⟨ht.1, hta⟩).le
    have hle : ‖C t x‖ ≤ 1 :=
      ENNReal.ofReal_le_ofReal_iff zero_le_one |>.mp (by simpa only [ofReal_norm,
        ENNReal.ofReal_one] using hNorm)
    exact hle.trans (le_max_left _ _)
  · exact (hfar _ ⟨le_of_not_gt hta, ht.2⟩ x).trans (le_max_right _ _)

private theorem exists_startupHiggs_weightedCoefficients_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {L : ℝ → Torus2 → V} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hCbound : ∃ MC : ℝ, 0 ≤ MC ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖C t x‖ ≤ MC)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖startupHiggsCoefficients S (t ^ (κ / 2)) (t ^ (1 / 2 : ℝ)) (t ^ ((1 - κ) / 2))
        (B t) (C t) (L t) x‖ ≤ K := by
  obtain ⟨M, hM₀, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  obtain ⟨NC, hNC, hCv⟩ := hCbound
  let NL := (deterministicContinuityNorm (higgsAct S) B T κ L).toReal
  have hNL : 0 ≤ NL := ENNReal.toReal_nonneg
  let K := 1 + M + NC + NL
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, fun t ht x => ?_⟩
  have hBs := hB.1.2.1.1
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
  simp only [startupHiggsCoefficients, Prod.norm_def, max_le_iff, norm_smul, Real.norm_of_nonneg
    (hp _), Real.norm_of_nonneg (mul_nonneg (hp _) (hp _))]
  refine ⟨hBt.trans ?_, ?_, ?_, hLv.trans ?_, ?_, ?_⟩
  · dsimp [K]; linarith
  · exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le
      (ht.2.trans hT₁) (by linarith))).trans (hCv t ht x)).trans (by dsimp [K]; linarith)
  · rw [← Real.rpow_add ht.1, show κ / 2 + κ / 2 = κ by ring]
    exact hD.trans (by dsimp [K]; linarith)
  · dsimp [K]; linarith
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hK)).2 fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hp _) (hp _)), ← Real.rpow_add ht.1,
      show κ / 2 + 1 / 2 = (1 + κ) / 2 by ring]
    exact (hLd j).trans (by dsimp [K]; linarith)
  · exact (Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by linarith)).trans hK

private theorem exists_startupHiggs_flatCorrection (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {L : ℝ → Torus2 → V} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hCbound : HasUniformZeroInitialTrace T C)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × D => L z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤) :
    ∃ b < 1, ∃ U : Ioc 0 T, ∃ f : C(Icc 0 (U : ℝ), C(Torus2, V)),
      let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel U.2.1.le b f t).1.1
      IsClassicalSolOn (fun t v x =>
        flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x)
        (Ioc 0 (U : ℝ)) R := by
  let β := 1 / 2 + κ
  let b := (1 + β) / 2
  have hβ : β < b := by dsimp [b, β]; linarith
  have hb : b < 1 := by dsimp [b, β]; linarith
  let p (t : ℝ) := t ^ (κ / 2)
  let s (t : ℝ) := t ^ (1 / 2 : ℝ)
  let w (t : ℝ) := t ^ ((1 - κ) / 2)
  let bg (t : ℝ) (x : Torus2) := startupHiggsCoefficients S (p t) (s t) (w t) (B t) (C t) (L t) x
  let raw (t : ℝ) := startupHiggsCoefficients S 1 1 1 (B t) (C t) (L t)
  let Ψ := startupHiggsPolynomial S.ρStar.toContinuousLinearMap (innerSL ℝ)
  have hBs := hB.1.2.1.1
  have hpow (a : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ a) (Ioc 0 T) :=
    fun _ ht => (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
  have hbg := contDiffOn_startupHiggsCoefficients S hBs hC hL (hpow (κ / 2)) (hpow (1 / 2))
    (hpow ((1 - κ) / 2))
  obtain ⟨K, hK, hKd⟩ := exists_startupHiggs_weightedCoefficients_bound S hκ hκ' hT hT₁ hB
    (exists_startupHiggs_connection_bound hT hC.continuousOn hCbound) hL hLfin
  obtain ⟨A, M, Q, hM₀, hQ₀, hA, hAn, hAl, hAp⟩ :=
    exists_startupHiggs_unweightedForceMap (β := β) hK S.ρStar.toContinuousLinearMap bg
      (continuous_torusLift_slab (f := bg) hbg.continuousOn) hKd
  obtain ⟨U, f, hFix⟩ := exists_startupHiggs_mildCorrection hT hT₁ hβ hb
    (by linarith : 0 ≤ κ / 2) hM₀ hQ₀ A hA hAn hAl
  let J (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
  have hSub : Ioc 0 (U : ℝ) ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right U.2.2) Subset.rfl
  have hraw := (contDiffOn_startupHiggsCoefficients S hBs hC hL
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
      startupHiggsPolynomial_scale S _ _ _ hs _ _ _ _ _ _
    rw [hScale, hβt, smul_smul, ← Real.rpow_add ht.1,
      neg_add_cancel, Real.rpow_zero, one_smul]
  let coeff (t : ℝ) (x : Torus2) := startupHiggsActionCoefficients S.ρStar.toContinuousLinearMap
    (raw t x)
  have hJ := isClassicalSolOn_shortTime_of_roughFlatJetDuhamel U.2.1 (U.2.2.trans hT₁) hb
    (startupHiggsActionPolynomial (innerSL ℝ)) (contDiff_startupHiggsActionPolynomial _) coeff
    ((contDiff_startupHiggsActionCoefficients _).comp_contDiffOn hraw) f hForce
  refine ⟨b, hb, U, f, hJ.1, ?_⟩
  intro t ht x
  refine (hJ.2 t ht x).congr_deriv (congrArg (flatLap (J t).1.1 x + ·) ?_)
  exact startupHiggsPolynomial_eq_flatForce S
    (contDiff_torusLift_slice (hL.of_le (by simp))
      (Ioc_subset_Ioc_right U.2.2 (interior_subset ht))) (J t) x

private theorem startupHiggs_lpTrace_add_correction {r U b : ℝ} (hr : 1 ≤ r) (hU : 0 < U)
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

private theorem isClassical_startupHiggs_add_correction (S : YMHSetting n 𝔤 V) {T : ℝ}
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

private theorem exists_startupHiggs_shortTime (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {Lreg : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hCbound : HasUniformZeroInitialTrace T C)
    (hreg : IsRegularLinearHiggs S r T B h₀ Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ U ∈ Ioc 0 T, ∃ h : ℝ → Torus2 → V, IsLargeHiggs S r U B C h₀ h := by
  have hBs := hB.1.2.1.1
  obtain ⟨b, hb, U, f, hR⟩ := exists_startupHiggs_flatCorrection S hκ hκ' hT hT₁ hB hC hCbound
    hreg.1.1 hLfin
  let J (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
  let R (t : ℝ) : Torus2 → V := (J t).1.1
  let H := Lreg + R
  let I := Ioc (0 : ℝ) (U : ℝ)
  have hI : I ⊆ Ioc 0 T := Ioc_subset_Ioc_right U.2.2
  have hsub : I ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ := prod_mono hI Subset.rfl
  have hL : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) I Lreg :=
    ⟨hreg.1.1.mono hsub, fun t ht x => hreg.1.2 t (interior_mono hI ht) x⟩
  have hcl := isClassical_startupHiggs_add_correction S (hBs.mono hsub) (hC.mono hsub) hL hR
  have htr : HasLpInitialTrace r (U : ℝ) Lreg h₀ :=
    ⟨hreg.2.1, hreg.2.2.mono_left (nhdsWithin_mono _ hI)⟩
  have htrace := startupHiggs_lpTrace_add_correction hr U.2.1 (U.2.2.trans hT₁) hb f htr
  exact ⟨U, U.2, H, hcl, htrace⟩

/-! ## Agreement at a positive restart -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem tendsto_startupHiggs_difference_energy {r T : ℝ} (hr : 2 ≤ r)
    {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : Tendsto (fun t => eLpNorm (h t - h₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0))
    (hh' : Tendsto (fun t => eLpNorm (h' t - h₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0))
    (hc : ∀ t ∈ Ioc 0 T, Continuous (h t - h' t)) :
    Tendsto (fun t => ∫ x, ‖h t x - h' t x‖ ^ 2) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  let q := ENNReal.ofReal r
  have hq : 2 ≤ q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr
  have hsum : Tendsto (fun t => eLpNorm (h t - h₀) q volume + eLpNorm (h' t - h₀) q volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using hh.add hh'
  have hqTrace : Tendsto (fun t => eLpNorm (h t - h' t) q volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun t => ?_)
    rw [← sub_sub_sub_cancel_right (h t) (h' t) h₀]
    exact eLpNorm_sub_le (one_le_two.trans hq)
  let M := (volume (univ : Set Torus2)) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hM : M ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal ((by norm_num : (0 : ℝ) ≤ 2).trans hr)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)
  have hbound : Tendsto (fun t => eLpNorm (h t - h' t) q volume * M)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hqTrace (Or.inr hM)
  have h₂Trace : Tendsto (fun t => eLpNorm (h t - h' t) 2 volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => zero_le) ?_
    exact Eventually.of_forall fun _ =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq (by norm_num)
  have hreal : Tendsto (fun t => (eLpNorm (h t - h' t) 2 volume).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₂Trace
  have hsq : Tendsto (fun t => (eLpNorm (h t - h' t) 2 volume).toReal ^ 2)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hreal.pow 2
  apply hsq.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem : MemLp (h t - h' t) 2 volume :=
    ((hc t ht).memLp_top_of_hasCompactSupport (.of_compactSpace _) volume).mono_exponent le_top
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

omit [FiniteDimensional ℝ V] in
private theorem startupHiggs_inner_cube_sub_nonneg (u v : V) :
    0 ≤ inner ℝ (higgsCube u - higgsCube v) (u - v) := by
  have hd : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
    rw [← real_inner_self_eq_norm_sq (u - v), inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h := mul_nonneg (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)) (sq_nonneg ‖u - v‖)
  rw [hd] at h
  simp only [higgsCube, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v]
  nlinarith only [h, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

private theorem hasDerivAt_startupHiggs_difference_sq (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : IsLargeHiggs S r T B C h₀ h) (hh' : IsLargeHiggs S r T B C h₀ h')
    {t : ℝ} (ht : t ∈ interior (Ioc 0 T)) (x : Torus2)
    (hA : ContDiff ℝ 1 ((B t + C t) ∘ torusProj)) :
    HasDerivAt (fun s => ‖h s x - h' s x‖ ^ 2)
      (2 * (inner ℝ (covLap (higgsAct S) (B t + C t) (h t - h' t) x) (h t x - h' t x) -
        inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (h t x - h' t x))) t := by
  have hs := interior_subset ht
  have h₂ : ContDiff ℝ 2 (h t ∘ torusProj) :=
    contDiff_torusLift_slice (hh.1.1.of_le (by simp)) hs
  have h₂' : ContDiff ℝ 2 (h' t ∘ torusProj) :=
    contDiff_torusLift_slice (hh'.1.1.of_le (by simp)) hs
  let w := h t x - h' t x
  let P := S.ρStar (backgroundCovDivergence S (B t) (C t) x)
  have hskew := S.inner_rhoStar_left (backgroundCovDivergence S (B t) (C t) x) w w
  have hzero : inner ℝ w (P w) = 0 := by
    change inner ℝ (P w) w = -inner ℝ w (P w) at hskew
    rw [real_inner_comm w (P w)] at hskew
    linarith
  have hd := (hh.1.2 t ht x).sub (hh'.1.2 t ht x)
  have hdiff : HasDerivAt (fun s => h s x - h' s x)
      (covLap (higgsAct S) (B t + C t) (h t - h' t) x - P w -
        (higgsCube (h t x) - higgsCube (h' t x))) t := by
    rw [covLap_sub_of_contDiff (higgsAct S) hA h₂ h₂', Pi.sub_apply]
    change HasDerivAt _ (_ - P (h t x - h' t x) - _) _
    rw [map_sub]
    convert hd using 1
    simp only [deterministicHiggsOperator, P]
    abel
  have hnorm := hdiff.norm_sq
  change HasDerivAt _ (2 * inner ℝ w (_ - P w - _)) t at hnorm
  rw [inner_sub_right, inner_sub_right, hzero, sub_zero,
    real_inner_comm (covLap (higgsAct S) (B t + C t) (h t - h' t) x) w,
    real_inner_comm (higgsCube (h t x) - higgsCube (h' t x)) w] at hnorm
  exact hnorm

private theorem antitoneOn_startupHiggs_difference_energy (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hA : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 ((B t + C t) ∘ torusProj))
    (hh : IsLargeHiggs S r T B C h₀ h) (hh' : IsLargeHiggs S r T B C h₀ h') :
    AntitoneOn (fun t => ∫ x, ‖h t x - h' t x‖ ^ 2) (Ioc 0 T) := by
  let w (t : ℝ) := h t - h' t
  have hw : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    hh.1.1.sub hh'.1.1
  have hcont := continuousOn_torus_integral (f := fun s x => ‖w s x‖ ^ 2)
    ((continuous_torusLift_slab hw.continuousOn).norm.pow 2)
  have hd (t : ℝ) (ht : t ∈ interior (Ioc 0 T)) :
      HasDerivAt (fun s => ∫ x, ‖w s x‖ ^ 2)
        (∫ x, deriv (fun s => ‖w s x‖ ^ 2) t) t := by
    have hw₁ : ContDiffOn ℝ 1
        (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
      hw.of_le (by simp)
    have hf : ContDiffOn ℝ 1
        (fun z : ℝ × (Fin 2 → ℝ) => ‖w z.1 (torusProj z.2)‖ ^ 2) (Ioo 0 T ×ˢ univ) :=
      (hw₁.norm_sq ℝ).mono fun _ hz => ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩
    have h := hasDerivAt_torus_integral_rpow_of_contDiffOn le_rfl
      (f := fun s x => ‖w s x‖ ^ 2) hf (by rwa [interior_Ioc] at ht)
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using h
  change AntitoneOn (fun t => ∫ x, ‖w t x‖ ^ 2) (Ioc 0 T)
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 T) hcont
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  have hAt := hA t ht'
  have hwt : ContDiff ℝ 2 (w t ∘ torusProj) :=
    contDiff_torusLift_slice (hw.of_le (by simp)) ht'
  have hLap := integral_inner_covLap_nonpos (higgsAct S) S.inner_rhoStar_left hAt hwt
  have hwc := torusProj_isOpenQuotientMap.continuous_comp_iff.mp hwt.continuous
  have hlc : Continuous (covLap (higgsAct S) (B t + C t) (w t)) := by
    apply torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    apply (contDiff_covLap_comp_torusProj (higgsAct S) (m := 0) hAt ?_).continuous
    simpa only [zero_add, one_add_one_eq_two] using hwt
  have hhc := torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    (contDiff_torusLift_slice hh.1.1 ht').continuous
  have hhc' := torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    (contDiff_torusLift_slice hh'.1.1 ht').continuous
  have hCube : Continuous (fun x => higgsCube (h t x) - higgsCube (h' t x)) :=
    (hhc.norm.pow 2 |>.smul hhc).sub (hhc'.norm.pow 2 |>.smul hhc')
  have hCube_nonneg : 0 ≤ ∫ x, inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (w t x) :=
    integral_nonneg fun x => startupHiggs_inner_cube_sub_nonneg (h t x) (h' t x)
  rw [(hd t ht).deriv]
  have hRate (x : Torus2) := (hasDerivAt_startupHiggs_difference_sq S hh hh' ht x hAt).deriv
  change (∫ x : Torus2, deriv (fun s => ‖h s x - h' s x‖ ^ 2) t) ≤ 0
  simp_rw [hRate]
  change (∫ x, 2 * (inner ℝ (covLap (higgsAct S) (B t + C t) (w t) x) (w t x) -
    inner ℝ (higgsCube (h t x) - higgsCube (h' t x)) (w t x))) ≤ 0
  rw [integral_const_mul, integral_sub (integrable_torus_of_continuous (hlc.inner hwc))
    (integrable_torus_of_continuous (hCube.inner hwc))]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hLap.trans hCube_nonneg))

private theorem startupHiggs_eqOn_of_lp_trace (S : YMHSetting n 𝔤 V) {r T : ℝ}
    (hr : 2 ≤ r) (hT : 0 < T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h h' : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hA : ∀ s ∈ Ioc 0 T, ContDiff ℝ 1 ((B s + C s) ∘ torusProj))
    (hh : IsLargeHiggs S r T B C h₀ h) (hh' : IsLargeHiggs S r T B C h₀ h') :
    EqOn h h' (Ioc 0 T) := by
  intro t ht
  have hc (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (h s - h' s) :=
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp
      (contDiff_torusLift_slice (f := fun t => h t - h' t)
        (hh.1.1.sub hh'.1.1) hs).continuous
  have hAnti := antitoneOn_startupHiggs_difference_energy S hA hh hh'
  have hlim := tendsto_startupHiggs_difference_energy hr hh.2.2 hh'.2.2 hc
  have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hT]
    infer_instance
  have hle : (∫ x, ‖h t x - h' t x‖ ^ 2) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.1)] with s hs hst
    exact hAnti hs ht hst.le
  have hn : Continuous (fun x => ‖h t x - h' t x‖ ^ 2) := (hc t ht).norm.pow 2
  have hzero := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_torus_of_continuous hn)).mp hzero
  have heq := (hn.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hae
  funext x
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp (congrFun heq x)))

private theorem startupHiggs_classical_translate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun s => L (a + s)) (Ioc 0 (b - a)) u) :
    IsClassicalSolOn L (Ioc a b) (fun t => u (t - a)) := by
  refine ⟨hu.1.comp (f := fun q : ℝ × (Fin 2 → ℝ) => (q.1 - a, q.2)) ?_ ?_, ?_⟩
  · exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
  · intro q hq
    exact ⟨⟨sub_pos.mpr hq.1.1, sub_le_sub_right hq.1.2 a⟩, hq.2⟩
  · intro t ht x
    rw [interior_Ioc] at ht
    have ht' : t - a ∈ interior (Ioc 0 (b - a)) := by
      rw [interior_Ioc]
      exact ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 a⟩
    have h := HasDerivAt.comp_sub_const t a (hu.2 (t - a) ht' x)
    change HasDerivAt (fun r => u (r - a) x) (L (a + (t - a)) (u (t - a)) x) t at h
    have he : a + (t - a) = t := by ring
    rw [he] at h
    exact h
private theorem startupHiggs_classical_of_agreeing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a U b : ℝ}
    (haU : a < U)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u u₁ u₂ : ℝ → Torus2 → E}
    (h₁ : IsClassicalSolOn L (Ioc 0 U) u₁) (h₂ : IsClassicalSolOn L (Ioc a b) u₂)
    (hu₁ : EqOn u u₁ (Ioc 0 U)) (hu₂ : EqOn u u₂ (Ioc a b)) :
    IsClassicalSolOn L (Ioc 0 b) u := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hzU : z.1 < U
    · refine ⟨Iio U ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hzU, mem_univ _⟩, ?_⟩
      exact h₁.1.congr_mono
        (fun y hy => congrFun (hu₁ ⟨hy.1.1.1, hy.2.1.le⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.1.1.1, hy.2.1.le⟩, hy.1.2⟩)
    · have haz : a < z.1 := haU.trans_le (le_of_not_gt hzU)
      refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨haz, mem_univ _⟩, ?_⟩
      exact h₂.1.congr_mono (fun y hy => congrFun (hu₂ ⟨hy.2.1, hy.1.1.2⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.2.1, hy.1.1.2⟩, hy.1.2⟩)
  · intro t ht x
    rw [interior_Ioc] at ht
    by_cases htU : t < U
    · have ht₁ : t ∈ Ioo 0 U := ⟨ht.1, htU⟩
      rw [hu₁ (Ioo_subset_Ioc_self ht₁)]
      refine (h₁.2 t (by simpa only [interior_Ioc] using ht₁) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2] with s hs
      exact congrFun (hu₁ (Ioo_subset_Ioc_self hs)) x
    · have ht₂ : t ∈ Ioo a b := ⟨haU.trans_le (le_of_not_gt htU), ht.2⟩
      rw [hu₂ (Ioo_subset_Ioc_self ht₂)]
      refine (h₂.2 t (by simpa only [interior_Ioc] using ht₂) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₂.1 ht₂.2] with s hs
      exact congrFun (hu₂ (Ioo_subset_Ioc_self hs)) x

/-! ## Restart on a closed positive slab -/

private theorem startupHiggs_classical_shift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a U : ℝ} (ha : 0 < a)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn L (Ioc 0 U) u) :
    IsClassicalSolOn (fun t => L (a + t)) (Ioc 0 (U - a)) (fun t => u (a + t)) := by
  refine ⟨hu.1.comp (f := fun z : ℝ × D => (a + z.1, z.2)) (by fun_prop) ?_, ?_⟩
  · exact fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  · intro t ht x
    rw [interior_Ioc] at ht
    have ht' : a + t ∈ interior (Ioc 0 U) := by
      rw [interior_Ioc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [Function.comp_def, one_smul] using
      (hu.2 (a + t) ht' x).scomp t ((hasDerivAt_id t).const_add a)

private theorem startupHiggs_background_shift (S : YMHSetting n 𝔤 V)
    {κ T a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (haT : a < T)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ B₁ : TestDual (OneFormVal 𝔤),
      IsDeterministicBackground S κ (T - a) B₁ (fun t => B (a + t)) := by
  obtain ⟨_, hFlow, A, hA, _, hRep⟩ := hB.1
  have hmap : MapsTo (fun t : ℝ => a + t) (Icc 0 (T - a)) (Icc 0 T) :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 (T - a)) : a + t ∈ Ioc 0 T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFlow' : IsClassicalSolOn (fun _ u x => -covDivCurvature S u x) (Ioc 0 T) B := hFlow
  refine ⟨A a, ⟨sub_pos.mpr haT, startupHiggs_classical_shift ha hFlow',
    ⟨fun t => A (a + t), ⟨fun t ht => hA.1 _ (hmap ht), ?_⟩, by simp, ?_⟩⟩, ?_, ?_⟩
  · intro t ht
    exact (hA.2 _ (hmap ht)).comp
      ((continuous_const.add continuous_id).continuousWithinAt.tendsto_nhdsWithin hmap)
  · exact fun t ht => hRep _ (hpos t ht)
  · refine lt_of_le_of_lt (iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_) hB.2.1
    have hw : t ^ ((1 + κ) / 2) ≤ (a + t) ^ ((1 + κ) / 2) :=
      Real.rpow_le_rpow ht.1.le (by linarith) (by linarith)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl).trans <|
      le_iSup_of_le (a + t) (le_iSup_of_le (hpos t ht) (le_iSup
        (fun y => ENNReal.ofReal ((a + t) ^ ((1 + κ) / 2)) *
          ‖curvature S (B (a + t)) y 0 1‖ₑ) x))
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hB.2.2
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hw : t ^ (1 + κ / 2) ≤ (a + t) ^ (1 + κ / 2) :=
      Real.rpow_le_rpow ht.1.le (by linarith) (by linarith)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl).trans <|
      le_iSup_of_le (a + t) (le_iSup_of_le (hpos t ht) (le_iSup
        (fun y => ENNReal.ofReal ((a + t) ^ (1 + κ / 2)) *
          ‖covD S.bracket (B (a + t)) i (fun z => curvature S (B (a + t)) z 0 1) y‖ₑ) x))

private theorem startupHiggs_connection_norm_of_closed_slab {U : ℝ} (hU : 0 < U)
    (hU₁ : U ≤ 1) (bracket : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤)
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × D => B z.1 (torusProj z.2)) (Icc 0 U ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × D => C z.1 (torusProj z.2)) (Icc 0 U ×ˢ univ)) :
    deterministicContinuityNorm (oneFormAct bracket) B U 0 C < ⊤ := by
  let act := oneFormAct bracket
  have hsub : Ioc 0 U ×ˢ (univ : Set D) ⊆ Icc 0 U ×ˢ univ :=
    prod_mono Ioc_subset_Icc_self Subset.rfl
  refine (deterministicContinuityNorm_compare_pointwise_jets (a := 0) act hU
    (hB.mono hsub) (hC.mono hsub)).2.trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
  apply lt_top_iff_ne_top.mpr
  refine iSup_ne_top fun j => ?_
  let f (t : ℝ) (x : Torus2) := deterministicForceJetSize act (B t) (C t) x j
  have hf : ContinuousOn (fun z : ℝ × D => f z.1 (torusProj z.2)) (Icc 0 U ×ˢ univ) := by
    unfold f deterministicForceJetSize
    generalize covariantDerivativeWords (j : ℕ) = words
    induction words with
    | nil => exact continuousOn_const
    | cons w ws ih =>
      exact (contDiffOn_covariantDerivativeWord act hU hB hC w).continuousOn.norm.add ih
  obtain ⟨M, _, hM⟩ := exists_bound_torusLift_slab (f := f) hf
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) <|
    iSup_le fun t => iSup_le fun ht => iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
  have hpow : t ^ ((((j : ℕ) : ℝ) + 0) / 2) ≤ 1 :=
    Real.rpow_le_one ht.1.le (ht.2.trans hU₁) (by positivity)
  exact (mul_le_of_le_one_left
    (by
      unfold deterministicForceJetSize
      exact List.sum_nonneg fun _ h => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
        exact norm_nonneg _) hpow).trans ((le_abs_self _).trans (hM t (Ioc_subset_Icc_self ht) x))

private theorem startupHiggs_lp_trace_of_closed_slab {U r : ℝ} (hU : 0 < U)
    {u : ℝ → Torus2 → V}
    (hu : ContinuousOn (fun z : ℝ × D => u z.1 (torusProj z.2)) (Icc 0 U ×ˢ univ)) :
    HasLpInitialTrace r U u (u 0) := by
  let g : C(Icc 0 U × Torus2, V) := ⟨_, continuous_torusLift_slab hu⟩
  let F := IccExtend hU.le g.curry
  have hF : Continuous F := g.curry.continuous.Icc_extend'
  have heq (t : ℝ) (ht : t ∈ Icc 0 U) : (F t : Torus2 → V) = u t := by
    rw [show F t = g.curry ⟨t, ht⟩ from IccExtend_of_mem hU.le _ ht]
    rfl
  let p := ENNReal.ofReal r
  let m := volume (univ : Set Torus2) ^ p.toReal⁻¹
  have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (measure_ne_top _ _)
  have htend : Tendsto (fun t => m * ENNReal.ofReal ‖F t - F 0‖)
      (𝓝[Ioc 0 U] (0 : ℝ)) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (((hF.sub (continuous_const (y := F 0))).norm.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioc 0 U)))
    change Tendsto (fun t => ENNReal.ofReal ‖F t - F 0‖)
      (𝓝[Ioc 0 U] (0 : ℝ)) (𝓝 (ENNReal.ofReal ‖F 0 - F 0‖)) at h
    rw [sub_self, norm_zero, ENNReal.ofReal_zero] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hm)
  have hzero : 0 ∈ Icc 0 U := ⟨le_rfl, hU.le⟩
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (.of_forall fun _ => zero_le) ?_⟩
  · rw [← heq 0 hzero]
    have hmem := (F 0).continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) volume
    exact hmem.mono_exponent le_top
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← heq t (Ioc_subset_Icc_self ht), ← heq 0 hzero]
    exact eLpNorm_le_of_ae_bound (F t - F 0).continuous.aestronglyMeasurable
      (.of_forall (F t - F 0).norm_coe_le_norm)

private theorem exists_startupHiggs_regular_linear (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {D₀ : TestDual V} {h₀ : Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r < κ / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hB : IsDeterministicBackground S κ T B₀ B)
    (hh₀ : MemLp h₀ (ENNReal.ofReal r) volume) (hD₀ : IsRepresentedBy D₀ h₀) :
    ∃ L : ℝ → Torus2 → V, IsCovHeatPropagation (higgsAct S) κ T B D₀ L ∧
      IsRegularLinearHiggs S r T B h₀ L ∧
      deterministicContinuityNorm (higgsAct S) B T κ L < ⊤ := by
  obtain ⟨_, L, hL, hreg⟩ :=
    exists_regularLinearHiggs_with_covHeatPropagation S hκ hκ' hr hκr hT hT₁ hB hh₀ hD₀
  obtain ⟨K, _, hNorm⟩ := exists_regularLinearHiggsContinuityNorm_le S
  obtain ⟨hCurv, _⟩ := deterministicBackground_losses_lt_top S (C₀ := 0) hκ hκ' hT hT₁ hB
  refine ⟨L, hL, hreg, (hNorm hκ hκ' hr hκr.le hT hT₁ hB hh₀ hD₀ hL).trans_lt ?_⟩
  have hBase := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCurv 1⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top hBase)) ENNReal.ofReal_lt_top) hh₀.eLpNorm_lt_top

private theorem exists_startupHiggs_extension (S : YMHSetting n 𝔤 V)
    {κ r T U : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 4 ≤ r) (hκr : 1 / r < κ / 2)
    (hT₁ : T ≤ 1) (hU : U ∈ Ioc 0 T)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {u : ℝ → Torus2 → V}
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × D => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hu : IsLargeHiggs S r U B C h₀ u) :
    ∃ h : ℝ → Torus2 → V, IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ := by
  classical
  let a := U / 2
  have ha : 0 < a := half_pos hU.1
  have haU : a < U := half_lt_self hU.1
  have haT := haU.trans_le hU.2
  have hTa : 0 < T - a := sub_pos.mpr haT
  have hTa₁ : T - a ≤ 1 := by linarith
  -- Moving the initial time to a makes both coefficients smooth up to the initial slice.
  let Bs (t : ℝ) := B (a + t)
  let Cs (t : ℝ) := C (a + t)
  let us (t : ℝ) := u (a + t)
  have hshift {b : ℝ} :
      MapsTo (fun z : ℝ × D => (a + z.1, z.2)) (Icc 0 (b - a) ×ˢ univ) (Ioc 0 b ×ˢ univ) :=
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × D => (a + z.1, z.2)) := by fun_prop
  have hBs := hB.1.2.1.1.comp hsmooth.contDiffOn (hshift (b := T))
  have hCs := hC.comp hsmooth.contDiffOn (hshift (b := T))
  have hus := hu.1.1.comp hsmooth.contDiffOn (hshift (b := U))
  obtain ⟨B₁, hB₁⟩ := startupHiggs_background_shift S hκ ha haT hB
  have hCfin := startupHiggs_connection_norm_of_closed_slab hTa hTa₁ S.bracket
    (B := Bs) (C := Cs) hBs hCs
  have htrace : HasLpInitialTrace r (U - a) us (u a) := by
    simpa only [us, add_zero] using startupHiggs_lp_trace_of_closed_slab (r := r)
      (u := us) (sub_pos.mpr haU) hus.continuousOn
  let Ua : C(Torus2, V) := ⟨u a, torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    (contDiff_torusLift_slice hu.1.1 (show a ∈ Ioc 0 U from ⟨ha, haU.le⟩)).continuous⟩
  obtain ⟨L, hL, hreg, hLfin⟩ := exists_startupHiggs_regular_linear S hκ hκ' (by linarith) hκr
    hTa hTa₁ hB₁ htrace.1 (isRepresentedBy_torusContinuousTestDual Ua)
  obtain ⟨v, _, hv, _⟩ := exists_largeHiggs_of_finite_connectionContinuityNorm S hκ hκ' hr hκr
    hTa hTa₁ hB₁ (hCs.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)) hCfin hL hreg hLfin
  have hsub : Ioc 0 (U - a) ⊆ Ioc 0 (T - a) :=
    Ioc_subset_Ioc_right (sub_le_sub_right hU.2 _)
  have hvSub : IsLargeHiggs S r (U - a) Bs Cs (u a) v :=
    ⟨⟨hv.1.1.mono (prod_mono hsub Subset.rfl), fun t ht => hv.1.2 t (interior_mono hsub ht)⟩,
      hv.2.1, hv.2.2.mono_left (nhdsWithin_mono _ hsub)⟩
  have huShift : IsLargeHiggs S r (U - a) Bs Cs (u a) us :=
    ⟨startupHiggs_classical_shift ha hu.1, htrace⟩
  have hagree := startupHiggs_eqOn_of_lp_trace S (by linarith) (sub_pos.mpr haU)
    (B := Bs) (C := Cs) (fun t ht => by
      have hs : ContDiff ℝ (⊤ : ℕ∞) ((Bs t + Cs t) ∘ torusProj) :=
        contDiff_torusLift_slice (f := Bs + Cs) (hBs.add hCs) (Ioc_subset_Icc_self (hsub ht))
      exact hs.of_le (by simp))
    huShift hvSub
  let w (t : ℝ) := if t ≤ a then u t else v (t - a)
  have hw₁ : EqOn w u (Ioc 0 U) := by
    intro t ht
    by_cases hta : t ≤ a
    · exact ite_eq_left hta
    · have he := hagree (show t - a ∈ Ioc 0 (U - a) from
        ⟨sub_pos.mpr (lt_of_not_ge hta), sub_le_sub_right ht.2 a⟩)
      have ht' : a + (t - a) = t := by ring
      rw [show w t = v (t - a) from ite_eq_right hta]
      simpa only [us, ht'] using he.symm
  have hw₂ : EqOn w (fun t => v (t - a)) (Ioc a T) :=
    fun t ht => ite_eq_right ht.1.not_ge
  let h := Function.update w 0 h₀
  have hh₁ : EqOn h u (Ioc 0 U) := fun _ ht =>
    (Function.update_of_ne ht.1.ne' _ _).trans (hw₁ ht)
  have hh₂ : EqOn h (fun t => v (t - a)) (Ioc a T) := fun _ ht =>
    (Function.update_of_ne (ha.trans ht.1).ne' _ _).trans (hw₂ ht)
  refine ⟨h, ⟨startupHiggs_classical_of_agreeing haU hu.1
    (startupHiggs_classical_translate hv.1) hh₁ hh₂, hu.2.1, ?_⟩,
    Function.update_self _ _ _⟩
  have hT := hU.1.trans_le hU.2
  rw [nhdsWithin_Ioc_eq_nhdsGT hT, ← nhdsWithin_Ioc_eq_nhdsGT hU.1]
  refine hu.2.2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hh₁ ht]

/-- Internal (S1). `sec:higgsdet_estimates#smooth-remainder-split`, `e:shiggsdet_eq` (L6745–6749).
Default text (Q3 (a)). -/
theorem exists_largeHiggs_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        ∃ h : ℝ → Torus2 → V, IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ := by
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hNear] with ϰ hϰ
  intro κ r
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hInv : 1 / r = κ ^ 2 := by
    dsimp only [r, κ]
    rw [one_div, rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  have hr₀ : 0 < r := zpow_pos hϰ.1 _
  have hκr : 1 / r < κ / 2 := by rw [hInv]; nlinarith [mul_pos hκ (sub_pos.mpr hκ')]
  have hr : 4 ≤ r := by
    have hi : 1 / r ≤ 1 / 4 := hκr.le.trans (by linarith)
    exact (one_div_le_one_div hr₀ (by norm_num : (0 : ℝ) < 4)).mp hi
  intro T hT hT₁ B₀ B C H H₀ Hrough₀ h₀ hB hSol hSplit
  have hr₁ : 1 ≤ r := by linarith
  obtain ⟨L, _, hL, hLfin⟩ := exists_startupHiggs_regular_linear S hκ hκ' hr₁ hκr hT hT₁
    hB hSplit.1 hSplit.2.1
  obtain ⟨U, hU, u, hu⟩ := exists_startupHiggs_shortTime S hκ hκ' hr₁ hT hT₁ hB
    hSol.2.1.1 hSol.2.2.2.1 hL hLfin
  exact exists_startupHiggs_extension S hκ hκ' hr hκr hT₁ hU hB hSol.2.1.1 hu

end YangMillsGlobal.Proofs

end
