/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance

import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughPropagationUniqueness
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.InvNorm.GaugeCovarianceHiggs
import YangMillsGlobal.InvNorm.RelativeGaugeComparison
import YangMillsGlobal.InvNorm.RelativeGaugeConnection
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus

/-!
# Smooth restart identification and covariant heat transport

Internal identification of the selected rough restart gauge and transport of the
three heat propagations and their norms in `Yang-Mills_Global.tex` L7220–7225.
-/

public section

open Filter MeasureTheory Set YangMillsGlobal.Proofs.RoughDeTurckResearch
open scoped ContDiff ENNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Internal. Generator agreement on smooth slices preserves the propagation predicate. -/
private theorem restart_propagation_congr {κ T : ℝ} {u₀ : TestDual E}
    {u : ℝ → Torus2 → E} {L L' : ℝ → (Torus2 → E) → Torus2 → E}
    (hu : IsPropagationFrom L κ T u₀ u)
    (hL : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) →
      ∀ x, L t f x = L' t f x) : IsPropagationFrom L' κ T u₀ u := by
  refine ⟨⟨hu.1.1, fun t ht x => ?_⟩, hu.2⟩
  rw [← hL t (interior_subset ht) (u t)
    ((contDiff_torusLift_slice hu.1.1 (interior_subset ht)).of_le (by simp)) x]
  exact hu.1.2 t ht x

/-- Internal. Smoothness on the closed positive subslabs gives smoothness up to the final face. -/
private theorem restart_posSlab_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : ℝ × (Fin 2 → ℝ) → F}
    (h : ∀ a, 0 < a → a < T → ContDiffOn ℝ ∞ f (Icc a T ×ˢ univ)) :
    ContDiffOn ℝ ∞ f (Ioc 0 T ×ˢ univ) := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := exists_between hp.1.1
  have hOpen : IsOpen {q : ℝ × (Fin 2 → ℝ) | a < q.1} :=
    isOpen_lt continuous_const continuous_fst
  refine (contDiffWithinAt_inter (hOpen.mem_nhds hap)).mp ?_
  exact (h a ha (hap.trans_le hp.1.2) p ⟨⟨hap.le, hp.1.2⟩, hp.2⟩).mono
    (fun _ hq => ⟨⟨hq.2.le, hq.1.1.2⟩, hq.1.2⟩)

/-- Internal. Curvature-free propagation on an initial-class background for a linear action. -/
theorem restart_existsUnique_covHeatPropagation (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : IsInitialClassFlow S κ T A₀ A) {u₀ : TestDual E}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    (∃ u, IsCovHeatPropagation act κ T A u₀ u) ∧
      ∀ u v, IsCovHeatPropagation act κ T A u₀ u →
        IsCovHeatPropagation act κ T A u₀ v → EqOn u v (Ioc 0 T) := by
  let a := act.toContinuousBilinearMap
  let D j t := covLapFirstOrder a (A t) j
  let c t := covLapDivergencePotential a (A t)
  have hFlow : IsYMFlowOn S (Ioc 0 T) A := hA.1.2.1
  have hD (j : Fin 2) : ContDiffOn ℝ ∞
      (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) :=
    contDiffOn_covLapFirstOrder_lift a hFlow.1 j
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
    apply restart_posSlab_smooth
    intro b hb hbT
    have hSub : Icc b T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ ht => ⟨hb.trans_le ht.1, ht.2⟩) Subset.rfl
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapZerothOrder_lift a hbT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using
        ((contDiffOn_infty.mp hFlow.1) k.succ).mono hSub)
    have hPart (j : Fin 2) := contDiffOn_torusPartial_lift hbT
      (f := D j) (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using ((contDiffOn_infty.mp (hD j)) k.succ).mono hSub)
      j
    simpa only [c, covLapDivergencePotential, D, Fin.sum_univ_two] using
      hZ.sub ((hPart 0).add (hPart 1))
  obtain ⟨C, hC, hBound⟩ :=
    exists_weighted_covLapDivergenceCoefficients a hκ hA.1.1 hFlow hA.2.2
  have unweight {t e r : ℝ} (ht : 0 < t) (h : t ^ e * r ≤ C) :
      r ≤ C * t ^ (-e) := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
    exact h
  have hND j t (ht : t ∈ Ioc 0 T) x :
      ‖D j t x‖ ≤ C * t ^ (-(κ / 2)) := unweight ht.1 ((hBound t ht x).1 j)
  have hNc t (ht : t ∈ Ioc 0 T) x :
      ‖c t x‖ ≤ C * t ^ (-κ) := unweight ht.1 (hBound t ht x).2
  have hL t (ht : t ∈ Ioc 0 T) (f : Torus2 → E) (hf : ContDiff ℝ 2 (f ∘ torusProj)) x :
      torusDivergenceHeatOperator D c t f x = covLap act (A t) f x := by
    have hs := contDiff_torusLift_slice (f := A) hFlow.1 ht
    have ha : (ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap = act := by
      ext X Y
      exact act.toContinuousBilinearMap_apply X Y
    simpa only [torusDivergenceHeatOperator, D, c, covLapDivergencePotential, sub_add_cancel,
      Finset.sum_add_distrib, add_assoc, ha] using
      (covLap_eq_sum_torusPartial_add a (hs.of_le (by simp)) hf x).symm
  have hδκ : κ + κ / 2 < 1 := by linarith
  obtain ⟨u, hu⟩ := exists_isPropagationFrom_torusDivergenceHeatOperator hκ hκ' hA.1.1
    hκ.le hδκ hC hu₀ D c hD hc hND hNc
  refine ⟨⟨u, restart_propagation_congr hu hL⟩, fun v w hv hw => ?_⟩
  have hRev t ht f hf x := (hL t ht f hf x).symm
  exact eqOn_isPropagationFrom_torusDivergenceHeatOperator hκ hκ' hA.1.1
    hκ.le hδκ hC D c hD hc hND hNc
    (restart_propagation_congr hv hRev) (restart_propagation_congr hw hRev)

/-- Internal. Extend the positive-time representatives by their little Hölder trace. -/
private theorem restart_trace_extension {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {u : ℝ → Torus2 → E} {u₀ : TestDual E}
    (hu : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (hlim : Tendsto (fun t => negHolderNorm (-κ)
      (u₀ - torusContinuousTestDual (roughDeTurckPathSlice u t))) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := roughDeTurckPathSlice u
  let W t := if t = 0 then u₀ else torusContinuousTestDual (F t)
  have hF : ContinuousOn F (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let H : C(Ioc (0 : ℝ) T × Torus2, E) := ⟨_, continuous_torusLift_slab hu.continuousOn⟩
    exact H.curry.continuous.congr fun s =>
      ContinuousMap.ext fun x => (roughDeTurckPathSlice_apply (H.curry s).continuous x).symm
  have hW t (ht : 0 < t) : W t = torusContinuousTestDual (F t) := ite_eq_right ht.ne'
  have hW₀ : W 0 = u₀ := ite_eq_left rfl
  have hα : -κ < 0 := neg_neg_of_pos hκ
  refine ⟨W, ⟨fun t ht => ?_, fun t ht => ?_⟩, hW₀, fun t ht => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | ht₀
    · rwa [hW₀]
    · rw [hW t ht₀]
      exact torusContinuousTestDual_mem_negHolderSpace hα _
  · rcases ht.1.eq_or_lt with rfl | ht₀
    · rw [hW₀, ← Ioc_insert_left hT.le, nhdsWithin_insert, tendsto_sup, tendsto_pure_left]
      refine ⟨fun s hs => ?_, hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr => ?_)⟩
      · have hZero : negHolderNorm (-κ) (0 : TestDual E) = 0 := by
          simpa using (isRepresentedBy_torusContinuousTestDual
            (0 : C(Torus2, E))).negHolderNorm_le hα 0
        rw [hW₀, sub_self, hZero]
        exact mem_of_mem_nhds hs
      · dsimp only
        rw [hW r hr.1, ← negHolderNorm_neg (-κ) (torusContinuousTestDual (F r) - u₀), neg_sub]
    · have hl : Ioc 0 T ∈ 𝓝[Icc 0 T] t :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht₀, fun _ hs => ⟨hs.1, hs.2.2⟩⟩
      have hFc := (hF t ⟨ht₀, ht.2⟩).mono_of_mem_nhdsWithin hl
      have h := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hFc.tendsto
        (fun s => isRepresentedBy_torusContinuousTestDual (F s))
        (isRepresentedBy_torusContinuousTestDual (F t))
      exact h.congr' (eventually_of_mem hl fun s hs => by
        dsimp only
        rw [hW s hs.1, hW t ht₀])
  · rw [hW t ht.1]
    have hEq : ⇑(F t) = u t := funext (roughDeTurckPathSlice_apply
      (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hu ht).continuous))
    simpa only [hEq] using isRepresentedBy_torusContinuousTestDual (F t)

end Propagation

variable (S : YMHSetting n 𝔤 V)

/-- Internal. Transport the adjoint propagation predicate using spatial generator covariance. -/
private theorem restart_adjoint_propagation {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ g u₀ w₀)
    (hw₀ : w₀ ∈ negHolderSpace (-κ))
    {u : ℝ → Torus2 → OneFormVal 𝔤}
    {L L' : ℝ → (Torus2 → OneFormVal 𝔤) → Torus2 → OneFormVal 𝔤}
    (hu : IsPropagationFrom L κ T u₀ u)
    (hCov : ∀ t ∈ Ioc 0 T, ∀ x,
      L' t (fun y => adjointOneFormOperator S (g y) (u t y)) x =
        adjointOneFormOperator S (g x) (L t (u t) x)) :
    IsPropagationFrom L' κ T w₀ (fun t x => adjointOneFormOperator S (g x) (u t x)) := by
  let w (t : ℝ) (x : Torus2) := adjointOneFormOperator S (g x) (u t x)
  have hg' : ContDiffOn ℝ ∞
      (fun q : ℝ × (Fin 2 → ℝ) => gaugeMatrix S g (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    (hg.comp contDiff_snd).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) :=
    contDiffOn_adjointOneForm_lift S (g := fun _ => g) hg' hu.1.1
  have hClass : IsClassicalSolOn L' (Ioc 0 T) w := by
    refine ⟨hs, fun t ht x => ?_⟩
    rw [hCov t (interior_subset ht) x]
    exact (adjointOneFormOperator S (g x)).hasFDerivAt.comp_hasDerivAt t (hu.1.2 t ht x)
  obtain ⟨W, hW, hW₀, hWRep⟩ := hu.2.1
  let Z t := torusContinuousTestDual (roughDeTurckPathSlice w t)
  have hTrace : Tendsto (fun t => negHolderNorm (-κ) (w₀ - Z t)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hx).2
    let y (m : ℕ) : ℝ := x (m + N)
    have hy (m : ℕ) : y m ∈ Ioc 0 T := hN (m + N) (Nat.le_add_left N m)
    have hyl : Tendsto y atTop (𝓝[Ioc 0 T] 0) := hx.comp (tendsto_add_atTop_nat N)
    let q (m : ℕ) := roughDeTurckPathSlice u (y m)
    have hq (m : ℕ) : ⇑(q m) = u (y m) := funext (roughDeTurckPathSlice_apply
      (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hu.1.1 (hy m)).continuous))
    have hRep (m : ℕ) : IsRepresentedBy (Z (y m)) (w (y m)) := by
      have he : ⇑(roughDeTurckPathSlice w (y m)) = w (y m) :=
        funext (roughDeTurckPathSlice_apply (continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice hs (hy m)).continuous))
      simpa only [Z, he] using
        isRepresentedBy_torusContinuousTestDual (roughDeTurckPathSlice w (y m))
    have hLim := (hW.2 0 ⟨le_rfl, hT.le⟩).comp
      (hyl.mono_right (nhdsWithin_mono _ Ioc_subset_Icc_self))
    have hLim' : Tendsto (fun m => negHolderNorm (-κ) (u₀ - W (y m))) atTop (𝓝 0) := by
      refine hLim.congr fun m => ?_
      rw [Function.comp_apply, hW₀, ← negHolderNorm_neg (-κ) (W (y m) - u₀), neg_sub]
    have hG : Tendsto (fun _ : ℕ =>
        holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S g)) atTop (𝓝 0) := by
      have hp : 0 < 1 - κ := (by norm_num : (0 : ℝ) < 1 / 2).trans hAct.1.1
      simp [holderNormLtOne, hp, hAct.1.2.1]
    have hActLim := tendsto_negHolderNorm_of_smooth_adjointOneFormAction S hg hAct hw₀
      (fun _ : ℕ => g) (fun _ => hg) hG q (fun m => W (y m)) (fun m => Z (y m))
      (fun m => by rw [hq m]; exact hWRep _ (hy m))
      (fun m => by
        rw [hq m]
        convert hRep m using 1
        funext x
        exact PiLp.ext fun _ => rfl) hLim'
    exact (tendsto_add_atTop_iff_nat
      (f := (fun t => negHolderNorm (-κ) (w₀ - Z t)) ∘ x) N).mp hActLim
  obtain ⟨C, hC⟩ := hu.2.2
  refine ⟨hClass, restart_trace_extension hκ hT hs hw₀ hTrace, C, fun t ht x => ?_⟩
  simpa only [w, adjointOneFormOperator_norm_eq] using hC t ht x

/-- Internal. Curvature-coupled Ad propagation on an initial-class background. -/
theorem restart_curved_existsUnique {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : IsInitialClassFlow S κ T A₀ A) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    (∃ u, IsCovHeatPropagationCurv S S.bracket κ T A u₀ u) ∧
      ∀ u v, IsCovHeatPropagationCurv S S.bracket κ T A u₀ u →
        IsCovHeatPropagationCurv S S.bracket κ T A u₀ v → EqOn u v (Ioc 0 T) := by
  obtain ⟨W, hW, _, hRep⟩ := hA.1.2.2
  exact existsUnique_isCovHeatPropagationCurv_of_roughEvolution S hκ hκ' hA.1.1 hA.1.2.1
    ⟨W, hW, hRep⟩ hA.2.1 hA.2.2 hu₀

/-- Internal. Identify the two encodings of the same first covariant derivative. -/
private theorem restart_covDOneForm_eq
    {A u : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (j : Fin 2) :
    covD (oneFormAct S.bracket) A j u = covDOneForm S.bracket A j u := by
  funext x
  exact PiLp.ext fun i => covariantDerivativeWord_oneFormAct_apply S.bracket hA hu [j] x i

section Intertwining

variable {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
  {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
  {A B : ℝ → Torus2 → OneFormVal 𝔤}
  (hAB : EqOn (fun t => S.matrixGaugeActionConn g (A t)) B (Ioc 0 T))
  (hA : IsYMFlowOn S (Ioc 0 T) A)
  {B₀ : TestDual (OneFormVal 𝔤)} (hB : IsInitialClassFlow S κ T B₀ B)

include hκ hκ' hg hAB hA hB

/-- Internal. A fixed smooth gauge intertwines Higgs propagations and their first covariant jets. -/
theorem restart_higgs_propagation_intertwines
    {u₀ w₀ : TestDual V} (hAct : IsGaugeActionHiggs S κ g u₀ w₀)
    {u w : ℝ → Torus2 → V}
    (hu : IsCovHeatPropagation (higgsAct S) κ T A u₀ u)
    (hw : IsCovHeatPropagation (higgsAct S) κ T B w₀ w) :
    EqOn w (fun t x => S.ρ (g x) (u t x)) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∀ j x, covD (higgsAct S) (B t) j (w t) x =
        S.ρ (g x) (covD (higgsAct S) (A t) j (u t) x) := by
  have hG := S.isCovHeatPropagation_ρ_matrixGaugeActionConn_fixed hκ hB.1.1 hg hA hAct hu
  have hGB : IsCovHeatPropagation (higgsAct S) κ T B w₀ (fun t x => S.ρ (g x) (u t x)) :=
    restart_propagation_congr hG (fun t ht _ _ _ => by rw [hAB ht])
  have hw₀ := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hw hB.1.1.le
  have he := (restart_existsUnique_covHeatPropagation S (higgsAct S) hκ hκ' hB hw₀).2 _ _ hw hGB
  refine ⟨he, fun t ht j x => ?_⟩
  rw [he ht, ← hAB ht]
  exact S.covD_ρStar_matrixGaugeActionConn g hg (A t)
    ((contDiff_torusLift_slice hu.1.1 ht).differentiable (by simp)) j x

/-- Internal. A fixed smooth gauge intertwines curvature-free Ad propagations and first jets. -/
theorem restart_adjoint_propagation_intertwines
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ g u₀ w₀)
    {u w : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsCovHeatPropagation (oneFormAct S.bracket) κ T A u₀ u)
    (hw : IsCovHeatPropagation (oneFormAct S.bracket) κ T B w₀ w) :
    EqOn w (fun t x => adjointOneFormOperator S (g x) (u t x)) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∀ j x, covD (oneFormAct S.bracket) (B t) j (w t) x =
        adjointOneFormOperator S (g x) (covD (oneFormAct S.bracket) (A t) j (u t) x) := by
  have hAction t (ht : t ∈ Ioc 0 T) : IsSmoothGaugeActionConn S g (A t) (B t) := by
    rw [← hAB ht]
    exact S.isSmoothGaugeActionConn_matrixGaugeActionConn g hg _
  have hw₀ := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hw hB.1.1.le
  have hG : IsCovHeatPropagation (oneFormAct S.bracket) κ T B w₀
      (fun t x => adjointOneFormOperator S (g x) (u t x)) :=
    restart_adjoint_propagation S hκ hB.1.1 hg hAct hw₀ hu fun t ht x =>
      covLap_adjointOneForm_of_smoothGaugeAction S (hAction t ht)
        ((contDiff_torusLift_slice (f := A) hA.1 ht).of_le (by simp))
        ((contDiff_torusLift_slice hu.1.1 ht).of_le (by simp)) x
  have he :=
    (restart_existsUnique_covHeatPropagation S (oneFormAct S.bracket) hκ hκ' hB hw₀).2 _ _ hw hG
  refine ⟨he, fun t ht j x => ?_⟩
  rw [he ht]
  exact covD_adjointOneForm_of_smoothGaugeAction S (hAction t ht)
    ((contDiff_torusLift_slice hu.1.1 ht).of_le (by simp)) j x

/-- Internal. A fixed smooth gauge intertwines curvature-coupled Ad propagations and first jets. -/
theorem restart_curved_propagation_intertwines
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ g u₀ w₀)
    {u w : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T A u₀ u)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w) :
    EqOn w (fun t x => adjointOneFormOperator S (g x) (u t x)) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∀ j x, covDOneForm S.bracket (B t) j (w t) x =
        adjointOneFormOperator S (g x) (covDOneForm S.bracket (A t) j (u t) x) := by
  have hAction t (ht : t ∈ Ioc 0 T) : IsSmoothGaugeActionConn S g (A t) (B t) := by
    rw [← hAB ht]
    exact S.isSmoothGaugeActionConn_matrixGaugeActionConn g hg _
  have hAs t (ht : t ∈ Ioc 0 T) := contDiff_torusLift_slice (f := A) hA.1 ht
  have hBpos : IsYMFlowOn S (Ioc 0 T) B := hB.1.2.1
  have hBs t (ht : t ∈ Ioc 0 T) := contDiff_torusLift_slice (f := B) hBpos.1 ht
  have hUs t (ht : t ∈ Ioc 0 T) := contDiff_torusLift_slice hu.1.1 ht
  have hw₀ := IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hw hB.1.1.le
  have hG : IsCovHeatPropagationCurv S S.bracket κ T B w₀
      (fun t x => adjointOneFormOperator S (g x) (u t x)) :=
    restart_adjoint_propagation S hκ hB.1.1 hg hAct hw₀ hu fun t ht x =>
      covLapCurv_adjointOneForm_of_smoothGaugeAction S (hAction t ht)
        ((hAs t ht).of_le (by simp)) ((hBs t ht).of_le (by simp))
        ((hUs t ht).of_le (by simp)) x
  have he := (restart_curved_existsUnique S hκ hκ' hB hw₀).2 _ _ hw hG
  refine ⟨he, fun t ht j x => ?_⟩
  rw [← restart_covDOneForm_eq S (hAs t ht) (hUs t ht) j,
    ← restart_covDOneForm_eq S (hBs t ht) (contDiff_torusLift_slice hw.1.1 ht) j, he ht]
  exact covD_adjointOneForm_of_smoothGaugeAction S (hAction t ht)
    ((hUs t ht).of_le (by simp)) j x

end Intertwining

section NormTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Internal. Pointwise isometry of the values and first jets preserves their weighted norm. -/
private theorem restart_covHolderNormOf_eq {α T : ℝ}
    {D D' : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    {u w : ℝ → Torus2 → E}
    (hval : ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ = ‖w t x‖)
    (hjet : ∀ t ∈ Ioc 0 T, ∀ j x, ‖D t j (u t) x‖ = ‖D' t j (w t) x‖) :
    covHolderNormOf D α T u = covHolderNormOf D' α T w := by
  unfold covHolderNormOf
  congr 1
  · refine iSup_congr fun t => iSup_congr fun ht => congrArg (_ * ·) ?_
    exact iSup_congr fun x => by simp only [← ofReal_norm, hval t ht x]
  · refine iSup_congr fun t => iSup_congr fun ht => congrArg (_ * ·) ?_
    exact Finset.sum_congr rfl fun j _ => iSup_congr fun x => by
      simp only [← ofReal_norm, hjet t ht j x]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Internal. Compare the two propagation infima using the nonempty families on both sides. -/
private theorem restart_propagation_infimum_eq {P Q : (ℝ → Torus2 → E) → Prop}
    {F G : (ℝ → Torus2 → E) → ℝ≥0∞}
    (hP : ∃ u, P u) (hQ : ∃ w, Q w)
    (hEq : ∀ u w, P u → Q w → F u = G w) :
    (⨅ u, ⨅ _ : P u, F u) = ⨅ w, ⨅ _ : Q w, G w := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨w, hw⟩ := hQ
  apply le_antisymm
  · refine le_iInf fun v => le_iInf fun hv => ?_
    rw [← hEq u v hu hv]
    exact iInf_le_of_le u (iInf_le_of_le hu le_rfl)
  · refine le_iInf fun v => le_iInf fun hv => ?_
    rw [hEq v w hv hw]
    exact iInf_le_of_le w (iInf_le_of_le hw le_rfl)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal. A finite curvature-free reference norm gives little negative Hölder data. -/
theorem restart_mem_negHolderSpace_of_covHolderNorm_ne_top
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α T : ℝ} (hT : 0 ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual E}
    (h : covHolderNorm act κ α T B u₀ ≠ ⊤) : u₀ ∈ negHolderSpace (-κ) := by
  by_contra hmem
  apply h
  unfold covHolderNorm
  exact iInf_eq_top.2 fun u => iInf_eq_top.2 fun hu =>
    (hmem (IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hu hT)).elim

/-- Internal. A finite curved reference norm gives little negative Hölder data. -/
theorem restart_mem_negHolderSpace_of_covHolderNormCurv_ne_top
    {κ α T : ℝ} (hT : 0 ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)}
    (h : covHolderNormCurv S S.bracket κ α T B u₀ ≠ ⊤) :
    u₀ ∈ negHolderSpace (-κ) := by
  by_contra hmem
  apply h
  unfold covHolderNormCurv
  exact iInf_eq_top.2 fun u => iInf_eq_top.2 fun hu =>
    (hmem (IsPropagationFrom.mem_negHolderSpace_of_nonneg_horizon hu hT)).elim

variable {κ α T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
  {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
  {A B : ℝ → Torus2 → OneFormVal 𝔤}
  (hAB : EqOn (fun t => S.matrixGaugeActionConn g (A t)) B (Ioc 0 T))
  {A₀ B₀ : TestDual (OneFormVal 𝔤)}
  (hA : IsInitialClassFlow S κ T A₀ A) (hB : IsInitialClassFlow S κ T B₀ B)

include hκ hκ' hg hAB hA hB

/-- Internal. The Higgs covariant Hölder norm is invariant under the fixed restart gauge. -/
theorem restart_covHolderNorm_higgs_eq
    {u₀ w₀ : TestDual V} (hAct : IsGaugeActionHiggs S κ g u₀ w₀)
    (hw₀ : w₀ ∈ negHolderSpace (-κ)) :
    covHolderNorm (higgsAct S) κ α T A u₀ = covHolderNorm (higgsAct S) κ α T B w₀ := by
  unfold covHolderNorm
  apply restart_propagation_infimum_eq
    (restart_existsUnique_covHeatPropagation S (higgsAct S) hκ hκ' hA hAct.2.1).1
    (restart_existsUnique_covHeatPropagation S (higgsAct S) hκ hκ' hB hw₀).1
  intro u w hu hw
  obtain ⟨he, hjet⟩ :=
    restart_higgs_propagation_intertwines S hκ hκ' hg hAB hA.1.2.1 hB hAct hu hw
  apply restart_covHolderNormOf_eq
  · intro t ht x
    rw [he ht]
    exact (LinearIsometryEquiv.norm_map _ _).symm
  · intro t ht j x
    rw [hjet t ht j x, LinearIsometryEquiv.norm_map]

/-- Internal. The curvature-free Ad covariant Hölder norm is invariant under the restart gauge. -/
theorem restart_covHolderNorm_adjoint_eq
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ g u₀ w₀)
    (hw₀ : w₀ ∈ negHolderSpace (-κ)) :
    covHolderNorm (oneFormAct S.bracket) κ α T A u₀ =
      covHolderNorm (oneFormAct S.bracket) κ α T B w₀ := by
  unfold covHolderNorm
  apply restart_propagation_infimum_eq
    (restart_existsUnique_covHeatPropagation S (oneFormAct S.bracket) hκ hκ' hA hAct.2.1).1
    (restart_existsUnique_covHeatPropagation S (oneFormAct S.bracket) hκ hκ' hB hw₀).1
  intro u w hu hw
  obtain ⟨he, hjet⟩ :=
    restart_adjoint_propagation_intertwines S hκ hκ' hg hAB hA.1.2.1 hB hAct hu hw
  apply restart_covHolderNormOf_eq
  · intro t ht x
    rw [he ht]
    exact (adjointOneFormOperator_norm_eq S _ _).symm
  · intro t ht j x
    rw [hjet t ht j x, adjointOneFormOperator_norm_eq]

/-- Internal. The curvature-coupled Ad Hölder norm is invariant under the restart gauge. -/
theorem restart_covHolderNormCurv_adjoint_eq
    {u₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ g u₀ w₀)
    (hw₀ : w₀ ∈ negHolderSpace (-κ)) :
    covHolderNormCurv S S.bracket κ α T A u₀ = covHolderNormCurv S S.bracket κ α T B w₀ := by
  unfold covHolderNormCurv
  apply restart_propagation_infimum_eq
    (restart_curved_existsUnique S hκ hκ' hA hAct.2.1).1
    (restart_curved_existsUnique S hκ hκ' hB hw₀).1
  intro u w hu hw
  obtain ⟨he, hjet⟩ :=
    restart_curved_propagation_intertwines S hκ hκ' hg hAB hA.1.2.1 hB hAct hu hw
  apply restart_covHolderNormOf_eq
  · intro t ht x
    rw [he ht]
    exact (adjointOneFormOperator_norm_eq S _ _).symm
  · intro t ht j x
    rw [hjet t ht j x, adjointOneFormOperator_norm_eq]

end NormTransport

/-- Internal. A smooth closed Yang–Mills slab is initial-class on its represented zero slice. -/
theorem restart_isInitialClassFlow_of_smooth_slab
    {κ T : ℝ} (hκ : 0 < κ) (hT : T ∈ Ioc (0 : ℝ) 1)
    {A₀ : TestDual (OneFormVal 𝔤)} {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : IsYMFlowOn S (Icc 0 T) A) (hRep : IsRepresentedBy A₀ (A 0)) :
    IsInitialClassFlow S κ T A₀ A := by
  have hPos : IsYMFlowOn S (Ioc 0 T) A :=
    ⟨hA.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hA.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨W, hW, hWRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_neg_of_pos hκ) hA.1
  obtain ⟨M, N, _, _, hBound⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT.1 hA
  refine ⟨⟨hT.1, hPos, W, hW, (hWRep 0 ⟨le_rfl, hT.1.le⟩).testDual_eq hRep,
    fun t ht => hWRep t (Ioc_subset_Icc_self ht)⟩, ⟨M, ?_⟩, ⟨N, ?_⟩⟩
  · intro t ht x
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_).trans
      (hBound t (Ioc_subset_Icc_self ht) x).1
    exact Real.rpow_le_one ht.1.le (ht.2.trans hT.2) (by positivity)
  · intro t ht x
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (hBound t (Ioc_subset_Icc_self ht) x).2
    exact Real.rpow_le_one ht.1.le (ht.2.trans hT.2) (by positivity)

/-- Internal. Full support transfers the essential bound to a continuous field pointwise. -/
private theorem restart_enorm_le_eLpNorm_top {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) (x : Torus2) : ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)]
      univ := (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hy =>
    propext (iff_true_intro hy)
  have he := hClosed.ae_eq_univ_iff_eq.mp hAE
  change x ∈ {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume}
  rw [he]
  exact mem_univ _

/-- Internal. The admissible witness's spatial bounds imply the initial-class pointwise weights. -/
private theorem restart_rough_initialClassFlow
    {κ T C₀ K C : ℝ} (hκ : 0 < κ) (hT : T ∈ Ioc (0 : ℝ) 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀) :
    ∃ (f : C(Torus2, OneFormVal 𝔤)) (B₀ : TestDual (OneFormVal 𝔤)),
      ⇑f = Bs 0 ∧ IsGaugeActionConn S κ g₀ (torusContinuousTestDual f + u₀) B₀ ∧
        IsInitialClassFlow S κ T B₀ B := by
  obtain ⟨_, _, _, _, _, ⟨A₀s, B₀, hRep, hGauge₀, hFlow⟩, _, _, _, _, hBounds, _⟩ := hW
  have hBs₀ : Continuous (Bs 0) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hBs.1 (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.1.le⟩)).continuous
  let f : C(Torus2, OneFormVal 𝔤) := ⟨Bs 0, hBs₀⟩
  have hf : ⇑f = Bs 0 := rfl
  have hA₀s : A₀s = torusContinuousTestDual f :=
    hRep.testDual_eq (isRepresentedBy_torusContinuousTestDual f)
  have hGauge : IsGaugeActionConn S κ g₀ (torusContinuousTestDual f + u₀) B₀ := hA₀s ▸ hGauge₀
  have hB : IsYMFlowOn S (Ioc 0 T) B := hFlow.2.1
  obtain ⟨M, N, hM, hN, hBound⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT.1 hBs
  let J := C * K
  have hSmoothF {a : Torus2 → OneFormVal 𝔤} (ha : ContDiff ℝ (⊤ : ℕ∞) (a ∘ torusProj)) :
      ContDiff ℝ (⊤ : ℕ∞) ((fun x => curvature S a x 0 1) ∘ torusProj) :=
    contDiff_curvature S (by simpa only [ENat.coe_top_add_one] using ha) 0 1
  have hSmoothD {a : Torus2 → OneFormVal 𝔤} (ha : ContDiff ℝ (⊤ : ℕ∞) (a ∘ torusProj))
      (i : Fin 2) : Continuous (covD S.bracket a i (fun x => curvature S a x 0 1)) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj S.bracket ha (by
        simpa only [ENat.coe_top_add_one] using hSmoothF ha) i).continuous
  have hLp t (ht : t ∈ Ioc 0 T) :
      let G := fun x => curvature S (B t) x 0 1
      eLpNorm G ⊤ volume ≤
        ENNReal.ofReal (M + J * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) ∧
      (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i G) ⊤ volume) ≤
        ENNReal.ofReal (2 * N + J * t ^ (-(κ / 2)) * (t ^ (-1 : ℝ) + M)) := by
    let F := fun x => curvature S (Bs t) x 0 1
    have hBsₜ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
    have hF : eLpNorm F ⊤ volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top
        (continuous_of_continuous_comp_torusProj (hSmoothF hBsₜ).continuous).aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards with x
      simpa only [F, twoFormNorm_curvature_eq_norm] using
        (hBound t (Ioc_subset_Icc_self ht) x).1
    have hDF (i : Fin 2) : eLpNorm (covD S.bracket (Bs t) i F) ⊤ volume ≤ ENNReal.ofReal N := by
      rw [eLpNorm_exponent_top (hSmoothD hBsₜ i).aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards with x
      have hd := (hBound t (Ioc_subset_Icc_self ht) x).2
      fin_cases i
      · change ‖covD S.bracket (Bs t) 0 F x‖ ≤ N
        simpa only [F, covDivCurvature_apply_one, norm_neg] using
          (PiLp.norm_apply_le (covDivCurvature S (Bs t) x) (1 : Fin 2)).trans hd
      · change ‖covD S.bracket (Bs t) 1 F x‖ ≤ N
        simpa only [F, covDivCurvature_apply_zero] using
          (PiLp.norm_apply_le (covDivCurvature S (Bs t) x) (0 : Fin 2)).trans hd
    obtain ⟨hV, hD⟩ := hBounds t ht ⊤ (Or.inr rfl)
    have hJ : 0 ≤ J := hCK
    have ht₀ := ht.1.le
    have hErr : 0 ≤ J * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1) := by positivity
    have hDiff : 0 ≤ J * t ^ (-(κ / 2)) := by positivity
    have hSum : 0 ≤ t ^ (-1 : ℝ) + M := by positivity
    constructor
    · rw [ENNReal.ofReal_add hM hErr]
      exact hV.trans (add_le_add_left hF _)
    · rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * N) (mul_nonneg hDiff hSum),
        ENNReal.ofReal_mul hDiff, ENNReal.ofReal_add (Real.rpow_nonneg ht₀ _) hM]
      have hBase : (∑ i : Fin 2, eLpNorm (covD S.bracket (Bs t) i F) ⊤ volume) ≤
          ENNReal.ofReal (2 * N) := by
        conv_rhs => rw [two_mul, ENNReal.ofReal_add hN hN]
        rw [Fin.sum_univ_two]
        exact add_le_add (hDF 0) (hDF 1)
      exact hD.trans (add_le_add hBase (mul_le_mul' le_rfl (add_le_add_right hF _)))
  have hSlice t (ht : t ∈ Ioc 0 T) := contDiff_torusLift_slice (f := B) hB.1 ht
  have hweight {t : ℝ} (ht : 0 < t) (e : ℝ) :
      t ^ e * t ^ (-e) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  refine ⟨f, B₀, hf, hGauge, hFlow, ⟨M + 2 * J, ?_⟩, ⟨2 * N + J * (1 + M), ?_⟩⟩
  · intro t ht x
    let G := fun y => curvature S (B t) y 0 1
    let e := (1 + κ) / 2
    have hJ : 0 ≤ J := hCK
    have ht₀ := ht.1.le
    have ht₁ := ht.2.trans hT.2
    have hp := (restart_enorm_le_eLpNorm_top
      (continuous_of_continuous_comp_torusProj (hSmoothF (hSlice t ht)).continuous) x).trans
        (hLp t ht).1
    rw [← ofReal_norm] at hp
    have hp' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hp
    have he : t ^ e ≤ 1 := Real.rpow_le_one ht₀ ht₁ (by dsimp [e]; positivity)
    have heq : t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-e) := by
      rw [← Real.rpow_add ht.1]
      congr 1
      dsimp [e]
      ring
    have hsm : t ^ (-(κ / 2)) ≤ t ^ (-e) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by dsimp [e]; linarith)
    have h₁ : t ^ e * t ^ (-(κ / 2)) ≤ 1 := by
      rw [← hweight ht.1 e]
      exact mul_le_mul_of_nonneg_left hsm (Real.rpow_nonneg ht₀ _)
    rw [twoFormNorm_curvature_eq_norm]
    calc
      t ^ e * ‖G x‖ ≤ t ^ e * (M + J * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_left hp' (Real.rpow_nonneg ht₀ _)
      _ = t ^ e * M + J + J * (t ^ e * t ^ (-(κ / 2))) := by
        rw [mul_add, mul_add, mul_add, mul_one, mul_assoc J, heq]
        have hw := hweight ht.1 e
        linear_combination J * hw
      _ ≤ M + 2 * J := by
        have hM' := mul_le_of_le_one_left hM he
        have hJ' := mul_le_of_le_one_right hJ h₁
        linarith
  · intro t ht x
    let G := fun y => curvature S (B t) y 0 1
    let e := (2 + κ) / 2
    let D i := covD S.bracket (B t) i G
    have hJ : 0 ≤ J := hCK
    have ht₀ := ht.1.le
    have ht₁ := ht.2.trans hT.2
    have hD (i : Fin 2) : Continuous (D i) := hSmoothD (hSlice t ht) i
    have hSum : (∑ i : Fin 2, ‖D i x‖) ≤
        2 * N + J * t ^ (-(κ / 2)) * (t ^ (-1 : ℝ) + M) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [Fin.sum_univ_two, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      simp only [ofReal_norm]
      refine (add_le_add (restart_enorm_le_eLpNorm_top (hD 0) x)
        (restart_enorm_le_eLpNorm_top (hD 1) x)).trans ?_
      simpa only [Fin.sum_univ_two] using (hLp t ht).2
    have hDiv : ‖covDivCurvature S (B t) x‖ ≤ ∑ i : Fin 2, ‖D i x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp ?_
      calc
        _ = ∑ i : Fin 2, ‖D i x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
            covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
          exact add_comm _ _
        _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    have he : t ^ e ≤ 1 := Real.rpow_le_one ht₀ ht₁ (by dsimp [e]; positivity)
    have heq : t ^ (-(κ / 2)) * t ^ (-1 : ℝ) = t ^ (-e) := by
      rw [← Real.rpow_add ht.1]
      congr 1
      dsimp [e]
      ring
    have ht' : t ^ e * t ^ (-(κ / 2)) = t := by
      rw [← Real.rpow_add ht.1, show e + -(κ / 2) = 1 by dsimp [e]; ring, Real.rpow_one]
    calc
      t ^ e * ‖covDivCurvature S (B t) x‖ ≤
          t ^ e * (2 * N + J * t ^ (-(κ / 2)) * (t ^ (-1 : ℝ) + M)) :=
        mul_le_mul_of_nonneg_left (hDiv.trans hSum) (Real.rpow_nonneg ht₀ _)
      _ = t ^ e * (2 * N) + J + J * t * M := by
        rw [mul_add, mul_add, mul_add, mul_assoc J, heq]
        linear_combination J * hweight ht.1 e + J * M * ht'
      _ ≤ 2 * N + J * (1 + M) := by
        have hN' := mul_le_of_le_one_left (show 0 ≤ 2 * N by positivity) he
        have hM' := mul_le_of_le_one_left hM ht₁
        have hJ' := mul_le_mul_of_nonneg_left hM' hJ
        rw [mul_assoc]
        linarith

/-- Internal. The rough restart witness is the fixed gauge transform of the ungauged smooth flow. -/
theorem restart_identification_of_roughAdmissibleWitness
    {κ T C₀ K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : T ∈ Ioc (0 : ℝ) 1) (hCK : 0 ≤ C * K)
    {Bs A B U L : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (c : C(Torus2, OneFormVal 𝔤)) {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs (torusContinuousTestDual c) B U L g g₀)
    (hA : IsSmoothYMFlowFrom S (Bs 0 + ⇑c) A) :
    ∃ A₀ B₀ : TestDual (OneFormVal 𝔤),
      IsRepresentedBy A₀ (Bs 0 + ⇑c) ∧ IsInitialClassFlow S κ T A₀ A ∧
        IsInitialClassFlow S κ T B₀ B ∧ IsSmoothGauge S g₀ ∧
        EqOn (fun t => S.matrixGaugeActionConn g₀ (A t)) B (Ioc 0 T) := by
  obtain ⟨f, B₀, hf, hGauge, hB⟩ := restart_rough_initialClassFlow S hκ hT hCK hBs hW
  let A₀ := torusContinuousTestDual (f + c)
  have hRep : IsRepresentedBy A₀ (Bs 0 + ⇑c) := by
    rw [← hf]
    exact isRepresentedBy_torusContinuousTestDual (f + c)
  have hAc : IsYMFlowOn S (Icc 0 T) A :=
    ⟨hA.1.1.mono (prod_mono_left Icc_subset_Ici_self),
      fun t ht => hA.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  have hAclass := restart_isInitialClassFlow_of_smooth_slab S hκ hT hAc (hA.2 ▸ hRep)
  have hGauge' : IsGaugeActionConn S κ g₀ A₀ B₀ := by
    simpa only [A₀, map_add] using hGauge
  exact ⟨A₀, B₀, hRep, hAclass, hB,
    S.isSmoothGauge_and_eqOn_matrixGaugeActionConn_of_isInitialClassFlow
      hκ hκ' hT.2 hAclass hB hGauge'⟩

end YangMillsGlobal.Proofs

end
