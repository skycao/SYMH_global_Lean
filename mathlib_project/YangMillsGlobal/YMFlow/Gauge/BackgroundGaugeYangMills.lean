/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Heat.RoughPropagation
public import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeHolderTrace

import YangMillsGlobal.Gauge.ConnectionActionLimit
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartDeTurckPath
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothMild
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Yang–Mills flow of the terminally gauged background trajectory -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.YMHSetting

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

section OperatorNorm

open scoped Matrix.Norms.Operator

private noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem hasDerivAt_matrixEntry_of_operator_derivWithinAt {n : ℕ}
    {f : ℝ → GaugeMatrixSpace n} {v : GaugeMatrixSpace n} {I : Set ℝ} {t : ℝ}
    (h : GaugeMatrixDerivWithinAt f v I t) (ht : I ∈ 𝓝 t) (i j : Fin n) :
    HasDerivAt (fun s => f s i j) (v i j) t := by
  let L : GaugeMatrixSpace n →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 fun A => by
      simpa only [Matrix.entryLinearMap_apply, one_mul] using
        Matrix.norm_apply_le_linfty_opNorm A i j
  exact L.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt ht)

end OperatorNorm

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

private noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- A jointly smooth matrix gauge and connection have a jointly smooth
transformed connection on the half-open positive slab. -/
theorem contDiffOn_matrixGaugeActionConn_Ioc {T : ℝ}
    {g : ℝ → Torus2 → S.G} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      S.matrixGaugeActionConn (g z.1) (U z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  let D := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
  let M (z : ℝ × (Fin 2 → ℝ)) := gaugeMatrix S (g z.1) (torusProj z.2)
  let N (z : ℝ × (Fin 2 → ℝ)) := gaugeMatrix S (g z.1)⁻¹ (torusProj z.2)
  have hN : ContDiffOn ℝ ∞ N D := by
    have hEq : N = fun z => (M z).transpose :=
      funext fun z => S.gaugeMatrix_inv_eq_transpose (g z.1) (torusProj z.2)
    rw [hEq]
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (Matrix.entryLinearMap ℝ ℝ j i).toContinuousLinearMap.contDiff.comp_contDiffOn hg
  have hL := S.matrixRightLieOperatorCLM.contDiff.comp_contDiffOn hN
  apply (contDiffOn_piLp 2).mpr
  intro j
  have hUj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU
  have hEmbedded := S.ι.toContinuousLinearMap.contDiff.comp_contDiffOn hUj
  have hAd := hL.clm_apply (((gaugeMatrixMulCLM (n := n)).contDiff.comp_contDiffOn hg).clm_apply
    hEmbedded)
  have hSpatial := contDiffOn_torusPartial_Ioc (f := fun t => gaugeMatrix S (g t))
    (m := (⊤ : ℕ∞)) (by simpa only [ENat.coe_top_add_one] using hg) j
  exact hAd.sub (hL.clm_apply hSpatial)

private theorem gaugeTimeRightMaurerCartan_eq_adjoint_of_operator_derivWithinAt
    {g : ℝ → Torus2 → S.G} {w : Torus2 → 𝔤} {I : Set ℝ} {t : ℝ} (ht : I ∈ 𝓝 t)
    (hGauge : ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (w x)) I t) :
    S.gaugeTimeRightMaurerCartan g t = fun x => S.matrixAdjointOperator (g t x) (w x) := by
  funext x
  apply S.gaugeTimeRightMaurerCartan_eq_of_hasDerivAt
  rw [show gaugeMatrix S (g t) x = ((g t x).1 : GaugeMatrixSpace n) from rfl,
    S.iota_matrixAdjointOperator_mul]
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_matrixEntry_of_operator_derivWithinAt (hGauge x) ht i j

private theorem hasDerivAt_matrixGaugeActionConn_of_covariant_gradient {I : Set ℝ} {t : ℝ}
    (ht : t ∈ interior I) {g : ℝ → Torus2 → S.G} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (I ×ˢ univ))
    (hUs : ContDiff ℝ 2 (U t ∘ torusProj)) {w : Torus2 → 𝔤}
    (hw : Differentiable ℝ (w ∘ torusProj))
    (hW : S.gaugeTimeRightMaurerCartan g t = fun x => S.matrixAdjointOperator (g t x) (w x))
    (x : Torus2)
    (hTime : HasDerivAt (fun s => U s x)
      (-covDivCurvature S (U t) x + WithLp.toLp 2 (fun j => covD S.bracket (U t) j w x)) t) :
    HasDerivAt (fun s => S.matrixGaugeActionConn (g s) (U s) x)
      (-covDivCurvature S (S.matrixGaugeActionConn (g t) (U t)) x) t := by
  have hgs : IsSmoothGauge S (g t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg (interior_subset ht)
  let A (s : ℝ) := S.matrixGaugeActionConn (g s) (U s)
  have hComp (j : Fin 2) : HasDerivAt (fun s => A s x j) (-covDivCurvature S (A t) x j) t := by
    have h := S.hasDerivAt_matrixGaugeActionConn_time ht g (hg.of_le (by simp)) U hTime j
    have hDiv := S.covDivCurvature_matrixGaugeActionConn (g t) hgs (U t) hUs x j
    have hCov := S.covD_matrixGaugeActionConn (g t) hgs (U t) hw j x
    rw [hW, hCov] at h
    refine h.congr_deriv ?_
    simp only [PiLp.add_apply, PiLp.neg_apply, map_add, map_neg, add_sub_cancel_right]
    exact congrArg Neg.neg hDiv.symm
  have hVec := hasDerivAt_pi.mpr hComp
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hVec

/-- The terminal right gauge equation cancels the covariant divergence
term in the background DeTurck velocity. -/
theorem isYMFlowOn_matrixGaugeActionConn_of_background_ode {T : ℝ}
    {B u : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hDeturck : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivWithinAt (fun s => B s x + u s x)
      (backgroundDeturckRhs S (B t) (u t) x) (Ioc 0 T) t)
    (hGauge : ∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) :
    IsYMFlowOn S (Ioc 0 T) (fun t => S.matrixGaugeActionConn (g t) (B t + u t)) := by
  let U (t : ℝ) := B t + u t
  let w (t : ℝ) := backgroundCovDivergence S (B t) (u t)
  have hBpos : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hB.mono (prod_mono_left Ioc_subset_Icc_self)
  have hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hBpos.add hu
  change IsYMFlowOn S (Ioc 0 T) (fun t => S.matrixGaugeActionConn (g t) (U t))
  refine ⟨S.contDiffOn_matrixGaugeActionConn_Ioc (g := g) (U := U) hg hU, fun t ht x => ?_⟩
  have htOpen : t ∈ Ioo 0 T := by simpa only [interior_Ioc] using ht
  have htPos := interior_subset ht
  have htN : Ioc 0 T ∈ 𝓝 t := Ioc_mem_nhds htOpen.1 htOpen.2
  have hUs : ContDiff ℝ 2 (U t ∘ torusProj) :=
    (contDiff_torus_slice (f := U) hU htPos).of_le (by simp)
  have hwDiff : Differentiable ℝ (w t ∘ torusProj) :=
    (contDiff_torus_slice (f := w)
      (S.contDiffOn_backgroundCovDivergence_Ioc (B := B) (u := u) hBpos hu) htPos).differentiable
        (by simp)
  have hW := S.gaugeTimeRightMaurerCartan_eq_adjoint_of_operator_derivWithinAt
    (g := g) (w := w t) htN (hGauge t htPos)
  have hTime : HasDerivAt (fun s => U s x) (backgroundDeturckRhs S (B t) (u t) x) t :=
    (hDeturck t htPos x).hasDerivAt htN
  exact S.hasDerivAt_matrixGaugeActionConn_of_covariant_gradient ht hg hUs hwDiff hW x hTime

open Proofs.RoughDeTurckResearch

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_roughDeTurckPathSlice_of_slab
    {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ContinuousOn (roughDeTurckPathSlice B) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : C(I × Torus2, OneFormVal 𝔤) := ⟨_, continuous_torusLift_slab hB⟩
  apply F.curry.continuous.congr
  intro t
  exact ContinuousMap.ext fun x => (roughDeTurckPathSlice_apply (F.curry t).continuous x).symm

omit [FiniteDimensional ℝ 𝔤] in
private theorem coe_roughDeTurckPathSlice_of_slab
    {B : ℝ → Torus2 → OneFormVal 𝔤} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ⇑(roughDeTurckPathSlice B t) = B t :=
  funext (roughDeTurckPathSlice_apply
    (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hB ht).continuous))

omit [FiniteDimensional ℝ 𝔤] in
private theorem isRepresentedBy_add_continuousField {U : TestDual (OneFormVal 𝔤)}
    {u : Torus2 → OneFormVal 𝔤} (hU : IsRepresentedBy U u) (hu : Continuous u)
    (B : C(Torus2, OneFormVal 𝔤)) :
    IsRepresentedBy (U + torusContinuousTestDual B) (u + ⇑B) := by
  let f : C(Torus2, OneFormVal 𝔤) := ⟨u, hu⟩
  have hEq := hU.testDual_eq (isRepresentedBy_torusContinuousTestDual f)
  rw [hEq, ← map_add]
  exact isRepresentedBy_torusContinuousTestDual (f + B)

omit [FiniteDimensional ℝ 𝔤] in
private theorem mem_negHolderSpace_add_smooth
    {κ : ℝ} {Y : TestDual (OneFormVal 𝔤)} (hY : Y ∈ negHolderSpace (-κ))
    {b : C(Torus2, OneFormVal 𝔤)} (hb : ContDiff ℝ ∞ (b ∘ torusProj)) :
    Y + torusContinuousTestDual b ∈ negHolderSpace (-κ) := by
  obtain ⟨hDist, f, v, hf, hlim⟩ := hY
  refine ⟨hDist.add (isDistribution_torusContinuousTestDual b), fun j => f j + ⇑b,
    fun j => v j + torusContinuousTestDual b, fun j => ⟨(hf j).1.add hb, ?_⟩, ?_⟩
  · exact isRepresentedBy_add_continuousField (hf j).2
      (continuous_of_continuous_comp_torusProj (hf j).1.continuous) b
  · exact hlim.congr fun j => by
      change negHolderNorm (-κ) (Y - v j) =
        negHolderNorm (-κ) (Y + torusContinuousTestDual b - (v j + torusContinuousTestDual b))
      rw [add_sub_add_right_eq_sub]

/-- Adding a smooth closed-slab background to a represented perturbation
preserves the sum of their initial negative Hölder traces. -/
theorem exists_backgroundSum_negHolderTrace {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    {B₀ : C(Torus2, OneFormVal 𝔤)} (hB₀ : ⇑B₀ = B 0)
    {W : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t)) :
    ∃ U : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) U ∧
      U 0 = W 0 + torusContinuousTestDual B₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (U t) (B t + u t) := by
  have : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  let F := roughDeTurckPathSlice B
  let P := torusContinuousTestDual (E := OneFormVal 𝔤)
  let U (t : ℝ) := W t + P (F t)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hF₀ : F 0 = B₀ :=
    ContinuousMap.ext fun x => congrFun
      ((coe_roughDeTurckPathSlice_of_slab h0 hB).trans hB₀.symm) x
  have hU₀ : U 0 = W 0 + torusContinuousTestDual B₀ := by
    dsimp only [U, P]
    rw [hF₀]
  have hPos (t : ℝ) (ht : t ∈ Ioc 0 T) : U t = P (roughDeTurckPathSlice u t + F t) := by
    have hRepU := isRepresentedBy_torusContinuousTestDual (roughDeTurckPathSlice u t)
    rw [coe_roughDeTurckPathSlice_of_slab ht hu] at hRepU
    change W t + P (F t) = _
    rw [(hRep t ht).testDual_eq hRepU, map_add]
  refine ⟨U, ⟨?_, ?_⟩, hU₀, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | ht0
    · subst t
      apply mem_negHolderSpace_add_smooth (hW.1 0 ⟨le_rfl, hT.le⟩)
      change ContDiff ℝ ∞ (⇑(roughDeTurckPathSlice B 0) ∘ torusProj)
      rw [coe_roughDeTurckPathSlice_of_slab (left_mem_Icc.mpr hT.le) hB]
      exact contDiff_torusLift_slice hB ⟨le_rfl, hT.le⟩
    · rw [hPos t ⟨ht0, ht.2⟩]
      exact torusContinuousTestDual_mem_negHolderSpace hα _
  · intro t ht
    have hFc : ContinuousOn F (Icc 0 T) :=
      continuousOn_roughDeTurckPathSlice_of_slab hB.continuousOn
    have hV := tendsto_negHolderNorm_sub_of_isRepresentedBy hα (hFc t ht).tendsto
      (fun s => isRepresentedBy_torusContinuousTestDual (F s))
      (isRepresentedBy_torusContinuousTestDual (F t))
    have hSum : Tendsto (fun s => negHolderNorm (-κ) (W s - W t) +
        negHolderNorm (-κ) (P (F s) - P (F t))) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa only [zero_add] using (hW.2 t ht).add hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hSub : U s - U t = (W s - W t) + (P (F s) - P (F t)) := by
      dsimp only [U]
      abel
    rw [hSub]
    exact negHolderNorm_add_le_of_isDistribution hα ((hW.1 s hs).1.sub (hW.1 t ht).1)
      ((isDistribution_torusContinuousTestDual (F s)).sub
        (isDistribution_torusContinuousTestDual (F t)))
  · intro t ht
    rw [hPos t ht]
    have h := isRepresentedBy_torusContinuousTestDual (roughDeTurckPathSlice u t + F t)
    have hCo : (⇑(roughDeTurckPathSlice u t + F t) : Torus2 → OneFormVal 𝔤) = B t + u t := by
      rw [ContinuousMap.coe_add, coe_roughDeTurckPathSlice_of_slab ht hu]
      change u t + ⇑(roughDeTurckPathSlice B t) = _
      rw [coe_roughDeTurckPathSlice_of_slab (Ioc_subset_Icc_self ht) hB, add_comm]
    exact hCo ▸ h

private theorem isContNegHolderOn_of_smooth_slab_and_trace
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {A : ℝ → Torus2 → OneFormVal 𝔤} {Y : TestDual (OneFormVal 𝔤)}
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hY : Tendsto
      (fun t => negHolderNorm (-κ) (Y - torusContinuousTestDual (roughDeTurckPathSlice A t)))
      (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    ∃ Z : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Z ∧ Z 0 = Y ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (A t) := by
  have : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  let F := roughDeTurckPathSlice A
  let P := torusContinuousTestDual (E := OneFormVal 𝔤)
  let Z (t : ℝ) := if t = 0 then Y else P (F t)
  have hPos (t : ℝ) (ht : 0 < t) : Z t = P (F t) := ite_eq_right ht.ne'
  have hZero : Z 0 = Y := ite_eq_left rfl
  have hRep (t : ℝ) (ht : t ∈ Ioc 0 T) : IsRepresentedBy (Z t) (A t) := by
    rw [hPos t ht.1, ← coe_roughDeTurckPathSlice_of_slab ht hA]
    exact isRepresentedBy_torusContinuousTestDual (F t)
  have hYmem : Y ∈ negHolderSpace (-κ) := by
    let r (j : ℕ) : ℝ := T / ((j + 1 : ℕ) : ℝ)
    have hr (j : ℕ) : r j ∈ Ioc 0 T :=
      ⟨div_pos hT (Nat.cast_pos.mpr j.succ_pos), div_le_self hT.le (Nat.one_le_cast.mpr j.succ_pos)⟩
    have hrLim : Tendsto r atTop (𝓝[Ioc 0 T] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_div_atTop_nhds_zero_nat T).comp
        (tendsto_add_atTop_nat 1), .of_forall hr⟩
    have hSeq := hY.comp hrLim
    obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hSeq 1 one_pos).exists
    have hd : IsDistribution (Y - P (F (r j))) := by
      by_contra h
      exact (ne_top_of_le_ne_top ENNReal.one_ne_top hj) (by simp [negHolderNorm, h, F, P])
    refine ⟨?_, fun j => A (r j), fun j => P (F (r j)),
      fun j => ⟨contDiff_torusLift_slice hA (hr j), ?_⟩, hSeq⟩
    · have hDist := hd.add (isDistribution_torusContinuousTestDual (F (r j)))
      change IsDistribution (Y - P (F (r j)) + P (F (r j))) at hDist
      rwa [sub_add_cancel] at hDist
    · change IsRepresentedBy (P (F (r j))) (A (r j))
      rw [← hPos (r j) (hr j).1]
      exact hRep (r j) (hr j)
  refine ⟨Z, ⟨?_, ?_⟩, hZero, hRep⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | ht0
    · subst t
      rwa [hZero]
    · rw [hPos t ht0]
      exact torusContinuousTestDual_mem_negHolderSpace hα _
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | ht0
    · subst t
      rw [hZero, ← Ioc_insert_left hT.le, nhdsWithin_insert, tendsto_sup]
      have hNorm0 : negHolderNorm (-κ) (0 : TestDual (OneFormVal 𝔤)) = 0 := by
        have hRep0 := isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, OneFormVal 𝔤))
        simpa using hRep0.negHolderNorm_le hα (0 : C(Torus2, OneFormVal 𝔤))
      refine ⟨?_, hY.congr' ?_⟩
      · rw [tendsto_pure_left]
        intro s hs
        change negHolderNorm (-κ) (Z 0 - Y) ∈ s
        rw [hZero, sub_self, hNorm0]
        exact mem_of_mem_nhds hs
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [hPos s hs.1, ← negHolderNorm_neg, neg_sub]
    · have hIoc : Ioc 0 T ∈ 𝓝[Icc 0 T] t :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
      have hCont : ContinuousWithinAt F (Ioc 0 T) t :=
        (continuousOn_roughDeTurckPathSlice_of_slab hA.continuousOn) t ⟨ht0, ht.2⟩
      have hFc : ContinuousWithinAt F (Icc 0 T) t := hCont.mono_of_mem_nhdsWithin hIoc
      have hlim := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hFc.tendsto
        (fun s => isRepresentedBy_torusContinuousTestDual (F s))
        (isRepresentedBy_torusContinuousTestDual (F t))
      rw [hPos t ht0]
      exact hlim.congr' (eventually_of_mem hIoc fun s hs => by
        change negHolderNorm (-κ) (P (F s) - P (F t)) = negHolderNorm (-κ) (Z s - P (F t))
        rw [hPos s hs.1])

/-- The terminally gauged path extends continuously to the rough action of
the initial gauge on the sum of the background and perturbation data. -/
theorem exists_backgroundGaugeAction_negHolderTrace {κ T : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) {B u : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hg₀ : IsHolderGauge S (1 - κ) (g 0))
    (hGaugeTrace : Tendsto
      (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g 0)))
      (𝓝[Icc 0 T] 0) (𝓝 0))
    {W : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t)) :
    ∃ B₀ : C(Torus2, OneFormVal 𝔤), ⇑B₀ = B 0 ∧
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) Z ∧
        IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + W 0) (Z 0) ∧
        ∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (S.matrixGaugeActionConn (g t) (B t + u t)) := by
  let U (t : ℝ) := B t + u t
  let A (t : ℝ) := S.matrixGaugeActionConn (g t) (U t)
  have hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := (hB.mono (prod_mono_left Ioc_subset_Icc_self)).add hu
  have hA : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := S.contDiffOn_matrixGaugeActionConn_Ioc (g := g) (U := U) hg hU
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hB₀ := coe_roughDeTurckPathSlice_of_slab h0 hB
  obtain ⟨V, hV, hV₀, hRepV⟩ := exists_backgroundSum_negHolderTrace hT hκ hB hu hB₀ hW hRep
  obtain ⟨Y, hAction, _⟩ := existsUnique_isGaugeActionConn_of_multiplier S hg₀ (hV.1 0 h0)
  have hAt : Tendsto
      (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g s)))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    refine (hGaugeTrace.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)).congr fun s => ?_
    rw [← holderNormLtOne_neg ⟨(by linarith [hg₀.1]), hg₀.2.1⟩
      (gaugeMatrix S (g s) - gaugeMatrix S (g 0)), neg_sub]
  have hZlim : Tendsto
      (fun t => negHolderNorm (-κ) (Y - torusContinuousTestDual (roughDeTurckPathSlice A t)))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    refine tendsto_negHolderNorm_gaugePath_trace S (B := U) hAction
      (fun t ht => contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht)
      (fun t ht => contDiff_torusLift_slice (f := U) hU ht) hRepV ?_
      ((hV.2 0 h0).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)) hAt
    intro t ht
    change IsRepresentedBy (torusContinuousTestDual (roughDeTurckPathSlice A t)) (A t)
    rw [← coe_roughDeTurckPathSlice_of_slab ht hA]
    exact isRepresentedBy_torusContinuousTestDual (roughDeTurckPathSlice A t)
  obtain ⟨Z, hZ, hZ₀, hRepZ⟩ := isContNegHolderOn_of_smooth_slab_and_trace hT hκ hA hZlim
  refine ⟨roughDeTurckPathSlice B 0, hB₀, Z, hZ, ?_, hRepZ⟩
  rw [hZ₀, add_comm, ← hV₀]
  exact hAction

/-- The prescribed-horizon trajectory gives a positive-time Yang–Mills flow and the
rough action of its terminal gauge at time zero, with the same DeTurck remainder. -/
theorem exists_rough_yangMills_with_terminalGauge_on_prescribed_horizon {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤},
      IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal *
      T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤),
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        IsContNegHolderOn (-κ) (Icc 0 T₀) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 T₀) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T₀ ∧
        (∀ s ∈ Ioc 0 T₀, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 T₀, IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ T₀ B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        (∀ x, g T₀ x = 1) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
          (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T₀) t) ∧
        (∀ t ∈ Icc 0 T₀, IsHolderGauge S (1 - κ) (g t)) ∧
        (∀ t ∈ Icc 0 T₀, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T₀] t) (𝓝 0)) ∧
        IsYMFlowOn S (Ioc 0 T₀) B_g ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, HasDerivWithinAt (fun s => B_g s x)
          (-covDivCurvature S (B_g t) x) (Ioc 0 T₀) t) ∧
        ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T₀) Z ∧
        IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
        ∀ t ∈ Ioc 0 T₀, IsRepresentedBy (Z t) (B_g t) := by
  obtain ⟨Cstar, hCstar, hSolve⟩ := runningJet_classical_firstExit_on_prescribed_horizon S hκ hκ'
  refine ⟨Cstar, hCstar, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨u, W, G, A, D, H, X, hu, hPDE, hX₀, _, hRun, _, hJets, hW, hW₀, hG, hInt, hForce,
    hMild, hRemainder, _⟩ := hSolve hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨g, hg, hEnd, hODE, hHolder, hCont⟩ :=
    S.exists_backgroundTerminalGauge_with_littleHolderTrace hT₀ hT₁ hκ hκ'
      (B := B) (u := fun t => u t) hB.1 hu A D H X hX₀
      (fun s => hRun s s ⟨s.2.1, le_rfl⟩) (fun s hs x => (hJets s hs x).2)
  have hYM := S.isYMFlowOn_matrixGaugeActionConn_of_background_ode
    (B := B) (u := fun t => u t) (g := g) hB.1 hu hg hPDE hODE
  have h0 : (0 : ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hT₀.le⟩
  obtain ⟨B₀, hB₀, Z, hZ, hInitial, hRepZ⟩ := S.exists_backgroundGaugeAction_negHolderTrace
    (B := B) (u := fun t => u t) (g := g) hT₀ hκ hB.1 hu hg (hHolder 0 h0) (hCont 0 h0)
      hW (fun t ht => (hMild t ht).1)
  rw [hW₀] at hInitial
  exact ⟨u, W, G, g, B₀, Z, hu, hW, hW₀, hG, hInt, hForce, hMild, hRemainder, hg, hEnd, hODE,
    hHolder, hCont, hYM, (fun t ht x => hasDerivWithinAt_YMFlow_Ioc S hYM ht x),
    hB₀, hZ, hInitial, hRepZ⟩

end ElementwiseNorm

end YangMillsGlobal.YMHSetting

end
