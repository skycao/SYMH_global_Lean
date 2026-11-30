/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.InvNorm.RelativeGaugeClassicalTrajectory
public import YangMillsGlobal.YMFlow.DeTurck.RoughComparison
public import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.GaugeCovarianceHiggs
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Short-time connection comparison and Higgs heat gauge transport (internal) -/

public section

open Filter Set YangMillsGlobal.Proofs.RoughDeTurckResearch
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.YMHSetting

noncomputable local instance relativeComparisonMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

section TracedFieldPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_pathSlice_of_slab {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn (roughDeTurckPathSlice f) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  let H : C(I × Torus2, E) := ⟨_, continuous_torusLift_slab hf⟩
  apply H.curry.continuous.congr
  intro s
  apply ContinuousMap.ext
  intro x
  exact (roughDeTurckPathSlice_apply (H.curry s).continuous x).symm

omit [FiniteDimensional ℝ E] in
private theorem coe_pathSlice_of_slab {B : ℝ → Torus2 → E} {I : Set ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) : ⇑(roughDeTurckPathSlice B t) = B t :=
  funext (roughDeTurckPathSlice_apply
    (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hB ht).continuous))

private theorem negHolderNorm_zero_of_neg' {α : ℝ} (hα : α < 0) :
    negHolderNorm α (0 : TestDual (E)) = 0 := by
  have : CompleteSpace (E) := FiniteDimensional.complete ℝ E
  simpa using (isRepresentedBy_torusContinuousTestDual
    (0 : C(Torus2, E))).negHolderNorm_le hα 0

/-- Positive-time continuous-field distributions, with prescribed value `Y` at `t = 0`. -/
private noncomputable def tracedFieldPath (Y : TestDual (E))
    (B : ℝ → Torus2 → E) (t : ℝ) : TestDual (E) :=
  if t = 0 then Y else torusContinuousTestDual (roughDeTurckPathSlice B t)

omit [FiniteDimensional ℝ E] in
private theorem tracedFieldPath_zero (Y : TestDual (E)) (B : ℝ → Torus2 → E) :
    tracedFieldPath Y B 0 = Y := ite_eq_left rfl

omit [FiniteDimensional ℝ E] in
private theorem tracedFieldPath_of_pos {Y : TestDual (E)}
    {B : ℝ → Torus2 → E} {t : ℝ} (ht : 0 < t) :
    tracedFieldPath Y B t = torusContinuousTestDual (roughDeTurckPathSlice B t) :=
      ite_eq_right ht.ne'

omit [FiniteDimensional ℝ E] in
private theorem isRepresentedBy_tracedFieldPath {Y : TestDual (E)}
    {B : ℝ → Torus2 → E} {τ : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 τ ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 τ) :
    IsRepresentedBy (tracedFieldPath Y B t) (B t) := by
  have h := isRepresentedBy_torusContinuousTestDual (roughDeTurckPathSlice B t)
  rw [coe_pathSlice_of_slab hB ht] at h
  rwa [tracedFieldPath_of_pos ht.1]

/-- A slab-smooth field whose represented distributions converge to `Y` at `0⁺`
extends by `Y` to a `C⁰_t 𝒞^{-κ}` path on `[0, τ]`. -/
private theorem isContNegHolderOn_tracedFieldPath {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    {B : ℝ → Torus2 → E} {Y : TestDual (E)}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 τ ×ˢ univ))
    (hY : Tendsto (fun t => negHolderNorm (-κ) (Y - tracedFieldPath Y B t))
      (𝓝[Ioc 0 τ] 0) (𝓝 0)) :
    IsContNegHolderOn (-κ) (Icc 0 τ) (tracedFieldPath Y B) := by
  have : CompleteSpace (E) := FiniteDimensional.complete ℝ E
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  let F := roughDeTurckPathSlice B
  let r (m : ℕ) : ℝ := τ / ((m + 1 : ℕ) : ℝ)
  have hr (m : ℕ) : r m ∈ Ioc 0 τ :=
    ⟨div_pos hτ (Nat.cast_pos.mpr m.succ_pos),
      div_le_self hτ.le (Nat.one_le_cast.mpr m.succ_pos)⟩
  have hrLim : Tendsto r atTop (𝓝[Ioc 0 τ] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_div_atTop_nhds_zero_nat τ).comp
      (tendsto_add_atTop_nat 1), .of_forall hr⟩
  have hSeq := hY.comp hrLim
  have hYd : IsDistribution Y := by
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp hSeq 1 one_pos).exists
    have hd : IsDistribution (Y - tracedFieldPath Y B (r m)) := by
      by_contra h
      exact (ne_top_of_le_ne_top ENNReal.one_ne_top hm) (by simp [negHolderNorm, h])
    rw [tracedFieldPath_of_pos (hr m).1] at hd
    change IsDistribution (Y - torusContinuousTestDual (F (r m))) at hd
    simpa only [sub_add_cancel] using hd.add (isDistribution_torusContinuousTestDual (F (r m)))
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases ht.1.eq_or_lt with h0 | ht0
    · subst h0
      rw [tracedFieldPath_zero]
      exact ⟨hYd, fun m => B (r m), fun m => tracedFieldPath Y B (r m),
        fun m => ⟨contDiff_torusLift_slice hB (hr m), isRepresentedBy_tracedFieldPath hB (hr m)⟩,
        hSeq⟩
    · rw [tracedFieldPath_of_pos ht0]
      exact torusContinuousTestDual_mem_negHolderSpace hα _
  · rcases ht.1.eq_or_lt with h0 | ht0
    · subst h0
      rw [tracedFieldPath_zero, ← Ioc_insert_left hτ.le, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, hY.congr' (.of_forall fun s => by rw [← negHolderNorm_neg, neg_sub])⟩
      rw [tendsto_pure_left]
      intro s hs
      show negHolderNorm (-κ) (tracedFieldPath Y B 0 - Y) ∈ s
      rw [tracedFieldPath_zero, sub_self, negHolderNorm_zero_of_neg' hα]
      exact mem_of_mem_nhds hs
    · have hIoc : Ioc 0 τ ∈ 𝓝[Icc 0 τ] t :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
      have hFc : ContinuousWithinAt F (Icc 0 τ) t :=
        ((continuousOn_pathSlice_of_slab hB.continuousOn) t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin hIoc
      have hlim := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hFc.tendsto
        (fun s => isRepresentedBy_torusContinuousTestDual (F s))
        (isRepresentedBy_torusContinuousTestDual (F t))
      rw [tracedFieldPath_of_pos ht0]
      exact hlim.congr' (eventually_of_mem hIoc fun s hs => by
        simp only [tracedFieldPath_of_pos hs.1, F])

end TracedFieldPath

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The actual relative gauge transforms the DeTurck field into any other
DeTurck field whose represented trace is the rough gauge action of the original
trace, on a common short positive interval. The comparison retains the
relative gauge's time equation. -/
theorem exists_actualRelativeGauge_eqOn_of_gaugeActionTrace
    {κ T₀ K M₀' : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ 1)
    (U : ℝ → C(Torus2, OneFormVal 𝔤)) (hUc : ContinuousOn U (Ioc 0 T₀))
    (hU : IsDeTurckOn S (Ioc 0 T₀) (fun t x => U t x))
    (hUK : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖U t‖ ≤ K)
    {W : ℝ → TestDual (OneFormVal 𝔤)} (hW : IsContNegHolderOn (-κ) (Icc 0 T₀) W)
    (hRep : ∀ s ∈ Ioc 0 T₀, IsRepresentedBy (W s) (U s))
    {Y : TestDual (OneFormVal 𝔤)} (hAct : IsGaugeActionConn S κ g (W 0) Y)
    {U' : ℝ → Torus2 → OneFormVal 𝔤} (hU' : IsDeTurckOn S (Ioc 0 T₀) U')
    {W' : ℝ → TestDual (OneFormVal 𝔤)} (hW' : IsContNegHolderOn (-κ) (Icc 0 T₀) W')
    (hW'0 : W' 0 = Y) (hRep' : ∀ s ∈ Ioc 0 T₀, IsRepresentedBy (W' s) (U' s))
    (h₀' : ∀ s ∈ Ioc 0 T₀, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀') :
    ∃ τ ∈ Ioc (0 : ℝ) T₀, ∃ k : ℝ → Torus2 → S.G,
      (∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (k t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        HasDerivAt (fun s => gaugeMatrix S (k s) x)
          (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
            divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (k t)))
        (𝓝[Ioc 0 τ] 0) (𝓝 0) ∧
      EqOn (fun t => S.matrixGaugeActionConn (k t) (U t)) U' (Ioc 0 τ) := by
  have hκ₀ : 0 < κ := by linarith [hg.2.1]
  have hκ₁ : κ < 1 / 2 := by linarith [hg.1]
  obtain ⟨τ, hτ, k, hSmooth, hTime, hDeTurck, hTrace, M, hM⟩ :=
    S.exists_actualRelativeGauge_isDeTurckOn hg hT₀ hT₀₁ U hUc hU hUK
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 T₀ := Ioc_subset_Ioc_right hτ.2
  have hsubI : Icc (0 : ℝ) τ ⊆ Icc 0 T₀ := Icc_subset_Icc_right hτ.2
  let B (t : ℝ) : Torus2 → OneFormVal 𝔤 := S.matrixGaugeActionConn (k t) (U t)
  let Z := tracedFieldPath Y B
  have hRepZ (s : ℝ) (hs : s ∈ Ioc 0 τ) : IsRepresentedBy (Z s) (B s) :=
    isRepresentedBy_tracedFieldPath hDeTurck.1 hs
  have hZ0 : Tendsto (fun t => negHolderNorm (-κ) (Y - Z t)) (𝓝[Ioc 0 τ] 0) (𝓝 0) :=
    tendsto_negHolderNorm_gaugePath_trace S (T := τ) (B := fun t => ⇑(U t)) hAct hSmooth
      (fun t ht => contDiff_torusLift_slice (f := fun s x => U s x) hU.1 (hsub ht))
      (fun t ht => hRep t (hsub ht)) hRepZ
      ((hW.2 0 ⟨le_rfl, hT₀.le⟩).mono_left
        (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans hsubI)))
      hTrace
  have hZ : IsContNegHolderOn (-κ) (Icc 0 τ) Z :=
    isContNegHolderOn_tracedFieldPath hκ₀ hτ.1 hDeTurck.1 hZ0
  have hU'τ : IsDeTurckOn S (Ioc 0 τ) U' :=
    ⟨hU'.1.mono (fun _ hp => ⟨hsub hp.1, hp.2⟩),
      fun t ht x => hU'.2 t (interior_mono hsub ht) x⟩
  have hW'τ : IsContNegHolderOn (-κ) (Icc 0 τ) W' :=
    ⟨fun t ht => hW'.1 t (hsubI ht),
      fun t ht => (hW'.2 t (hsubI ht)).mono_left (nhdsWithin_mono _ hsubI)⟩
  have hEq : Z 0 = W' 0 := (tracedFieldPath_zero Y B).trans hW'0.symm
  obtain ⟨τ', hτ', hEqOn⟩ :=
    Proofs.RoughDeTurckResearch.exists_short_isDeTurckOn_eq_of_common_trace_of_value_bounds S
      hκ₀ hκ₁ hτ.1 (hτ.2.trans hT₀₁) hDeTurck hU'τ hZ hW'τ hEq hRepZ
      (fun s hs => hRep' s (hsub hs)) hM (fun s hs => h₀' s (hsub hs))
  exact ⟨τ', ⟨hτ'.1, hτ'.2.trans hτ.2⟩, k,
    fun t ht => hSmooth t (Ioc_subset_Ioc_right hτ'.2 ht),
    fun t ht => hTime t (Ioc_subset_Ioc_right hτ'.2 ht),
    hTrace.mono_left (nhdsWithin_mono _ (Ioc_subset_Ioc_right hτ'.2)), hEqOn⟩

/-- Relative DeTurck comparison for jointly smooth fields with pointwise weighted bounds. -/
theorem exists_actualRelativeGauge_eqOn_of_gaugeActionTrace_field
    {κ T₀ K K' : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ 1)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T₀) U) (hU' : IsDeTurckOn S (Ioc 0 T₀) U')
    (hK : ∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖U t x‖ ≤ K)
    (hK' : ∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖U' t x‖ ≤ K')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T₀) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T₀) W')
    (hRep : ∀ t ∈ Ioc 0 T₀, IsRepresentedBy (W t) (U t))
    (hRep' : ∀ t ∈ Ioc 0 T₀, IsRepresentedBy (W' t) (U' t))
    (hAct : IsGaugeActionConn S κ g (W 0) (W' 0)) :
    ∃ τ ∈ Ioc (0 : ℝ) T₀, ∃ k : ℝ → Torus2 → S.G,
      (∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (k t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) τ, ∀ x : Torus2,
        HasDerivAt (fun s => gaugeMatrix S (k s) x)
          (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
            divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (k t)))
        (𝓝[Ioc 0 τ] 0) (𝓝 0) ∧
      EqOn (fun t => S.matrixGaugeActionConn (k t) (U t)) U' (Ioc 0 τ) := by
  let F := roughDeTurckPathSlice U
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T₀) : ⇑(F t) = U t := coe_pathSlice_of_slab hU.1 ht
  have hFc : ContinuousOn F (Ioc 0 T₀) := continuousOn_pathSlice_of_slab hU.1.continuousOn
  have hFd : IsDeTurckOn S (Ioc 0 T₀) (fun t x => F t x) := by
    refine ⟨hU.1.congr (fun z hz => (congrFun (hF z.1 hz.1) _)), fun t ht x => ?_⟩
    have hSlab : ∀ᶠ s in 𝓝 t, s ∈ Ioc 0 T₀ := mem_interior_iff_mem_nhds.mp ht
    have hNear : (fun s => F s x) =ᶠ[𝓝 t] fun s => U s x :=
      hSlab.mono fun s hs => congrFun (hF s hs) x
    simpa only [hF t (interior_subset ht)] using (hU.2 t ht x).congr_of_eventuallyEq hNear
  have hFbound (t : ℝ) (ht : t ∈ Ioc 0 T₀) : t ^ (κ / 2) * ‖F t‖ ≤ K := by
    have hw : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
    have hK₀ : 0 ≤ K :=
      (mul_nonneg hw (norm_nonneg _)).trans (hK t ht (torusProj 0))
    rw [← Real.norm_of_nonneg hw, ← norm_smul]
    apply (ContinuousMap.norm_le _ hK₀).mpr
    intro x
    simpa only [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hw, hF t ht]
      using hK t ht x
  obtain ⟨τ, hτ, k, hs, hd, hl, he⟩ :=
    S.exists_actualRelativeGauge_eqOn_of_gaugeActionTrace hg hT₀ hT₀₁ F hFc hFd hFbound hW
      (fun t ht => by rw [hF t ht]; exact hRep t ht) hAct hU' hW' rfl hRep' hK'
  refine ⟨τ, hτ, k, hs, fun t ht x => ?_, hl, fun t ht => ?_⟩
  · simpa only [hF t (Ioc_subset_Ioc_right hτ.2 ht)] using hd t ht x
  · simpa only [hF t (Ioc_subset_Ioc_right hτ.2 ht)] using he ht

/-- The constant smooth approximating sequence of a gauge has zero Hölder defect. -/
private theorem tendsto_holderNormLtOne_gaugeMatrix_sub_self {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (g : Torus2 → S.G) :
    Tendsto (fun _ : ℕ => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S g))
      atTop (𝓝 0) := by
  simp [holderNormLtOne, hα₀, hα₁]

/-- A fixed smooth gauge transports the covariant heat propagation of `Φ` along `B` to that
of the gauge-transformed datum along `g • B`. Internal helper for `lemma:invnorm-well-def`. -/
theorem isCovHeatPropagation_ρ_matrixGaugeActionConn_fixed
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {Φ Φ' : TestDual V} (hAct : IsGaugeActionHiggs S κ g Φ Φ')
    {Ψ : ℝ → Torus2 → V}
    (hΨ : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ Ψ) :
    IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T
      (fun t => S.matrixGaugeActionConn g (B t)) Φ' (fun t x => S.ρ (g x) (Ψ t x)) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hcl, ⟨w, hw, hw0, hwRep⟩, C, hC⟩ := hΨ
  let Ψ' : ℝ → Torus2 → V := fun t x => S.ρ (g x) (Ψ t x)
  have hΨ'slab : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => Ψ' q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := by
    have hR : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => S.representationOperator (g (torusProj q.2))) :=
      (S.contDiff_representationOperator_of_isSmoothGauge hg).comp contDiff_snd
    exact (hR.contDiffOn.clm_apply hcl.1).congr fun q _ =>
      (S.representationOperator_apply _ _).symm
  have hcl' : IsClassicalSolOn (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn g (B t))) (Ioc 0 T) Ψ' := by
    refine ⟨hΨ'slab, fun t ht x => ?_⟩
    have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 (interior_subset ht)).of_le (by simp)
    exact S.hasDerivAt_ρ_covLap_of_isClassicalSolOn g hg B hcl ht hBt x
  let Z := tracedFieldPath Φ' Ψ'
  have hRepZ (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (Z s) (Ψ' s) :=
    isRepresentedBy_tracedFieldPath hΨ'slab hs
  have hβ₀ : 0 < 1 - κ := (by norm_num : (0 : ℝ) < 1 / 2).trans hAct.1.1
  have hG := S.tendsto_holderNormLtOne_gaugeMatrix_sub_self hβ₀ hAct.1.2.1 g
  have hW : Tendsto (fun t => negHolderNorm (-κ) (Φ - w t)) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
    ((hw.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)).congr
      fun t => by rw [hw0, ← negHolderNorm_neg (-κ) (w t - Φ), neg_sub]
  have hZ0 : Tendsto (fun t => negHolderNorm (-κ) (Φ' - Z t)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hx).2
    let y (m : ℕ) : ℝ := x (m + N)
    have hy (m : ℕ) : y m ∈ Ioc 0 T := hN (m + N) (Nat.le_add_left N m)
    have hyl : Tendsto y atTop (𝓝[Ioc 0 T] 0) := hx.comp (tendsto_add_atTop_nat N)
    have hlim := hAct.2.2 (fun _ => g) (fun m => Ψ (y m)) (fun m => w (y m))
      (fun m => Z (y m))
      (fun m => ⟨hg, contDiff_torusLift_slice hcl.1 (hy m), hwRep _ (hy m), hRepZ _ (hy m)⟩)
      hG (hW.comp hyl)
    exact (tendsto_add_atTop_iff_nat
      (f := (fun t => negHolderNorm (-κ) (Φ' - Z t)) ∘ x) N).mp hlim
  have hZ : IsContNegHolderOn (-κ) (Icc 0 T) Z :=
    isContNegHolderOn_tracedFieldPath hκ hT hΨ'slab hZ0
  refine ⟨hcl', ⟨Z, hZ, tracedFieldPath_zero Φ' Ψ', hRepZ⟩, C, fun t ht x => ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hC t ht x

end YangMillsGlobal.YMHSetting

end
