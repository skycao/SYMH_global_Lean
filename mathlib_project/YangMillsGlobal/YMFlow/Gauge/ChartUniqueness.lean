/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartDeTurckPath
public import YangMillsGlobal.YMFlow.Gauge.ExpChart
public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.YMFlow.Gauge.ForwardGaugeComparison
import YangMillsGlobal.YMFlow.DeTurck.RoughComparison
import YangMillsGlobal.YMFlow.SmoothUniqueness
import Mathlib.Topology.ContinuousMap.Algebra
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

/-! # Yang–Mills uniqueness through the exponential-chart gauge

The two chart gauges yield DeTurck paths with the same trace. Rough
DeTurck uniqueness, the forward gauge equation, and smooth Yang–Mills
uniqueness then identify the flows on the full interval.
-/

public section

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance chartUniquenessMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- `C⁰_t 𝒞^α_x` restricts to smaller time sets. -/
theorem isContNegHolderOn_mono_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {I J : Set ℝ} {u : ℝ → TestDual E} (h : IsContNegHolderOn α I u) (hJI : J ⊆ I) :
    IsContNegHolderOn α J u :=
  ⟨fun t ht => h.1 t (hJI ht), fun t ht => (h.2 t (hJI ht)).mono_left (nhdsWithin_mono t hJI)⟩

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

theorem isDeTurckOn_mono_chart {I J : Set ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (h : IsDeTurckOn S I U) (hJI : J ⊆ I) : IsDeTurckOn S J U :=
  ⟨h.1.mono (prod_mono hJI Subset.rfl), fun t ht x => h.2 t (interior_mono hJI ht) x⟩

theorem isYMFlowOn_mono_chart {I J : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (h : IsYMFlowOn S I B) (hJI : J ⊆ I) : IsYMFlowOn S J B :=
  ⟨h.1.mono (prod_mono hJI Subset.rfl), fun t ht x => h.2 t (interior_mono hJI ht) x⟩

/-- The matrix adjoint action is injective. -/
theorem matrixAdjointOperator_injective_chart (k : S.G) :
    Function.Injective (S.matrixAdjointOperator k) := by
  intro X Y h
  have h1 := congrArg S.ι h
  rw [S.iota_matrixAdjointOperator, S.iota_matrixAdjointOperator] at h1
  apply S.ι_injective
  have hL : ((k⁻¹).1 : GaugeMatrixSpace n) * k.1 = 1 :=
    congrArg (fun m : S.G => (m.1 : GaugeMatrixSpace n)) (inv_mul_cancel k)
  have key (Z : 𝔤) : ((k⁻¹).1 : GaugeMatrixSpace n) *
      ((k.1 : GaugeMatrixSpace n) * S.ι Z * (k⁻¹).1) * k.1 = S.ι Z := by
    rw [show ((k⁻¹).1 : GaugeMatrixSpace n) * ((k.1 : GaugeMatrixSpace n) * S.ι Z * (k⁻¹).1) *
        k.1 = (((k⁻¹).1 : GaugeMatrixSpace n) * k.1) * S.ι Z *
          (((k⁻¹).1 : GaugeMatrixSpace n) * k.1) by simp only [mul_assoc],
      hL, one_mul, mul_one]
  exact (key X).symm.trans
    ((congrArg (fun A : GaugeMatrixSpace n => ((k⁻¹).1 : GaugeMatrixSpace n) * A * k.1) h1).trans
      (key Y))

/-- Inverse gauge cancellation: the same gauge acting on two connections. -/
theorem eq_of_matrixGaugeActionConn_eq_chart (k : Torus2 → S.G)
    {A A' : Torus2 → OneFormVal 𝔤}
    (h : S.matrixGaugeActionConn k A = S.matrixGaugeActionConn k A') : A = A' := by
  funext x
  apply PiLp.ext
  intro j
  have hj := congrArg (fun v : OneFormVal 𝔤 => v j) (congrFun h x)
  simp only [matrixGaugeActionConn, PiLp.toLp_apply, sub_left_inj] at hj
  exact S.matrixAdjointOperator_injective_chart (k x) hj

open scoped Matrix.Norms.Operator in
private theorem contDiff_gaugeExpMatrix_entry_chart (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : 𝔤 => S.gaugeExpMatrix u i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp S.contDiff_gaugeExpMatrix

/-- The chart gauge along a continuous jet path is continuous in time at each point. -/
theorem continuousOn_gaugeExpElement_chartPath {τ : ℝ} (hτ : 0 ≤ τ)
    (J : C(Icc (0 : ℝ) τ, torusC1Submodule 𝔤)) (x : Torus2) (s : Set ℝ) :
    ContinuousOn (fun r => ((S.gaugeExpElement ((J (projIcc (0 : ℝ) τ hτ r)).1.1 x)).1 :
      GaugeMatrixSpace n)) s := by
  have hE : ContDiff ℝ (⊤ : ℕ∞) (S.gaugeExpMatrix : 𝔤 → GaugeMatrixSpace n) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => S.contDiff_gaugeExpMatrix_entry_chart i j
  have hval : Continuous fun r : ℝ => (J (projIcc (0 : ℝ) τ hτ r)).1.1 x :=
    (ContinuousMap.evalCLM ℝ x : C(Torus2, 𝔤) →L[ℝ] 𝔤).continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp (J.continuous.comp continuous_projIcc)))
  simp only [S.coe_gaugeExpElement]
  exact (hE.continuous.comp hval).continuousOn

/-- A zero-start jet path gives the identity gauge at time zero. -/
theorem gaugeExpElement_chartPath_zero {τ : ℝ} (hτ : 0 ≤ τ)
    (J : C(Icc (0 : ℝ) τ, torusC1Submodule 𝔤)) (hJ₀ : J ⟨0, le_rfl, hτ⟩ = 0) (x : Torus2) :
    S.gaugeExpElement ((J (projIcc (0 : ℝ) τ hτ 0)).1.1 x) = 1 := by
  rw [projIcc_of_mem hτ (show (0 : ℝ) ∈ Icc (0 : ℝ) τ from ⟨le_rfl, hτ⟩), hJ₀]
  exact S.gaugeExpElement_zero

/-- Equal gauge-transformed paths, gauges with equal starts and the forward gauge equation
`(∂ₜk)k⁻¹ = ι(−div(k·B))` force equal backgrounds on the slab. Internal helper. -/
theorem eqOn_Ioc_of_matrixGaugeActionConn_eq_of_forwardGauge {τ : ℝ} (hτ : 0 < τ)
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} {k k' : ℝ → Torus2 → S.G}
    (hk : ∀ x, ContinuousOn (fun s => ((k s x).1 : GaugeMatrixSpace n)) (Icc 0 τ))
    (hk' : ∀ x, ContinuousOn (fun s => ((k' s x).1 : GaugeMatrixSpace n)) (Icc 0 τ))
    (h0 : ∀ x, k 0 x = k' 0 x)
    (hU : ∀ s ∈ Ioc 0 τ,
      S.matrixGaugeActionConn (k s) (B s) = S.matrixGaugeActionConn (k' s) (B' s))
    (hd : ∀ s ∈ Ioo 0 τ, ∀ x, HasDerivAt (fun r => ((k r x).1 : GaugeMatrixSpace n))
      (S.ι (-divFlat (S.matrixGaugeActionConn (k s) (B s)) x) * (k s x).1) s)
    (hd' : ∀ s ∈ Ioo 0 τ, ∀ x, HasDerivAt (fun r => ((k' r x).1 : GaugeMatrixSpace n))
      (S.ι (-divFlat (S.matrixGaugeActionConn (k' s) (B' s)) x) * (k' s x).1) s) :
    ∀ t ∈ Ioc 0 τ, B t = B' t := by
  intro t ht
  have hkt : k t = k' t := by
    funext x
    refine eqOn_of_forwardGauge_hasDerivAt S hτ (g := fun s => k s x) (h := fun s => k' s x)
      (W := fun s => S.ι (-divFlat (S.matrixGaugeActionConn (k s) (B s)) x))
      (hk x) (hk' x) (h0 x) (fun s hs => hd s hs x) (fun s hs => ?_) (Ioc_subset_Icc_self ht)
    have h' := hd' s hs x
    rw [← hU s (Ioo_subset_Ioc_self hs)] at h'
    exact h'
  have h := hU t ht
  rw [← hkt] at h
  exact S.eq_of_matrixGaugeActionConn_eq_chart (k t) h

/-- Extension lemma: equality of two smooth Yang–Mills flows on a short slab `(0, τ]`
extends to `(0, T]` by smooth uniqueness on `[τ, T]`. Internal helper. -/
theorem eqOn_Ioc_of_isYMFlowOn_of_eqOn_short {T τ : ℝ} {B B' : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hB' : IsYMFlowOn S (Ioc 0 T) B')
    (hτ : 0 < τ) (_hτT : τ ≤ T) (hEq : ∀ t ∈ Ioc 0 τ, B t = B' t) :
    ∀ t ∈ Ioc 0 T, B t = B' t := by
  have hsub : Icc τ T ⊆ Ioc 0 T := fun s hs => ⟨hτ.trans_le hs.1, hs.2⟩
  have hLate := isYMFlowOn_Icc_unique S (S.isYMFlowOn_mono_chart hB hsub)
    (S.isYMFlowOn_mono_chart hB' hsub) (hEq τ ⟨hτ, le_rfl⟩)
  intro t ht
  rcases le_total t τ with htτ | hτt
  · exact hEq t ⟨ht.1, htτ⟩
  · exact hLate t ⟨hτt, ht.2⟩

/-- Near-zero equality: two initial-class flows with the same data and `T ≤ 1` agree on a
short slab `(0, τ]`. Internal helper (L6600–6617, up to "at least on `[0, T₁]`"). -/
theorem exists_eqOn_short_of_isInitialClassFlow_chart {κ T : ℝ} (hκ : 0 < κ)
    (hκ₁ : κ < 1 / 2) (hT₁ : T ≤ 1) {A₀ : TestDual (OneFormVal 𝔤)}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) (hB' : IsInitialClassFlow S κ T A₀ B') :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 τ, B t = B' t := by
  obtain ⟨⟨hT, hBf, A, hA, hA0, hRep⟩, -, hDF⟩ := hB
  obtain ⟨⟨-, hBf', A', hA', hA0', hRep'⟩, -, hDF'⟩ := hB'
  -- the two chart paths
  obtain ⟨b, hb, τ, J, f, Z, hJ₀, hf₀, hJ, hZ, hZ₀, hU, hZRep, -, hGauge, M₀, hM₀⟩ :=
    S.exists_gaugeExpChartMild_deTurck_with_gaugeTrace hκ hκ₁ hT hT₁ hBf hDF hA hRep
  obtain ⟨b', hb', τ', J', f', Z', hJ₀', hf₀', hJ', hZ', hZ₀', hU', hZRep', -,
    hGauge', M₀', hM₀'⟩ :=
    S.exists_gaugeExpChartMild_deTurck_with_gaugeTrace hκ hκ₁ hT hT₁ hBf' hDF' hA' hRep'
  -- the common short slab
  have hτ₀ : 0 < min (τ : ℝ) (τ' : ℝ) := lt_min τ.2.1 τ'.2.1
  have hτ₀τ : min (τ : ℝ) (τ' : ℝ) ≤ τ := min_le_left _ _
  have hτ₀τ' : min (τ : ℝ) (τ' : ℝ) ≤ τ' := min_le_right _ _
  have hτ₀₁ : min (τ : ℝ) (τ' : ℝ) ≤ 1 := hτ₀τ.trans (τ.2.2.trans hT₁)
  have hsub : Ioc 0 (min (τ : ℝ) (τ' : ℝ)) ⊆ Ioc 0 (τ : ℝ) := Ioc_subset_Ioc_right hτ₀τ
  have hsub' : Ioc 0 (min (τ : ℝ) (τ' : ℝ)) ⊆ Ioc 0 (τ' : ℝ) := Ioc_subset_Ioc_right hτ₀τ'
  have hsubI : Icc 0 (min (τ : ℝ) (τ' : ℝ)) ⊆ Icc 0 (τ : ℝ) := Icc_subset_Icc_right hτ₀τ
  have hsubI' : Icc 0 (min (τ : ℝ) (τ' : ℝ)) ⊆ Icc 0 (τ' : ℝ) := Icc_subset_Icc_right hτ₀τ'
  -- common trace and the rough DeTurck equality
  obtain ⟨τ₁, hτ₁, hEq⟩ :=
    Proofs.RoughDeTurckResearch.exists_short_isDeTurckOn_eq_of_common_trace_of_value_bounds S
      hκ hκ₁ hτ₀ hτ₀₁ (S.isDeTurckOn_mono_chart hU hsub) (S.isDeTurckOn_mono_chart hU' hsub')
      (isContNegHolderOn_mono_chart hZ hsubI) (isContNegHolderOn_mono_chart hZ' hsubI')
      (hZ₀.trans (hA0.trans (hZ₀'.trans hA0').symm))
      (fun s hs => hZRep s (hsub hs)) (fun s hs => hZRep' s (hsub' hs))
      (fun s hs x => hM₀ s (hsub hs) x) (fun s hs x => hM₀' s (hsub' hs) x)
  have hτ₁τ : τ₁ ≤ τ := hτ₁.2.trans hτ₀τ
  have hτ₁τ' : τ₁ ≤ τ' := hτ₁.2.trans hτ₀τ'
  -- forward gauge uniqueness and inverse gauge cancellation
  refine ⟨τ₁, ⟨hτ₁.1, hτ₁τ.trans τ.2.2⟩, ?_⟩
  exact S.eqOn_Ioc_of_matrixGaugeActionConn_eq_of_forwardGauge hτ₁.1
    (k := fun s x => S.gaugeExpElement ((J (projIcc (0 : ℝ) (τ : ℝ) τ.2.1.le s)).1.1 x))
    (k' := fun s x => S.gaugeExpElement ((J' (projIcc (0 : ℝ) (τ' : ℝ) τ'.2.1.le s)).1.1 x))
    (fun x => S.continuousOn_gaugeExpElement_chartPath τ.2.1.le J x _)
    (fun x => S.continuousOn_gaugeExpElement_chartPath τ'.2.1.le J' x _)
    (fun x => (S.gaugeExpElement_chartPath_zero τ.2.1.le J hJ₀ x).trans
      (S.gaugeExpElement_chartPath_zero τ'.2.1.le J' hJ₀' x).symm)
    (fun s hs => hEq hs)
    (fun s hs x => hGauge s ⟨hs.1, hs.2.trans_le hτ₁τ⟩ x)
    (fun s hs x => hGauge' s ⟨hs.1, hs.2.trans_le hτ₁τ'⟩ x)

end YMHSetting

end YangMillsGlobal

end
