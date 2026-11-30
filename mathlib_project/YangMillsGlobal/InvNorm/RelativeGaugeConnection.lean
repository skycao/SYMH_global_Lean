/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Gauge.MatrixGaugeAction
import Mathlib.Analysis.Calculus.Deriv.Prod
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeComparison
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeYangMills
import YangMillsGlobal.YMFlow.Gauge.ChartDeTurckPath
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness

/-! # Fixed smooth gauge equivalence of initial-class Yang–Mills flows -/

public section

open Filter Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Acting by a fixed smooth gauge preserves a positive-time Yang–Mills flow. -/
theorem isYMFlowOn_matrixGaugeActionConn_fixed {T : ℝ} {g : Torus2 → S.G}
    (hg : IsSmoothGauge S g) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) :
    IsYMFlowOn S (Ioc 0 T) (fun t => S.matrixGaugeActionConn g (B t)) := by
  have hgJoint : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S g (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    (hg.comp contDiff_snd).contDiffOn
  refine ⟨S.contDiffOn_matrixGaugeActionConn_Ioc (g := fun _ => g) (U := B) hgJoint hB.1,
    fun t ht x => ?_⟩
  have hBs : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torus_slice (f := B) hB.1 (interior_subset ht)).of_le (by simp)
  have hComp (j : Fin 2) :
      HasDerivAt (fun s => S.matrixGaugeActionConn g (B s) x j)
        (-covDivCurvature S (S.matrixGaugeActionConn g (B t)) x j) t := by
    have hB' := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasDerivAt
      t (hB.2 t ht x)
    have hAdj := (S.matrixAdjointOperator (g x)).hasFDerivAt.comp_hasDerivAt t hB'
    let d := S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x)
    change HasDerivAt (fun s => S.matrixAdjointOperator (g x) (B s x j) - d)
      (-covDivCurvature S (S.matrixGaugeActionConn g (B t)) x j) t
    simpa only [Function.comp_def,
      PiLp.proj_apply, PiLp.neg_apply, map_neg, S.covDivCurvature_matrixGaugeActionConn g hg _ hBs]
      using hAdj.sub_const d
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hComp)

private theorem tendsto_gaugeMatrix_of_holderTrace {α : ℝ}
    (hα : 0 < α ∧ α < 1) {l : Filter ℝ} {g : Torus2 → S.G} {k : ℝ → Torus2 → S.G}
    (hTrace : Tendsto (fun t => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (k t)))
      l (𝓝 0)) (x : Torus2) :
    Tendsto (fun t => gaugeMatrix S (k t) x) l (𝓝 (gaugeMatrix S g x)) := by
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  have hev : ∀ᶠ t in l, holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (k t)) < ε :=
    hTrace.eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with t ht
  rw [edist_comm, edist_dist, dist_eq_norm, ofReal_norm]
  rw [holderNormLtOne, ite_eq_left hα] at ht
  exact ((le_iSup (fun y : Torus2 => ‖(gaugeMatrix S g - gaugeMatrix S (k t)) y‖ₑ) x).trans
    (le_add_of_nonneg_right zero_le)).trans_lt ht

private theorem eq_of_relativeGauge_time_zero {τ : ℝ} (hτ : 0 < τ)
    {α : ℝ} (hα : 0 < α ∧ α < 1) {g K : Torus2 → S.G}
    {a b k : ℝ → Torus2 → S.G}
    (ha : ∀ x : Torus2, Tendsto (fun t => gaugeMatrix S (a t) x) (𝓝[Ioc 0 τ] 0) (𝓝 1))
    (hb : ∀ x : Torus2, Tendsto (fun t => gaugeMatrix S (b t) x) (𝓝[Ioc 0 τ] 0) (𝓝 1))
    (hk : Tendsto (fun t => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (k t)))
      (𝓝[Ioc 0 τ] 0) (𝓝 0))
    (hK : EqOn (fun t => (a t)⁻¹ * k t * b t) (fun _ => K) (Ioc 0 τ)) :
    K = g := by
  have : (𝓝[Ioc 0 τ] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hτ.ne]
    exact ⟨le_rfl, hτ.le⟩
  funext x
  apply S.matrixOf_injective
  have hMul : Continuous (fun z : GaugeMatrixSpace n × GaugeMatrixSpace n =>
      gaugeMatrixMulCLM z.1 z.2) :=
    ((gaugeMatrixMulCLM (n := n)).continuous.comp continuous_fst).clm_apply continuous_snd
  have hLeft : Tendsto (fun t => gaugeMatrix S (a t) x * gaugeMatrix S K x)
      (𝓝[Ioc 0 τ] 0) (𝓝 (gaugeMatrix S K x)) := by
    simpa only [gaugeMatrixMulCLM_apply, one_mul, Function.comp_def] using
      hMul.continuousAt.tendsto.comp
        ((ha x).prodMk_nhds (tendsto_const_nhds (x := gaugeMatrix S K x)))
  have hRight : Tendsto (fun t => gaugeMatrix S (k t) x * gaugeMatrix S (b t) x)
      (𝓝[Ioc 0 τ] 0) (𝓝 (gaugeMatrix S g x)) := by
    simpa only [gaugeMatrixMulCLM_apply, mul_one, Function.comp_def] using
      hMul.continuousAt.tendsto.comp
        ((S.tendsto_gaugeMatrix_of_holderTrace hα hk x).prodMk_nhds (hb x))
  change gaugeMatrix S K x = gaugeMatrix S g x
  refine tendsto_nhds_unique_of_eventuallyEq hLeft hRight ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioc (0 : ℝ) τ)] with t ht
  have h := congrArg (fun j : Torus2 → S.G => a t * j) (hK ht)
  have he : a t * K = k t * b t := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h.symm
  simpa only [S.gaugeMatrix_mul] using congrArg (fun j => gaugeMatrix S j x) he

/-- A rough gauge relating the initial traces of two initial-class flows is smooth
and transports one flow to the other throughout their common time slab. -/
theorem isSmoothGauge_and_eqOn_matrixGaugeActionConn_of_isInitialClassFlow
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1)
    {g : Torus2 → S.G} {A A' : TestDual (OneFormVal 𝔤)}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A B) (hB' : IsInitialClassFlow S κ T A' B')
    (hAct : IsGaugeActionConn S κ g A A') :
    IsSmoothGauge S g ∧ EqOn (fun t => S.matrixGaugeActionConn g (B t)) B' (Ioc 0 T) := by
  obtain ⟨⟨hT, hBf, W, hW, hW₀, hRep⟩, -, hDF⟩ := hB
  obtain ⟨⟨-, hBf', W', hW', hW₀', hRep'⟩, -, hDF'⟩ := hB'
  obtain ⟨-, -, τ, J, -, Z, hJ₀, -, -, hZ, hZ₀, hU, hZRep, hGa, hGa', M, hM⟩ :=
    S.exists_gaugeExpChartMild_deTurck_with_gaugeTrace hκ hκ' hT hT₁ hBf hDF hW hRep
  obtain ⟨-, -, τ', J', -, Z', hJ₀', -, -, hZ', hZ₀', hU', hZRep', hGb, hGb', M', hM'⟩ :=
    S.exists_gaugeExpChartMild_deTurck_with_gaugeTrace hκ hκ' hT hT₁ hBf' hDF' hW' hRep'
  let a (t : ℝ) (x : Torus2) := S.gaugeExpElement
    ((J (projIcc (0 : ℝ) (τ : ℝ) τ.2.1.le t)).1.1 x)
  let b (t : ℝ) (x : Torus2) := S.gaugeExpElement
    ((J' (projIcc (0 : ℝ) (τ' : ℝ) τ'.2.1.le t)).1.1 x)
  let U (t : ℝ) := S.matrixGaugeActionConn (a t) (B t)
  let U' (t : ℝ) := S.matrixGaugeActionConn (b t) (B' t)
  let T₀ := min (τ : ℝ) (τ' : ℝ) / 2
  have hmin : 0 < min (τ : ℝ) (τ' : ℝ) := lt_min τ.2.1 τ'.2.1
  have hT₀ : 0 < T₀ := half_pos hmin
  have h₁ : T₀ < τ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have h₂ : T₀ < τ' := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hT₀T : T₀ ≤ T := h₁.le.trans τ.2.2
  have hSub : Ioc 0 T₀ ⊆ Ioc 0 (τ : ℝ) := Ioc_subset_Ioc_right h₁.le
  have hSub' : Ioc 0 T₀ ⊆ Ioc 0 (τ' : ℝ) := Ioc_subset_Ioc_right h₂.le
  have hActZ : IsGaugeActionConn S κ g (Z 0) (Z' 0) := by
    rwa [hZ₀, hW₀, hZ₀', hW₀']
  obtain ⟨σ, hσ, c, hc, hc', hcTrace, hEq⟩ :=
    S.exists_actualRelativeGauge_eqOn_of_gaugeActionTrace_field hAct.1 hT₀ (hT₀T.trans hT₁)
      (U := U) (U' := U') (S.isDeTurckOn_mono_chart hU hSub) (S.isDeTurckOn_mono_chart hU' hSub')
      (fun t ht x => hM t (hSub ht) x) (fun t ht x => hM' t (hSub' ht) x)
      (isContNegHolderOn_mono_chart hZ (Icc_subset_Icc_right h₁.le))
      (isContNegHolderOn_mono_chart hZ' (Icc_subset_Icc_right h₂.le))
      (fun t ht => hZRep t (hSub ht)) (fun t ht => hZRep' t (hSub' ht)) hActZ
  have hσT : σ ≤ T := hσ.2.trans hT₀T
  have hστ : σ < τ := hσ.2.trans_lt h₁
  have hστ' : σ < τ' := hσ.2.trans_lt h₂
  obtain ⟨k, hks, hkt, hBk⟩ := S.exists_fixed_smoothGauge_of_actualRelativeDeTurck
    hσ.1 (g₁ := b) (g₂ := a) (h := c) (U₁ := U') (U₂ := U) (B₁ := B') (B₂ := B)
    (fun t ht => hGb t ⟨ht.1, ht.2.trans hστ'.le⟩)
    (fun t ht => hGa t ⟨ht.1, ht.2.trans hστ.le⟩) hc
    (fun t ht x => hGb' t ⟨ht.1, ht.2.trans_lt hστ'⟩ x)
    (fun t ht x => hGa' t ⟨ht.1, ht.2.trans_lt hστ⟩ x)
    (fun _ _ => rfl) (fun _ _ => rfl) hc' hEq
  have hGaugeTrace {s : ℝ} (hs : 0 ≤ s) (hσs : σ ≤ s)
      (J₀ : C(Icc (0 : ℝ) s, torusC1Submodule 𝔤))
      (hJ : J₀ ⟨0, le_rfl, hs⟩ = 0) (x : Torus2) :
      Tendsto (fun t => gaugeMatrix S
        (fun y => S.gaugeExpElement ((J₀ (projIcc 0 s hs t)).1.1 y)) x)
        (𝓝[Ioc 0 σ] 0) (𝓝 1) := by
    have h := (S.continuousOn_gaugeExpElement_chartPath hs J₀ x (Icc 0 s))
      0 ⟨le_rfl, hs⟩
    let G (t : ℝ) := gaugeMatrix S
      (fun y => S.gaugeExpElement ((J₀ (projIcc 0 s hs t)).1.1 y)) x
    have h' : ContinuousWithinAt G (Ioc 0 σ) 0 :=
      h.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hσs))
    have h₀ : G 0 = 1 := by
      change S.matrixOf (S.gaugeExpElement ((J₀ (projIcc 0 s hs 0)).1.1 x)) = 1
      rw [S.gaugeExpElement_chartPath_zero hs J₀ hJ x, S.matrixOf_one]
    rw [← h₀]
    exact h'.tendsto
  have hkg := S.eq_of_relativeGauge_time_zero hσ.1
    ⟨by linarith, by linarith⟩
    (hGaugeTrace τ'.2.1.le hστ'.le J' hJ₀') (hGaugeTrace τ.2.1.le hστ.le J hJ₀)
    hcTrace hkt
  subst k
  exact ⟨hks, S.eqOn_Ioc_of_isYMFlowOn_of_eqOn_short
    (S.isYMFlowOn_matrixGaugeActionConn_fixed hks hBf) hBf' hσ.1 hσT
    (fun t ht => hBk ht)⟩

end YangMillsGlobal.YMHSetting

end
