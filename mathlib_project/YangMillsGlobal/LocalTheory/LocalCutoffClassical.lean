/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.LocalTheory.LocalCutoffNonlinearity
public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Heat.PositiveTimeKernel
public import YangMillsGlobal.Heat.PositiveTimeParametrix
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.RoughBackgroundMild

import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.MetricSpace.Contracting
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.DeTurck.MildLocal
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedSecondJetTrace
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Deterministic.SystemPositiveSlab
import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds

/-! # Traces, bounds, and flat first-jet equations for the cutoff field -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem cutoff_continuous_restrict {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) :
    Continuous (fun p : I × Torus2 => f p.1 p.2) :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.2, mem_univ _⟩)

omit [NormedSpace ℝ E] in
private theorem cutoff_closed_zero_extension {T : ℝ} (hT : 0 < T)
    {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hzero : HasUniformZeroInitialTrace T f) :
    ∃ F : C(Icc (0 : ℝ) T × Torus2, E),
      (∀ x, F (⟨0, le_rfl, hT.le⟩, x) = 0) ∧
      ∀ t (ht : t ∈ Ioc 0 T) x, F (⟨t, Ioc_subset_Icc_self ht⟩, x) = f t x := by
  let F (p : Icc (0 : ℝ) T × Torus2) : E := if 0 < (p.1 : ℝ) then f p.1 p.2 else 0
  refine ⟨⟨F, ?_⟩, fun _ => ite_eq_right (lt_irrefl (0 : ℝ)),
    fun _ ht _ => ite_eq_left ht.1⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let g : Icc (0 : ℝ) T × Torus2 → ℝ × Torus2 := fun q => (q.1, q.2)
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  by_cases hp : 0 < (p.1 : ℝ)
  · have hset : {q : Icc (0 : ℝ) T × Torus2 | 0 < (q.1 : ℝ)} ∈ 𝓝 p :=
      (continuous_fst.comp hg).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
    have hcomp := (hf (g p) ⟨⟨hp, p.1.2.2⟩, mem_univ _⟩).comp
      hg.continuousAt.continuousWithinAt
      (show MapsTo g {q | 0 < (q.1 : ℝ)} (Ioc 0 T ×ˢ univ) from
        fun q hq => ⟨⟨hq, q.1.2.2⟩, mem_univ _⟩)
    exact (hcomp.continuousAt hset).congr
      (eventually_of_mem hset fun q hq => (ite_eq_left hq).symm)
  · have hp₀ : (p.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.1.2.1
    change Tendsto F (𝓝 p) (𝓝 (F p))
    rw [show F p = 0 from ite_eq_right hp, tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hlim := ENNReal.tendsto_nhds_zero.mp hzero (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    obtain ⟨s, hs, hs₀, hsmall⟩ := mem_nhdsWithin.mp hlim
    have hps : (p.1 : ℝ) ∈ s := by rwa [hp₀]
    have hnear : ∀ᶠ q in 𝓝 p, (q.1 : ℝ) ∈ s :=
      (continuous_fst.comp hg).continuousAt.eventually_mem (hs.mem_nhds hps)
    filter_upwards [hnear] with q hq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_cases hq₀ : 0 < (q.1 : ℝ)
    · have hle : ‖f q.1 q.2‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
        (le_iSup (fun x => ‖f q.1 x‖ₑ) q.2).trans (hsmall ⟨hq, hq₀, q.1.2.2⟩)
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rw [show F q = f q.1 q.2 from ite_eq_left hq₀]
      exact lt_of_le_of_lt
        (by simpa only [toReal_enorm, ENNReal.toReal_ofReal (half_pos hε).le] using hr)
        (half_lt_self hε)
    · simpa only [F, ite_eq_right hq₀, norm_zero] using hε

omit [NormedSpace ℝ E] in
private theorem cutoff_early_uniformZero {T : ℝ} {f : ℝ → Torus2 → E}
    (hearly : ∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → f t = 0) :
    HasUniformZeroInitialTrace T f := by
  obtain ⟨δ, hδ, hearly⟩ := hearly
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht hδt
  simp [hearly t ht hδt]

private theorem cutoff_trace_of_closed_correction [CompleteSpace E] {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) {f u : ℝ → Torus2 → E} {a₀ : TestDual E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hu : ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ univ))
    (htrace : ∃ a : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) a ∧ a 0 = a₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (a t) (f t))
    (K : C(Icc (0 : ℝ) T × Torus2, E)) (hK₀ : ∀ x, K (⟨0, le_rfl, hT.le⟩, x) = 0)
    (hK : ∀ t (ht : t ∈ Ioc 0 T) x, u t x = f t x + K (⟨t, Ioc_subset_Icc_self ht⟩, x)) :
    (∃ a : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) a ∧ a 0 = a₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (a t) (u t)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x - f t x‖ ≤ M := by
  let F : C(Ioc (0 : ℝ) T × Torus2, E) := ⟨_, cutoff_continuous_restrict hf⟩
  let U : C(Ioc (0 : ℝ) T × Torus2, E) := ⟨_, cutoff_continuous_restrict hu⟩
  let F₀ : ℝ → C(Torus2, E) := fun t => if ht : t ∈ Ioc 0 T then F.curry ⟨t, ht⟩ else 0
  let U₀ : ℝ → C(Torus2, E) := fun t => if ht : t ∈ Ioc 0 T then U.curry ⟨t, ht⟩ else 0
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) : ⇑(F₀ t) = f t := by
    dsimp only [F₀]
    rw [dite_eq_left ht]
    rfl
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) : ⇑(U₀ t) = u t := by
    dsimp only [U₀]
    rw [dite_eq_left ht]
    rfl
  have hUc : ContinuousOn U₀ (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine U.curry.continuous.congr fun t => ?_
    change U.curry t = U₀ t
    dsimp only [U₀]
    rw [dite_eq_left t.2]
  let e (t : ℝ) := ‖K.curry (projIcc 0 T hT.le t)‖
  have he : Continuous e := (K.curry.continuous.comp continuous_projIcc).norm
  have he₀ : e 0 = 0 := by
    have h : K.curry (projIcc 0 T hT.le 0) = 0 := by
      ext x
      rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
      exact hK₀ x
    change ‖K.curry (projIcc 0 T hT.le 0)‖ = 0
    rw [h, norm_zero]
  have hEnv (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖u t x - f t x‖ ≤ e t := by
    rw [hK t ht x, add_sub_cancel_left]
    simp only [e, projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)]
    exact ContinuousMap.norm_coe_le_norm (K.curry ⟨t, Ioc_subset_Icc_self ht⟩) x
  obtain ⟨a, ha, ha₀, hrep⟩ := htrace
  have hlim : Tendsto e (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    have h := (he.continuousAt : ContinuousAt e 0).continuousWithinAt (s := Ioc 0 T).tendsto
    rwa [he₀] at h
  obtain ⟨b, hb, hb₀, hbRep⟩ :=
    RoughDeTurckResearch.exists_isContNegHolderOn_of_eventually_norm_sub_le
      (U := U₀) (B := F₀) (neg_lt_zero.mpr hκ) hT.le ha
      (fun t ht => (hF t ht).symm ▸ hrep t ht) hUc
      (eventually_mem_nhdsWithin.mono fun t ht x => by
        rw [congrFun (hU t ht), congrFun (hF t ht)]
        exact hEnv t ht x) hlim
  refine ⟨⟨b, hb, hb₀.trans ha₀, fun t ht => hU t ht ▸ hbRep t ht⟩,
    ‖K‖, norm_nonneg _, fun t ht x => ?_⟩
  rw [hK t ht x, add_sub_cancel_left]
  exact ContinuousMap.norm_coe_le_norm K _

end Trace

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Y" => NoiseSpace 𝔤 V

omit [FiniteDimensional ℝ 𝔤] in
private theorem cutoff_value_bound (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T κ : ℝ} (hT : 0 < T)
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hN : deterministicContinuityNorm act B T κ f < ⊤) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖f t x‖ ≤ M := by
  let N := deterministicContinuityNorm act B T κ f
  have hN₀ : weightedWordMixedNorm act B T ⊤ ⊤ (fun t => t ^ (κ / 2)) f [] ≤ N := by
    have h := le_iSup (fun j : Fin 3 => weightedDerivativeMixedNorm act B T ⊤ ⊤
      (fun t => t ^ (((j : ℕ) + κ) / 2)) f j) 0
    change _ ≤ ⨆ j : Fin 3, weightedDerivativeMixedNorm act B T ⊤ ⊤
      (fun t => t ^ (((j : ℕ) + κ) / 2)) f j
    convert h using 1
    simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.val_zero, Nat.cast_zero,
      zero_add]
  have hw : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (z.1 : ℝ) ^ (κ / 2)) :=
    ((continuous_subtype_val.comp continuous_fst).rpow_const fun z => Or.inl z.1.2.1.ne')
  have hcont := hw.smul (cutoff_continuous_restrict hf)
  have hnorm := (roughHeatLp_weightedWordMixedNorm_le_iff act B hT
    (by simp : (1 : ℝ≥0∞) ≤ ⊤) [] (fun t => t ^ (κ / 2)) f
    (by exact hcont)).mp hN₀
  refine ⟨N.toReal, fun t ht x => ?_⟩
  let g (y : Torus2) := t ^ (κ / 2) • f t y
  have hg : Continuous g := hcont.comp (continuous_const.prodMk continuous_id :
    Continuous (fun y : Torus2 => ((⟨t, ht⟩ : Ioc (0 : ℝ) T), y)))
  have hgN : eLpNormEssSup g volume ≤ N := by
    have h := hnorm t ht
    change eLpNorm g ⊤ volume ≤ N at h
    rwa [eLpNorm_exponent_top hg.aestronglyMeasurable] at h
  have hae : ∀ᵐ y ∂(volume : Measure Torus2), ‖g y‖ₑ ≤ N :=
    (ae_le_eLpNormEssSup (f := g)).mono fun _ hy => hy.trans hgN
  have hclosed : IsClosed {y : Torus2 | ‖g y‖ₑ ≤ N} := isClosed_le hg.enorm continuous_const
  have hall : {y : Torus2 | ‖g y‖ₑ ≤ N} = univ :=
    hclosed.ae_eq_univ_iff_eq.mp (hae.mono fun _ hy => propext (iff_true_intro hy))
  have hx : ‖g x‖ₑ ≤ N := (show x ∈ {y : Torus2 | ‖g y‖ₑ ≤ N} by simp [hall])
  simpa [g, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    using ENNReal.toReal_mono hN.ne hx

/-- Internal (L1705–1720). The recomposed cutoff fields have the prescribed strong initial
traces and the pointwise bounds required by the solution class. -/
theorem cutoff_traces_and_bounds (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1)
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    {L U R : ℝ → Torus2 → Y}
    (hB : IsYMFlowFrom S κ T A₀ B)
    (hD : IsDeterministicSystemSol S T B C H H₀)
    (hN : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤)
    (hH : ∃ h : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) h ∧
      h 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (h t) (H t))
    (hLA : ContinuousOn (fun p : ℝ × Torus2 => (L p.1 p.2).fst) (Ioc 0 T ×ˢ univ))
    (hLH : ContinuousOn (fun p : ℝ × Torus2 => (L p.1 p.2).snd) (Ioc 0 T ×ˢ univ))
    (hL₀ : ∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0)
    (hR : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ (univ : Set Torus2)))
    (hR₀ : ∀ x, R 0 x = 0)
    (hU : ∀ t ∈ Ioc 0 T, ∀ x, U t x = L t x + (yInl (C t x) + yInr (H t x)) + R t x) :
    (∃ a : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Icc 0 T) a ∧
      a 0 = A₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (a t) (fun x => B t x + (U t x).fst)) ∧
    (∃ h : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) h ∧
      h 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (h t) (fun x => (U t x).snd)) ∧
    (∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖(U t x).snd‖ ≤ M) ∧
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x, ‖(U t x).fst‖ ≤ M := by
  let A (t : ℝ) (x : Torus2) := B t x + (U t x).fst
  let Φ (t : ℝ) (x : Torus2) := (U t x).snd
  let connComplete : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let higgsComplete : CompleteSpace V := FiniteDimensional.complete ℝ _
  have hBc := continuousOn_torus_slab_of_lift (f := Function.uncurry B) hB.2.1.1.continuousOn
  have hCc := continuousOn_torus_slab_of_lift (f := Function.uncurry C) hD.2.1.1.continuousOn
  have hHc := continuousOn_torus_slab_of_lift (f := Function.uncurry H) hD.2.2.1.1.continuousOn
  obtain ⟨L₁, hL₁₀, hL₁⟩ := cutoff_closed_zero_extension (f := fun t x => (L t x).fst)
    hT hLA <|
    cutoff_early_uniformZero (by
      obtain ⟨δ, hδ, hLδ⟩ := hL₀
      exact ⟨δ, hδ, fun t ht hs => by ext x; rw [hLδ t ht hs]; rfl⟩)
  obtain ⟨L₂, hL₂₀, hL₂⟩ := cutoff_closed_zero_extension (f := fun t x => (L t x).snd)
    hT hLH <|
    cutoff_early_uniformZero (by
      obtain ⟨δ, hδ, hLδ⟩ := hL₀
      exact ⟨δ, hδ, fun t ht hs => by ext x; rw [hLδ t ht hs]; rfl⟩)
  obtain ⟨C₁, hC₁₀, hC₁⟩ := cutoff_closed_zero_extension hT hCc hD.2.2.2.1
  let Rc : C(Icc (0 : ℝ) T × Torus2, Y) := ⟨_, cutoff_continuous_restrict hR⟩
  have hfst : Continuous (fun z : Y => z.fst) := WithLp.continuous_fst 2 (OneFormVal 𝔤) V
  have hsnd : Continuous (fun z : Y => z.snd) := WithLp.continuous_snd 2 (OneFormVal 𝔤) V
  let RA : C(Icc (0 : ℝ) T × Torus2, OneFormVal 𝔤) :=
    ⟨fun p => (Rc p).fst, hfst.comp Rc.continuous⟩
  let RH : C(Icc (0 : ℝ) T × Torus2, V) :=
    ⟨fun p => (Rc p).snd, hsnd.comp Rc.continuous⟩
  let KA := L₁ + C₁ + RA
  let KH := L₂ + RH
  have hKA₀ (x : Torus2) : KA (⟨0, le_rfl, hT.le⟩, x) = 0 := by
    simp [KA, RA, Rc, hL₁₀, hC₁₀, hR₀]
  have hKH₀ (x : Torus2) : KH (⟨0, le_rfl, hT.le⟩, x) = 0 := by
    simp [KH, RH, Rc, hL₂₀, hR₀]
  have hKA (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      A t x = B t x + KA (⟨t, Ioc_subset_Icc_self ht⟩, x) := by
    rw [show A t x = B t x + (U t x).fst from rfl, hU t ht x]
    simp [KA, RA, Rc, hL₁ t ht, hC₁ t ht, yInl, yInr, add_assoc]
  have hKH (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      Φ t x = H t x + KH (⟨t, Ioc_subset_Icc_self ht⟩, x) := by
    rw [show Φ t x = (U t x).snd from rfl, hU t ht x]
    simp [KH, RH, Rc, hL₂ t ht, yInl, yInr, add_left_comm, add_assoc]
  have hR' := hR.mono (prod_mono_left Ioc_subset_Icc_self)
  have hRA := hfst.comp_continuousOn hR'
  have hRH := hsnd.comp_continuousOn hR'
  have hAc : ContinuousOn (Function.uncurry A) (Ioc 0 T ×ˢ univ) := by
    refine (hBc.add ((hLA.add hCc).add hRA)).congr
      fun p hp => ?_
    simpa [KA, RA, Rc, hL₁ p.1 hp.1, hC₁ p.1 hp.1, Function.uncurry] using (hKA p.1 hp.1 p.2)
  have hΦc : ContinuousOn (Function.uncurry Φ) (Ioc 0 T ×ˢ univ) := by
    refine (hHc.add (hLH.add hRH)).congr
      fun p hp => ?_
    simpa [KH, RH, Rc, hL₂ p.1 hp.1, Function.uncurry] using (hKH p.1 hp.1 p.2)
  obtain ⟨hAtr, M₁, _, hM₁⟩ := cutoff_trace_of_closed_correction hκ hT hBc hAc
    hB.2.2 KA hKA₀ hKA
  obtain ⟨hΦtr, M₂, _, hM₂⟩ := cutoff_trace_of_closed_correction hκ hT hHc hΦc
    hH KH hKH₀ hKH
  obtain ⟨M, hM⟩ := cutoff_value_bound (higgsAct S) hT hHc hN
  refine ⟨hAtr, hΦtr, ⟨M + M₂, fun t ht x => ?_⟩, ⟨M₁, fun t ht x => ?_⟩⟩
  · change t ^ (κ / 2) * ‖Φ t x‖ ≤ M + M₂
    have hw := Real.rpow_nonneg ht.1.le (κ / 2)
    have hw₁ := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity : 0 ≤ κ / 2)
    calc
      _ ≤ t ^ (κ / 2) * (‖H t x‖ + ‖Φ t x - H t x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw
        simpa only [sub_add_cancel] using norm_add_le (Φ t x - H t x) (H t x) |>.trans_eq
          (add_comm _ _)
      _ ≤ M + M₂ := by
        rw [mul_add]
        apply add_le_add (hM t ht x)
        simpa only [one_mul] using mul_le_mul hw₁ (hM₂ t ht x) (norm_nonneg _) zero_le_one
  · simpa only [A, add_sub_cancel_left] using hM₁ t ht x



section JetForce

local notation "D₂" => (Fin 2 → ℝ)
local notation "Jet" => (Y × (D₂ →L[ℝ] Y))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private noncomputable def cutoffJetPolynomial
    (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (current : V →L[ℝ] V →L[ℝ] 𝔤) (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (CA : 𝔤 →L[ℝ] 𝔤) (CΦ : V →L[ℝ] V) (p : OneFormVal 𝔤 × Jet) : Y :=
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let b (i : Fin 2) := proj i p.1
  let c (i : Fin 2) := proj i (fst p.2.1)
  let φ := snd p.2.1
  let d (j : Fin 2) := p.2.2 (Pi.single j 1)
  let dc (j i : Fin 2) := proj i (fst (d j)) + bracket (b j) (c i)
  let dφ (j : Fin 2) := snd (d j) + act (b j) φ
  WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
      ((2 : ℝ) • bracket (c j) (dc j i) - bracket (c j) (dc i j) +
        bracket (c j) (bracket (c j) (c i)))) +
      WithLp.toLp 2 (fun i : Fin 2 => current φ (dφ i)) +
      WithLp.toLp 2 (fun i : Fin 2 => current φ (act (c i) φ)) +
      WithLp.toLp 2 (fun i : Fin 2 => CA (c i)),
    (∑ j : Fin 2, (2 : ℝ) • act (c j) (dφ j)) +
      (∑ j : Fin 2, act (c j) (act (c j) φ)) - metric φ φ • φ + CΦ φ)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_cutoffJetPolynomial
    (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (current : V →L[ℝ] V →L[ℝ] 𝔤) (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (CA : 𝔤 →L[ℝ] 𝔤) (CΦ : V →L[ℝ] V) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffJetPolynomial bracket act current metric CA CΦ) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  apply e.symm.contDiff.comp
  apply ContDiff.prodMk
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p =>
      (cutoffJetPolynomial bracket act current metric CA CΦ p).fst)
    dsimp only [cutoffJetPolynomial, WithLp.toLp_fst]
    refine ((ContDiff.add ?_ ?_).add ?_).add ?_
    all_goals
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
      apply contDiff_pi.mpr
      intro i
    · refine ContDiff.sum fun j _ => ?_
      fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p =>
      (cutoffJetPolynomial bracket act current metric CA CΦ p).snd)
    dsimp only [cutoffJetPolynomial, WithLp.toLp_snd]
    refine ((ContDiff.add ?_ ?_).sub ?_).add ?_
    · refine ContDiff.sum fun j _ => ?_
      fun_prop
    · refine ContDiff.sum fun j _ => ?_
      fun_prop
    · fun_prop
    · fun_prop

private theorem cutoffJetPolynomial_eq (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (U : ℝ → Torus2 → Y)
    (t : ℝ) (J : torusC1Submodule Y) (hJ : ∀ x, J.1.1 x = U t x) (x : Torus2) :
    cutoffJetPolynomial S.bracket.toContinuousBilinearMap S.ρStar.toContinuousLinearMap
      ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap (innerSL ℝ)
      CA.toContinuousLinearMap CΦ.toContinuousLinearMap (B t x, J.1.1 x, J.1.2 x) =
      cutoffNonlinearity S B CA CΦ U t x := by
  let fst := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  let snd := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  let proj (i : Fin 2) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp fst
  have hC (j i : Fin 2) :
      torusPartial j (fun y => (U t y).fst i) x = (J.1.2 x (Pi.single j 1)).fst i := by
    change torusPartial j (fun y => proj i (U t y)) x = proj i (J.1.2 x (Pi.single j 1))
    simp_rw [← hJ]
    rw [torusPartial_clm_comp (proj i) (contDiff_torusC1Value J),
      torusPartial_eq_torusC1Submodule_snd]
  have hΦ (j : Fin 2) :
      torusPartial j (fun y => (U t y).snd) x = (J.1.2 x (Pi.single j 1)).snd := by
    change torusPartial j (fun y => snd (U t y)) x = snd (J.1.2 x (Pi.single j 1))
    simp_rw [← hJ]
    rw [torusPartial_clm_comp snd (contDiff_torusC1Value J), torusPartial_eq_torusC1Submodule_snd]
  have hMetric (v : V) : (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v = ‖v‖ ^ 2 :=
    real_inner_self_eq_norm_sq v
  have hPack (u : OneFormVal 𝔤) (v : V) :
      WithLp.toLp 2 (u, v) = yInl u + yInr v := by
    change WithLp.toLp 2 (u, v) = WithLp.toLp 2 (u, 0) + WithLp.toLp 2 (0, v)
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [cutoffJetPolynomial, cutoffNonlinearity, backgroundDeturckForce, covD, hC, hΦ,
    hMetric, LinearMap.toContinuousBilinearMap_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.compr₂_apply, TensorProduct.mk_apply, PiLp.proj_apply, hJ,
    ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, LinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply]
  rw [hPack]

/-- Internal. The cutoff nonlinearity has a smooth formula in the background value and
the first jet of the recomposed field. -/
theorem cutoffNonlinearity_has_smooth_jet_formula (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) :
    ∃ Ψ : OneFormVal 𝔤 × Jet → Y, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
      ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (U : ℝ → Torus2 → Y)
        (t : ℝ) (J : torusC1Submodule Y), (∀ x, J.1.1 x = U t x) → ∀ x,
        Ψ (B t x, J.1.1 x, J.1.2 x) = cutoffNonlinearity S B CA CΦ U t x := by
  let br := S.bracket.toContinuousBilinearMap
  let act := S.ρStar.toContinuousLinearMap
  let current := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
  let metric : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  refine ⟨cutoffJetPolynomial br act current metric
    CA.toContinuousLinearMap CΦ.toContinuousLinearMap,
    contDiff_cutoffJetPolynomial br act current metric _ _, cutoffJetPolynomial_eq S CA CΦ⟩

/-- Internal. Evaluating the smooth cutoff force on a continuous first-jet path gives a
jointly continuous field on the positive cylinder. -/
theorem cutoffNonlinearity_continuousOn_of_firstJet (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {U : ℝ → Torus2 → Y}
    (hB : ContinuousOn (Function.uncurry B) (Ioc 0 T ×ˢ univ))
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule Y))
    (hJ : ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x) :
    ContinuousOn (Function.uncurry (cutoffNonlinearity S B CA CΦ U)) (Ioc 0 T ×ˢ univ) := by
  obtain ⟨Ψ, hΨ, hForce⟩ := cutoffNonlinearity_has_smooth_jet_formula S CA CΦ
  rw [continuousOn_iff_continuous_domRestrict]
  let π : (Ioc 0 T ×ˢ (univ : Set Torus2)) → Ioc (0 : ℝ) T × Torus2 :=
    fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
  have hπ₁ : Continuous (fun p => (π p).1) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hπ₂ : Continuous (fun p => (π p).2) := by
    change Continuous (fun p : (Ioc 0 T ×ˢ (univ : Set Torus2)) => p.1.2)
    exact continuous_snd.comp continuous_subtype_val
  have hπ : Continuous π := hπ₁.prodMk hπ₂
  have hVal := ((continuous_fst.comp continuous_subtype_val).comp
    (J.continuous.comp hπ₁)).eval hπ₂
  have hDer := ((continuous_snd.comp continuous_subtype_val).comp
    (J.continuous.comp hπ₁)).eval hπ₂
  have hBg := (cutoff_continuous_restrict hB).comp hπ
  exact (hΨ.continuous.comp (hBg.prodMk (hVal.prodMk hDer))).congr
    (fun p => hForce B U p.1.1 (J (π p).1) (hJ (π p).1) p.1.2)

end JetForce


section FlatApproximation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

local notation "I" => Icc (0 : ℝ)
local notation "G" => torusC1Submodule X

private noncomputable def cutoff_flatFreePath {ℓ : ℝ} (f : G) : C(I ℓ, G) :=
  ⟨fun s => flatHeatC1 s f, (continuousOn_flatHeatC1 f).comp_continuous continuous_subtype_val
    (fun s => s.2.1)⟩

private theorem cutoff_flatFreePath_continuous {ℓ : ℝ} :
    Continuous (cutoff_flatFreePath (ℓ := ℓ) (X := X)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  let Q := G × I ℓ
  have htime : Continuous (fun p : Q => Real.toNNReal (p.2 : ℝ)) :=
    continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)
  have hval : Continuous (fun p : Q => p.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hder : Continuous (fun p : Q => p.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_flatHeatEvolution_apply.comp (htime.prodMk hval)).prodMk
    (continuous_flatHeatEvolution_apply.comp (htime.prodMk hder))

/-- Internal. On a short slab, a uniform value limit of graph mild solutions satisfies the
first-jet mild equation if the initial jets and continuous source terms converge. -/
theorem cutoff_flatJetMild_of_uniform_approx {ℓ : ℝ}
    (K : C(I ℓ, G) → C(I ℓ, G)) (Q : C(I ℓ, C(Torus2, X)) → C(I ℓ, G))
    {L : ℝ≥0} (hL : L < 1)
    (hK : ∀ w z, ‖K w - K z‖ ≤ (L : ℝ) * ‖w - z‖) (hQ : Continuous Q)
    (J : C(I ℓ, G)) (j₀ : G) (F : C(I ℓ, C(Torus2, X)))
    (hApprox : ∀ ε > (0 : ℝ), ∃ (J' : C(I ℓ, G)) (j' : G) (F' : C(I ℓ, C(Torus2, X))),
      ‖j' - j₀‖ ≤ ε ∧ ‖F' - F‖ ≤ ε ∧
      (∀ t : I ℓ, ‖(J' t).1.1 - (J t).1.1‖ ≤ ε) ∧
      ∀ t : I ℓ, J' t = flatHeatC1 t j' + K J' t + Q F' t) :
    ∀ t : I ℓ, J t = flatHeatC1 t j₀ + K J t + Q F t := by
  let P := C(I ℓ, G)
  let free := cutoff_flatFreePath (ℓ := ℓ) (X := X)
  have hfree : Continuous free := cutoff_flatFreePath_continuous
  let rhs := free j₀ + Q F
  let Φ (w : P) := rhs + K w
  have hΦ : ContractingWith L Φ := by
    refine ⟨hL, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (rhs + K x) (rhs + K y) ≤ _
    rw [dist_add_left]
    simpa only [dist_eq_norm] using hK x y
  let v := hΦ.fixedPoint
  have hvfix : Φ v = v := hΦ.fixedPoint_isFixedPt.eq
  let ε (m : ℕ) := 1 / ((m + 1 : ℕ) : ℝ)
  have hε (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  choose Jn jn Fn hn₀ hnF hnVal hn using fun m => hApprox (ε m) (hε m)
  have hjn : Tendsto jn atTop (𝓝 j₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hn₀ hεlim
  have hFn : Tendsto Fn atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hnF hεlim
  have hU (m : ℕ) : Jn m = (free (jn m) + Q (Fn m)) + K (Jn m) := by
    apply ContinuousMap.ext
    intro t
    change Jn m t = (flatHeatC1 t (jn m) + Q (Fn m) t) + K (Jn m) t
    rw [hn m t]
    abel
  have hLim : Tendsto Jn atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hrhs : Tendsto (fun m => free (jn m) + Q (Fn m)) atTop (𝓝 rhs) :=
      (hfree.continuousAt.tendsto.comp hjn).add (hQ.continuousAt.tendsto.comp hFn)
    have hdist : Tendsto (fun m => dist (free (jn m) + Q (Fn m)) rhs / (1 - (L : ℝ)))
        atTop (𝓝 0) := by
      simpa only [dist_self, zero_div] using
        (hrhs.dist (tendsto_const_nhds (x := rhs))).div_const (1 - (L : ℝ))
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) hdist
    refine (hΦ.dist_fixedPoint_le (Jn m)).trans_eq
      (congrArg (fun z : ℝ => z / (1 - (L : ℝ))) ?_)
    change dist (Jn m) (rhs + K (Jn m)) = _
    nth_rw 1 [hU m]
    rw [dist_add_right]
  have hvJ (t : I ℓ) : v t = J t := by
    apply torusC1_ext_value
    have hE : Continuous (fun w : P => (w t).1.1) :=
      (continuous_fst.comp continuous_subtype_val).comp (continuous_eval_const t)
    have hLimV := hE.continuousAt.tendsto.comp hLim
    have hLimJ : Tendsto (fun m => (Jn m t).1.1) atTop (𝓝 ((J t).1.1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hnVal m t) hεlim
    exact congrFun (congrArg DFunLike.coe (tendsto_nhds_unique hLimV hLimJ))
  have hv : v = J := ContinuousMap.ext hvJ
  rw [hv] at hvfix
  intro t
  have h : (flatHeatC1 t j₀ + Q F t) + K J t = J t := congrArg (fun w : P => w t) hvfix
  rw [← h]
  abel


/-- Internal. A classical flat heat equation with continuous forcing has the
first-jet mild formula on the closed slab. -/
theorem cutoff_flatJetMild_of_classical {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ₁ : ℓ ≤ 1)
    (J : C(I ℓ, G)) (F : C(I ℓ, C(Torus2, X))) (u P : ℝ → C(Torus2, X))
    (hU : ContinuousOn u (Icc 0 ℓ)) (hJ : ∀ t : I ℓ, (J t).1.1 = u t)
    (h₂ : ∀ t ∈ Ioo 0 ℓ, ContDiff ℝ 2 (u t ∘ torusProj))
    (hVel : ∀ t ∈ Ioo 0 ℓ, HasDerivAt u (P t) t ∧ ∀ x,
      P t x = (∑ j : Fin 2, torusPartial j (torusPartial j (u t)) x) + IccExtend hℓ F t x) :
    ∀ t : I ℓ,
      J t = flatHeatC1 t (J ⟨0, le_rfl, hℓ⟩) + roughFlatJetDuhamel hℓ 0 F t := by
  intro t
  rcases t.2.1.eq_or_lt with h | hp
  · have h₀ : t = (⟨0, le_rfl, hℓ⟩ : I ℓ) := Subtype.ext h.symm
    subst t
    simp only [flatHeatC1_zero, roughFlatJetDuhamel, intervalIntegral.integral_same, add_zero]
  · have hSub : Icc (0 : ℝ) t ⊆ Icc 0 ℓ := Icc_subset_Icc_right t.2.2
    have hSub' : Ioo (0 : ℝ) t ⊆ Ioo 0 ℓ := Ioo_subset_Ioo_right t.2.2
    have h := flatHeatEvolution_duhamel t.2.1 (hU.mono hSub)
      F.continuous.Icc_extend'.continuousOn (fun s hs => (hVel s (hSub' hs)).1)
      (fun s hs => h₂ s (hSub' hs)) (fun s hs => (hVel s (hSub' hs)).2)
    apply torusC1ValueCLM_injective
    simp only [map_add, torusC1ValueCLM_apply, hJ, flatHeatC1_value]
    rw [roughFlatJetDuhamel_value_eq_integral hℓ hℓ₁ (by norm_num) F ⟨hp, t.2.2⟩]
    simpa only [flatHeatOperator, sub_zero, roughHeatUnweight, neg_zero, Real.rpow_zero, one_smul]
      using h


omit [CompleteSpace X] in
/-- Internal. The first- and zeroth-order terms of the flat-coordinate operator act
boundedly from continuous first jets to continuous forces on the slab. -/
theorem cutoff_exists_lowerOrderCLM {a b : ℝ}
    (D : Fin 2 → C(Icc a b × Torus2, X →L[ℝ] X))
    (Z : C(Icc a b × Torus2, X →L[ℝ] X)) :
    ∃ A : C(Icc a b, G) →L[ℝ] C(Icc a b, C(Torus2, X)),
      (∀ J, ‖A J‖ ≤ ((∑ j, ‖D j‖) + ‖Z‖) * ‖J‖) ∧
      ∀ J t x, A J t x =
        (∑ j, D j (t, x) (torusPartial j (J t).1.1 x)) + Z (t, x) ((J t).1.1 x) := by
  let D₁ (j : Fin 2) := (torusFirstJetPartialCLM (E := X) j).compLeftContinuous ℝ (Icc a b)
  let Z₁ := (torusC1ValueCLM (E := X)).compLeftContinuous ℝ (Icc a b)
  let A := (∑ j, (heatSlabCoefficientCLM (D j)).comp (D₁ j)) +
    (heatSlabCoefficientCLM Z).comp Z₁
  have hval (J : C(Icc a b, G)) (t : Icc a b) (x : Torus2) : A J t x =
      (∑ j, D j (t, x) (torusPartial j (J t).1.1 x)) + Z (t, x) ((J t).1.1 x) := by
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousMap.add_apply, ContinuousMap.sum_apply, heatSlabCoefficientCLM_apply]
    change (∑ j, D j (t, x) (torusFirstJetPartialCLM j (J t) x)) +
      Z (t, x) (torusC1ValueCLM (J t) x) = _
    simp only [torusFirstJetPartialCLM_apply, torusC1ValueCLM_apply]
  refine ⟨A, ?_, hval⟩
  intro J
  have hM : 0 ≤ ((∑ j, ‖D j‖) + ‖Z‖) * ‖J‖ := by positivity
  apply (ContinuousMap.norm_le _ hM).mpr
  intro t
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  rw [hval, add_mul, Finset.sum_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
  · rw [← torusFirstJetPartialCLM_apply]
    exact ((D j (t, x)).le_opNorm _).trans (mul_le_mul ((D j).norm_coe_le_norm (t, x))
      ((((torusFirstJetPartialCLM j (J t)).norm_coe_le_norm x).trans
        (norm_torusFirstJetPartialCLM_le j (J t))).trans (J.norm_coe_le_norm t))
      (norm_nonneg _) (norm_nonneg (D j)))
  · exact ((Z (t, x)).le_opNorm _).trans (mul_le_mul (Z.norm_coe_le_norm (t, x))
      ((((J t).1.1.norm_coe_le_norm x).trans (norm_fst_le (J t).1)).trans
        (J.norm_coe_le_norm t)) (norm_nonneg _) (norm_nonneg Z))

end FlatApproximation


/-- Internal. The coordinate velocities for the residual `U - L` and the linear
cutoff responses give the frozen equations for the recomposed field. -/
theorem cutoffClassical_velocities_of_residual (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B ξ : ℝ → Torus2 → OneFormVal 𝔤} {ζ : ℝ → Torus2 → V}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {U L : ℝ → Torus2 → Y}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hLA : IsClassicalSolOn (fun s f x => covLapCurv S S.bracket (B s) f x + ξ s x)
      (Ioc 0 T) (fun s x => (L s x).fst))
    (hLH : IsClassicalSolOn (fun s f x => covLap (higgsAct S) (B s) f x + ζ s x)
      (Ioc 0 T) (fun s x => (L s x).snd))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hW : ∀ t ∈ Ioo 0 T, ∀ x,
      let F := cutoffNonlinearity S B CA CΦ U t x
      HasDerivAt (fun s => (U s x - L s x).fst)
        (covLapCurv S S.bracket (B t) (fun y => (U t y - L t y).fst) x + F.fst) t ∧
      HasDerivAt (fun s => (U s x - L s x).snd)
        (covLap (higgsAct S) (B t) (fun y => (U t y - L t y).snd) x + F.snd) t) :
    ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun s => B s x + (U s x).fst)
        (symhEpsRhsConn S CA (fun y => B t y + (U t y).fst) (B t) (fun y => (U t y).snd)
          (ξ t) x) t ∧
      HasDerivAt (fun s => (U s x).snd)
        (symhEpsRhsHiggs S CΦ (fun y => B t y + (U t y).fst) (B t) (fun y => (U t y).snd)
          (ζ t) x) t := by
  intro t ht x
  have htI : t ∈ interior (Ioc 0 T) := by rwa [interior_Ioc]
  have ht' : t ∈ Ioc 0 T := Ioo_subset_Ioc_self ht
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hB.1 ht').of_le (by simp)
  have hUs : ContDiff ℝ 2 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := U) hU ht').of_le (by simp)
  have hUsA : ContDiff ℝ 2 ((fun y => (U t y).fst) ∘ torusProj) :=
    (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V).contDiff.comp hUs
  have hUsH : ContDiff ℝ 2 ((fun y => (U t y).snd) ∘ torusProj) :=
    (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V).contDiff.comp hUs
  have hLAs : ContDiff ℝ 2 ((fun y => (L t y).fst) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun s y => (L s y).fst) hLA.1 ht').of_le (by simp)
  have hLHs : ContDiff ℝ 2 ((fun y => (L t y).snd) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun s y => (L s y).snd) hLH.1 ht').of_le (by simp)
  obtain ⟨hWA, hWH⟩ := hW t ht x
  have hInlF (a : OneFormVal 𝔤) : (yInl a : Y).fst = a := rfl
  have hInrF (v : V) : (yInr v : Y).fst = 0 := rfl
  have hInlS (a : OneFormVal 𝔤) : (yInl a : Y).snd = 0 := rfl
  have hInrS (v : V) : (yInr v : Y).snd = v := rfl
  apply hasDerivAt_symhEpsRhs_of_coordinate_velocities S CA CΦ hB htI hUsA _ hUsH
  · have h := hWA.add (hLA.2 t htI x)
    have hd := covLapCurv_sub_of_spatialContDiff S S.bracket hBs hUsA hLAs x
    simp only [WithLp.sub_fst, hd, cutoffNonlinearity, WithLp.add_fst, hInlF, hInrF] at h
    convert h using 1
    · funext s
      simp only [Pi.add_apply, sub_add_cancel]
    · abel
  · have h := hWH.add (hLH.2 t htI x)
    have hd :
        covLap (higgsAct S) (B t) (fun y => (U t y).snd - (L t y).snd) x =
          covLap (higgsAct S) (B t) (fun y => (U t y).snd) x -
            covLap (higgsAct S) (B t) (fun y => (L t y).snd) x :=
      congrFun (covLap_sub_of_contDiff (higgsAct S) hBs hUsH hLHs) x
    simp only [WithLp.sub_snd, hd, cutoffNonlinearity, WithLp.add_snd, hInlS, hInrS] at h
    convert h using 1
    · funext s
      simp only [Pi.add_apply, sub_add_cancel]
    · abel


section ClassicalSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


private theorem cutoff_timeDerivative_of_smooth_slab {a b : ℝ} (hab : a < b)
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ U : ℝ → C(Torus2, E), Continuous U ∧
      (∀ r ∈ Icc a b, (U r : Torus2 → E) = u r) ∧
      ∀ r ∈ Ioo a b, ∃ A : C(Torus2, E), HasDerivAt U A r ∧
        ∀ x, A x = deriv (fun s => u s x) r := by
  let uSlab : C(Icc a b × Torus2, E) := ⟨_, continuous_torusLift_slab hu.continuousOn⟩
  let U := IccExtend hab.le uSlab.curry
  have hU : Continuous U := uSlab.curry.continuous.Icc_extend'
  have hUval (r : ℝ) (hr : r ∈ Icc a b) : (U r : Torus2 → E) = u r := by
    rw [show U r = IccExtend hab.le uSlab.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let d (r : ℝ) (x : Torus2) := derivWithin (fun s => u s x) (Icc a b) r
  have hd : Continuous (fun z : Icc a b × Torus2 => d z.1 z.2) := by
    apply continuous_torusLift_slab (f := d)
    refine ((ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn
      (hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
        (by simp))).congr ?_
    rintro ⟨s, y⟩ hs
    have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
        (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
    exact ((hu.differentiableOn (by simp) _ hs).hasFDerivWithinAt.comp_hasDerivWithinAt
      s hline.hasDerivWithinAt hMap).derivWithin (uniqueDiffOn_Icc hab s hs.1)
  let dSlab : C(Icc a b × Torus2, E) := ⟨_, hd⟩
  let D := IccExtend hab.le dSlab.curry
  have hD : Continuous D := dSlab.curry.continuous.Icc_extend'
  have hDval (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      D s x = deriv (fun t => u t x) s := by
    rw [show D s = IccExtend hab.le dSlab.curry s from rfl,
      IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  refine ⟨U, hU, hUval, fun r hr => ⟨D r, ?_, hDval r hr⟩⟩
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hPrim.const_add (U a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (ev.continuous.comp hU).continuousOn (f' := fun s => ev (D s)) (fun s hs => by
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
      change HasDerivAt (fun q => U q x) (D s x) s
      rw [hDval s hs' x]
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
          (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
      have hd' := (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        hMap).differentiableOn (by simp) s (Ioo_subset_Icc_self hs')
      exact ((hd'.differentiableAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with q hq; exact congrFun (hUval q hq) _))
    ((ev.continuous.comp hD).intervalIntegrable a t)
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hFTC
  change ev (∫ s in a..t, D s) = U t x - U a x at hFTC
  change U t x = U a x + ev (∫ s in a..t, D s)
  rw [hFTC]
  abel

end ClassicalSlab


section ShortSlab

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

local notation "I" => Icc (0 : ℝ)
local notation "G" => torusC1Submodule X

/-- Internal. A uniformly approximable covariant evolution satisfies the flat first-jet
formula on any normalized slab where the lower-order Duhamel operator is contractive. -/
theorem cutoff_exists_flatJetMild_of_classical_approx :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℝ} (hℓ : 0 < ℓ), ℓ ≤ 1 →
      ∀ (D : Fin 2 → C(I ℓ × Torus2, X →L[ℝ] X))
        (Z : C(I ℓ × Torus2, X →L[ℝ] X)),
        C * ℓ ^ (1 / 2 : ℝ) * ((∑ j, ‖D j‖) + ‖Z‖) < 1 →
      ∀ (J : C(I ℓ, G)) (F : C(I ℓ, C(Torus2, X))) (A : ℝ → (Torus2 → X) → Torus2 → X),
        (∀ (s : I ℓ) (f : Torus2 → X), ContDiff ℝ 2 (f ∘ torusProj) → ∀ x,
          A s f x = (∑ j : Fin 2, torusPartial j (torusPartial j f) x) +
            ((∑ j, D j (s, x) (torusPartial j f x)) + Z (s, x) (f x))) →
        (∀ ε > (0 : ℝ), ∃ (u g : ℝ → Torus2 → X) (j' : G),
          IsClassicalSolOn (fun s f x => A s f x + g s x) (I ℓ) u ∧
          ContinuousOn (Function.uncurry g) (I ℓ ×ˢ univ) ∧
          ⇑j'.1.1 = u 0 ∧ ‖j' - J ⟨0, le_rfl, hℓ.le⟩‖ ≤ ε ∧
          (∀ (s : I ℓ) x, ‖g s x - F s x‖ ≤ ε) ∧
          ∀ (s : I ℓ) x, ‖u s x - (J s).1.1 x‖ ≤ ε) →
        ∃ P : C(I ℓ, C(Torus2, X)),
          (∀ s x, P s x = ((∑ j, D j (s, x) (torusPartial j (J s).1.1 x)) +
            Z (s, x) ((J s).1.1 x)) + F s x) ∧
          ∀ s : I ℓ, J s = flatHeatC1 s (J ⟨0, le_rfl, hℓ.le⟩) +
            roughFlatJetDuhamel hℓ.le 0 P s := by
  let complete : CompleteSpace X := FiniteDimensional.complete ℝ X
  obtain ⟨C, hC, hQ⟩ := exists_flatJetDuhamelC1CLM (E := X)
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ hℓ₁ D Z hsmall J F A hA hApprox
  obtain ⟨Q, hQnorm, hQval⟩ := hQ hℓ.le hℓ₁
  obtain ⟨B, hBnorm, hBval⟩ := cutoff_exists_lowerOrderCLM D Z
  let M := (∑ j, ‖D j‖) + ‖Z‖
  let L : ℝ≥0 := ⟨C * ℓ ^ (1 / 2 : ℝ) * M, by dsimp [M]; positivity⟩
  have hL : L < 1 := hsmall
  have hK (w z : C(I ℓ, G)) : ‖Q (B w) - Q (B z)‖ ≤ (L : ℝ) * ‖w - z‖ := by
    rw [← map_sub, ← map_sub]
    calc
      ‖Q (B (w - z))‖ ≤ ‖Q‖ * ‖B (w - z)‖ := Q.le_opNorm _
      _ ≤ (C * ℓ ^ (1 / 2 : ℝ)) * (M * ‖w - z‖) :=
        mul_le_mul hQnorm (hBnorm _) (norm_nonneg _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨B J + F, fun s x => ?_, ?_⟩
  · change B J s x + F s x = _
    rw [hBval]
  have h := cutoff_flatJetMild_of_uniform_approx (fun w => Q (B w)) Q hL hK
    Q.continuous J (J ⟨0, le_rfl, hℓ.le⟩) F ?_
  · intro s
    specialize h s
    rw [← hQval, map_add, ContinuousMap.add_apply, ← add_assoc]
    exact h
  intro ε hε
  obtain ⟨u, g, j', hu, hg, hj', hclose₀, hcloseG, hcloseU⟩ := hApprox ε hε
  obtain ⟨Ju, hJu⟩ := exists_torusC1Path_of_contDiffOn hℓ hu.1
  let gSlab : C(I ℓ × Torus2, X) := ⟨_, hg.comp_continuous
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
    (fun p => ⟨p.1.2, mem_univ _⟩)⟩
  let G' := gSlab.curry
  have hG' (s : I ℓ) (x : Torus2) : G' s x = g s x := rfl
  have hJu0 : Ju ⟨0, le_rfl, hℓ.le⟩ = j' := by
    apply torusC1_ext_value
    intro x
    exact congrFun ((hJu ⟨0, le_rfl, hℓ.le⟩).symm.trans hj'.symm) x
  obtain ⟨U, hU, hUval, hUderiv⟩ := cutoff_timeDerivative_of_smooth_slab hℓ
    (hu.1.of_le (by simp))
  have hJuU (s : I ℓ) : (Ju s).1.1 = U s :=
    ContinuousMap.coe_injective ((hJu s).symm.trans (hUval s s.2).symm)
  have hSpatial (s : ℝ) (hs : s ∈ Ioo 0 ℓ) : ContDiff ℝ 2 (U s ∘ torusProj) := by
    rw [hUval s (Ioo_subset_Icc_self hs)]
    exact (contDiff_torusLift_slice hu.1 (Ioo_subset_Icc_self hs)).of_le (by simp)
  choose P hP using fun s : Ioo (0 : ℝ) ℓ => hUderiv s s.2
  let P' (s : ℝ) : C(Torus2, X) := if hs : s ∈ Ioo 0 ℓ then P ⟨s, hs⟩ else 0
  have hVel (s : ℝ) (hs : s ∈ Ioo 0 ℓ) : HasDerivAt U (P' s) s ∧ ∀ x,
      P' s x = (∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x) +
        IccExtend hℓ.le (B Ju + G') s x := by
    simp only [P', dite_eq_left hs, IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    refine ⟨(hP ⟨s, hs⟩).1, fun x => ?_⟩
    have hd := (hu.2 s (by rwa [interior_Icc]) x).deriv
    let s' : I ℓ := ⟨s, Ioo_subset_Icc_self hs⟩
    have hSp : ContDiff ℝ 2 (u s ∘ torusProj) := by
      rw [← hUval s s'.2]
      exact hSpatial s hs
    change P ⟨s, hs⟩ x = _ + (B Ju s' x + G' s' x)
    have hop : A s (u s) x = _ := hA s' (u s) hSp x
    rw [(hP ⟨s, hs⟩).2 x, hd]
    change A s (u s) x + g s x = _
    rw [hop, hBval, hG',
      hUval s s'.2, ← hJu s']
    abel
  refine ⟨Ju, j', G', hclose₀, ?_, ?_, ?_⟩
  · apply (ContinuousMap.norm_le _ hε.le).2
    intro s
    exact (ContinuousMap.norm_le _ hε.le).2 (hcloseG s)
  · intro s
    apply (ContinuousMap.norm_le _ hε.le).2
    intro x
    change ‖(Ju s).1.1 x - (J s).1.1 x‖ ≤ ε
    rw [← congrFun (hJu s) x]
    exact hcloseU s x
  · intro s
    have hm := cutoff_flatJetMild_of_classical hℓ.le hℓ₁ Ju (B Ju + G') U P'
      hU.continuousOn hJuU hSpatial hVel s
    have hq := hQval (B Ju + G') s
    rw [map_add, ContinuousMap.add_apply] at hq
    calc
      Ju s = flatHeatC1 s (Ju ⟨0, le_rfl, hℓ.le⟩) +
          roughFlatJetDuhamel hℓ.le 0 (B Ju + G') s := hm
      _ = flatHeatC1 s j' + (Q (B Ju) s + Q G' s) := by rw [hJu0, hq]
      _ = _ := (add_assoc _ _ _).symm

end ShortSlab


section SlabBootstrap

universe u

variable {X P : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem cutoff_heatC1_restart {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (j k : torusC1Submodule X) :
    flatHeatC1 (r + t) j + flatHeatC1 t k = flatHeatC1 t (flatHeatC1 r j + k) := by
  apply torusC1ValueCLM_injective
  simp only [map_add, torusC1ValueCLM_apply, flatHeatC1_value]
  change flatHeatOperator (r + t) j.1.1 + flatHeatOperator t k.1.1 =
    flatHeatOperator t (flatHeatOperator r j.1.1 + k.1.1)
  rw [map_add]
  congr 1
  simp only [flatHeatOperator]
  rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal ht hr, add_comm t r]

/-- Internal. A flat first-jet mild equation with a smooth local forcing formula gives
the smooth evolution through the right endpoint and the classical velocities in the interior. -/
theorem cutoff_isClassicalSolOn_of_flat_firstJet {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {Ψ : P × (X × ((Fin 2 → ℝ) →L[ℝ] X)) → X} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    {bg : ℝ → Torus2 → P}
    (hBg : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => bg z.1 (torusProj z.2))
      (Ioc 0 ℓ ×ˢ univ))
    (J : C(Icc (0 : ℝ) ℓ, torusC1Submodule X)) (F : C(Icc (0 : ℝ) ℓ, C(Torus2, X)))
    (hF : ∀ t x, F t x = Ψ (bg t x, (J t).1.1 x, (J t).1.2 x))
    (hJ : ∀ t : Icc (0 : ℝ) ℓ, J t = flatHeatC1 t (J ⟨0, le_rfl, hℓ.le⟩) +
      roughFlatJetDuhamel hℓ.le 0 F t)
    {w : ℝ → Torus2 → X} (hw : ∀ t : Icc (0 : ℝ) ℓ, (J t).1.1 = w t) :
    IsClassicalSolOn (fun t v x => flatLap v x + IccExtend hℓ.le F t x) (Ioc 0 ℓ) w := by
  let complete : CompleteSpace X := FiniteDimensional.complete ℝ X
  let j : C(Ioc (0 : ℝ) ℓ, torusC1Submodule X) := positiveSlabRestrict J
  have hj (s : Ioc (0 : ℝ) ℓ) : (j s).1.1 = w s := hw ⟨s, s.2.1.le, s.2.2⟩
  have hM : IsPositiveJetMild Ψ univ (fun t => bg t) j := by
    refine ⟨fun _ _ => mem_univ _, ?_⟩
    intro r l hr hl _ hrl
    obtain ⟨g, hg, hG⟩ := exists_roughFlatJetDuhamel_restart_shift hℓ.le hℓ₁ zero_lt_one
      F hr hl hrl
    let i (s : Icc (0 : ℝ) l) : Icc (0 : ℝ) ℓ :=
      ⟨r + s, add_nonneg hr.le s.2.1, (add_le_add_right s.2.2 r).trans hrl⟩
    refine ⟨g, ?_, ?_⟩
    · intro s x
      rw [hg s]
      change ((r + (s : ℝ)) ^ (-(0 : ℝ)) • IccExtend hℓ.le F (r + (s : ℝ))) x = _
      rw [neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hℓ.le F (i s).2]
      exact hF (i s) x
    intro s
    let r₀ : Icc (0 : ℝ) ℓ := ⟨r, hr.le, by linarith⟩
    let w₀ := J ⟨0, le_rfl, hℓ.le⟩
    have hzero : j (positiveSlabShift hr hrl ⟨0, le_rfl, hl⟩) = J r₀ :=
      congrArg J (Subtype.ext (add_zero r))
    rw [hzero]
    change J (i s) = flatHeatC1 s (J r₀) + roughFlatJetDuhamel hl 0 g s
    rw [hJ (i s), hJ r₀]
    change flatHeatC1 (r + (s : ℝ)) w₀ + roughFlatJetDuhamel hℓ.le 0 F (r + (s : ℝ)) =
      flatHeatC1 s (flatHeatC1 r w₀ + roughFlatJetDuhamel hℓ.le 0 F r) + _
    rw [hG s, ← add_assoc, cutoff_heatC1_restart hr.le s.2.1]
  have hSmooth := hM.contDiffOn_infty_positiveSlab hℓ₁ isOpen_univ hΨ.contDiffOn hBg hj
  refine ⟨hSmooth, ?_⟩
  have hParts (m : Fin 2) := exists_torusFirstJetPath_of_contDiffOn_Ioc
    (f := fun t => torusPartial m (w t))
    (contDiffOn_torusPartial_Ioc (f := fun t => w t) (m := 1) (hSmooth.of_le (by simp)) m)
  choose W hW using hParts
  have hW' (m : Fin 2) (t : Ioc (0 : ℝ) ℓ) :
      (W m t).1.1 = torusFirstJetPartialCLM m (j t) := by
    ext x
    rw [hW, torusFirstJetPartialCLM_apply, hj]
  intro t ht x
  rw [interior_Ioc] at ht
  have hr : 0 < t / 2 := half_pos ht.1
  have hrt : t / 2 < t := half_lt_self ht.1
  have hrℓ : t / 2 ≤ ℓ := hrt.le.trans ht.2.le
  have hlen : ℓ - t / 2 ≤ 1 := by linarith
  let τ : Icc (t / 2) ℓ := ⟨t, hrt.le, ht.2.le⟩
  let ts : Ioc (0 : ℝ) ℓ := ⟨t, ht.1, ht.2.le⟩
  obtain ⟨G, hG, hd⟩ := hM.exists_window_derivative W hW' hr hrℓ le_rfl hlen
  have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hd τ)
  have hLap := flatLaplacianMap_eq_sum_of_firstJets (j ts) (fun m => W m ts)
    (fun m => hW' m ts) (contDiff_two_of_torusFirstJet_partials _ _ (fun m => hW' m ts))
  have hLapX : (∑ m, torusFirstJetPartialCLM m (W m ts)) x = flatLap (w t) x := by
    rw [← hLap]
    change flatLap (j ts).1.1 x = _
    rw [hj ts]
  have hGx : G τ x = IccExtend hℓ.le F t x := by
    rw [IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
    exact (hG τ x).trans (hF ⟨t, ht.1.le, ht.2.le⟩ x).symm
  change HasDerivWithinAt _ ((∑ m, torusFirstJetPartialCLM m (W m ts)) x + G τ x)
    (Icc (t / 2) ℓ) t at hEval
  rw [hLapX, hGx] at hEval
  refine (hEval.hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hrt ht.2) Ioo_subset_Icc_self)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrt ht.2] with s hs
  change w s x = (j ⟨(projIcc _ _ hrℓ s : ℝ), hr.trans_le (projIcc _ _ hrℓ s).2.1,
    (projIcc _ _ hrℓ s).2.2⟩).1.1 x
  rw [hj, projIcc_of_mem hrℓ (Ioo_subset_Icc_self hs)]

end SlabBootstrap


section PositiveSlabConversion

variable {X P : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Internal. The flat expansion and a smooth force formula turn uniform classical
approximations on positive slabs into a classical solution on the full positive interval. -/
theorem cutoff_isClassicalSolOn_of_positive_approx {T : ℝ}
    {A : ℝ → (Torus2 → X) → Torus2 → X} {F w : ℝ → Torus2 → X}
    (D : Fin 2 → ℝ → Torus2 → X →L[ℝ] X) (Z : ℝ → Torus2 → X →L[ℝ] X)
    (hD : ∀ j, ContinuousOn (Function.uncurry (D j)) (Ioc 0 T ×ˢ univ))
    (hZ : ContinuousOn (Function.uncurry Z) (Ioc 0 T ×ˢ univ))
    (hF : ContinuousOn (Function.uncurry F) (Ioc 0 T ×ˢ univ))
    (hA : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → X, ContDiff ℝ 2 (f ∘ torusProj) → ∀ x,
      A t f x = flatLap f x + ((∑ j, D j t x (torusPartial j f x)) + Z t x (f x)))
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule X)) (hJ : ∀ t : Ioc (0 : ℝ) T, (J t).1.1 = w t)
    {Ψ : P × (X × ((Fin 2 → ℝ) →L[ℝ] X)) → X} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    {bg : ℝ → Torus2 → P}
    (hBg : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ T →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => bg z.1 (torusProj z.2))
        (Icc a b ×ˢ univ))
    (hFactor : ∀ (t : Ioc (0 : ℝ) T) x,
      Ψ (bg t x, (J t).1.1 x, (J t).1.2 x) =
        ((∑ j, D j t x (torusPartial j (J t).1.1 x)) + Z t x ((J t).1.1 x)) + F t x)
    (hApprox : ∀ {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T), ∀ ε > (0 : ℝ),
      ∃ (u g : ℝ → Torus2 → X) (j' : torusC1Submodule X),
        IsClassicalSolOn (fun s f x => A s f x + g s x) (Icc a b) u ∧
        ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ) ∧
        ⇑j'.1.1 = u a ∧ ‖j' - J ⟨a, ha, hab.le.trans hb⟩‖ ≤ ε ∧
        (∀ s ∈ Icc a b, ∀ x, ‖g s x - F s x‖ ≤ ε) ∧
        ∀ s ∈ Icc a b, ∀ x, ‖u s x - w s x‖ ≤ ε) :
    IsClassicalSolOn (fun t f x => A t f x + F t x) (Ioc 0 T) w := by
  let complete : CompleteSpace X := FiniteDimensional.complete ℝ X
  obtain ⟨C, hC, hSmall⟩ := cutoff_exists_flatJetMild_of_classical_approx (X := X)
  have hLocal (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∃ a b, a < t ∧ t ≤ b ∧ (t < T → t < b) ∧ (b = T ∨ t < b) ∧
        IsClassicalSolOn (fun s f x => A s f x + F s x) (Ioc a b) w := by
    let d := t / 2
    have hd : 0 < d := half_pos ht.1
    have hdt : d < t := half_lt_self ht.1
    have hsub : Icc d T ×ˢ (univ : Set Torus2) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono_left fun _ hs => ⟨hd.trans_le hs.1, hs.2⟩
    have hc : IsCompact (Icc d T ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
    choose Md hMd using fun j => hc.exists_bound_of_continuousOn ((hD j).mono hsub)
    obtain ⟨Mz, hMz⟩ := hc.exists_bound_of_continuousOn (hZ.mono hsub)
    let M := (∑ j, max (Md j) 0) + max Mz 0
    have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (le_max_right _ _)
    let L := max (C * M) 1
    have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
    let η := (1 / (2 * L)) ^ 2
    have hη : 0 < η := by dsimp [η]; positivity
    let a := max d (t - min 1 η / 3)
    let b := min T (t + min 1 η / 3)
    have hp : 0 < min 1 η / 3 := div_pos (lt_min zero_lt_one hη) (by norm_num)
    have ha : 0 < a := hd.trans_le (le_max_left _ _)
    have hat : a < t := max_lt hdt (sub_lt_self _ hp)
    have htb : t ≤ b := le_min ht.2 (le_add_of_nonneg_right hp.le)
    have hb : b ≤ T := min_le_left _ _
    have hab := hat.trans_le htb
    let ℓ := b - a
    have hℓ : 0 < ℓ := sub_pos.mpr hab
    have hℓmin : ℓ ≤ min 1 η := by
      have hlower : t - min 1 η / 3 ≤ a := le_max_right _ _
      have hupper : b ≤ t + min 1 η / 3 := min_le_right _ _
      linarith
    have hℓ₁ := hℓmin.trans (min_le_left 1 η)
    have hShift (s : Icc (0 : ℝ) ℓ) : a + (s : ℝ) ∈ Icc a b := by
      refine ⟨le_add_of_nonneg_right s.2.1, ?_⟩
      have hs := s.2.2
      dsimp [ℓ] at hs
      linarith
    have hPos (s : Icc (0 : ℝ) ℓ) : a + (s : ℝ) ∈ Ioc 0 T :=
      ⟨ha.trans_le (hShift s).1, (hShift s).2.trans hb⟩
    let i (s : Icc (0 : ℝ) ℓ) : Ioc (0 : ℝ) T := ⟨a + (s : ℝ), hPos s⟩
    have hi : Continuous i := (continuous_const.add continuous_subtype_val).subtype_mk _
    let P' : C(Icc (0 : ℝ) ℓ, torusC1Submodule X) := J.comp ⟨i, hi⟩
    have hP' (s : Icc (0 : ℝ) ℓ) : (P' s).1.1 = w (a + (s : ℝ)) := hJ (i s)
    let A' (s : ℝ) := A (a + s)
    let c : C(Icc (0 : ℝ) ℓ × Torus2, ℝ × Torus2) :=
      ⟨fun s => (a + (s.1 : ℝ), s.2),
        (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd⟩
    have hc' (p : Icc (0 : ℝ) ℓ × Torus2) : c p ∈ Ioc 0 T ×ˢ univ := ⟨hPos p.1, mem_univ _⟩
    have hcD (p : Icc (0 : ℝ) ℓ × Torus2) : c p ∈ Icc d T ×ˢ univ :=
      ⟨⟨(le_max_left _ _).trans (hShift p.1).1, (hPos p.1).2⟩, mem_univ _⟩
    let D' (j : Fin 2) : C(Icc (0 : ℝ) ℓ × Torus2, X →L[ℝ] X) :=
      ⟨fun p => D j (a + (p.1 : ℝ)) p.2, (hD j).comp_continuous c.continuous hc'⟩
    let Z' : C(Icc (0 : ℝ) ℓ × Torus2, X →L[ℝ] X) :=
      ⟨fun p => Z (a + (p.1 : ℝ)) p.2, hZ.comp_continuous c.continuous hc'⟩
    let F' : C(Icc (0 : ℝ) ℓ, C(Torus2, X)) :=
      (⟨fun p => F (a + (p.1 : ℝ)) p.2, hF.comp_continuous c.continuous hc'⟩ :
        C(Icc (0 : ℝ) ℓ × Torus2, X)).curry
    have hnorm : ((∑ j, ‖D' j‖) + ‖Z'‖) ≤ M := by
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
      · exact (ContinuousMap.norm_le _ (le_max_right _ _)).2
          (fun p => (hMd j (c p) (hcD p)).trans (le_max_left _ _))
      · exact (ContinuousMap.norm_le _ (le_max_right _ _)).2
          (fun p => (hMz (c p) (hcD p)).trans (le_max_left _ _))
    have hSqrt : ℓ ^ (1 / 2 : ℝ) ≤ 1 / (2 * L) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (hℓmin.trans (min_le_right 1 η))).trans_eq
        (Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * L)))
    have hSmall' : C * ℓ ^ (1 / 2 : ℝ) * ((∑ j, ‖D' j‖) + ‖Z'‖) < 1 := calc
      _ ≤ C * (1 / (2 * L)) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSqrt hC) hnorm (by positivity) (by positivity)
      _ = C * M * (1 / (2 * L)) := by ring
      _ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
    obtain ⟨f, hf, hj⟩ := hSmall hℓ hℓ₁ D' Z' hSmall' P' F' A'
      (fun s v hv x => hA _ (hPos s) v hv x) (by
        intro ε hε
        obtain ⟨u, g, j', hu, hg, hj', hjDist, hgDist, huDist⟩ := hApprox ha hab hb ε hε
        have hShiftSet : (fun s : ℝ => a + s) ⁻¹' Icc a b = Icc 0 ℓ := by
          ext s
          change (a ≤ a + s ∧ a + s ≤ b) ↔ (0 ≤ s ∧ s ≤ b - a)
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        have hUs := hu.comp_const_add a
        rw [hShiftSet] at hUs
        refine ⟨fun s => u (a + s), fun s => g (a + s), j', hUs, ?_, ?_, ?_,
          fun s => hgDist _ (hShift s), fun s x => ?_⟩
        · exact hg.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨hShift ⟨p.1, hp.1⟩, hp.2⟩)
        · simpa only [add_zero] using hj'
        · have hi₀ : i ⟨0, le_rfl, hℓ.le⟩ = ⟨a, ha, hab.le.trans hb⟩ := Subtype.ext (add_zero a)
          change ‖j' - J (i ⟨0, le_rfl, hℓ.le⟩)‖ ≤ ε
          rw [hi₀]
          exact hjDist
        rw [hP' s]
        exact huDist _ (hShift s) x)
    · have hBg' : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × (Fin 2 → ℝ) => bg (a + p.1) (torusProj p.2)) (Icc 0 ℓ ×ˢ univ) :=
        (hBg ha hab hb).comp
        ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun p hp => ⟨hShift ⟨p.1, hp.1⟩, hp.2⟩)
      have hFact (s : Icc (0 : ℝ) ℓ) (x : Torus2) :
          f s x = Ψ (bg (a + (s : ℝ)) x, (P' s).1.1 x, (P' s).1.2 x) :=
        (hf s x).trans (hFactor (i s) x).symm
      have hsol := cutoff_isClassicalSolOn_of_flat_firstJet hℓ hℓ₁ hΨ
        (bg := fun s => bg (a + s)) (hBg'.mono (prod_mono_left Ioc_subset_Icc_self))
        P' f hFact hj (w := fun s => w (a + s)) hP'
      have hBack := hsol.comp_const_add (-a)
      have htSet : (fun s : ℝ => -a + s) ⁻¹' Ioc 0 ℓ = Ioc a b := by
        ext s
        change (0 < -a + s ∧ -a + s ≤ b - a) ↔ (a < s ∧ s ≤ b)
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [htSet] at hBack
      refine ⟨a, b, hat, htb, fun htT => lt_min htT (lt_add_of_pos_right _ hp), ?_, ?_⟩
      · rcases ht.2.eq_or_lt with he | hlt
        · left
          exact min_eq_left (he ▸ le_add_of_nonneg_right hp.le)
        · exact Or.inr (lt_min hlt (lt_add_of_pos_right _ hp))
      have hflat : IsClassicalSolOn
          (fun s v x => flatLap v x + IccExtend hℓ.le f (-a + s) x) (Ioc a b) w := by
        simpa only [← add_assoc, add_neg_cancel, zero_add] using hBack
      refine ⟨hflat.1, ?_⟩
      rw [interior_Ioc]
      intro s hs x
      let r : Icc (0 : ℝ) ℓ := ⟨-a + s, by dsimp [ℓ]; constructor <;> linarith [hs.1, hs.2]⟩
      have hval : a + (r : ℝ) = s := by dsimp [r]; ring
      have hws : ContDiff ℝ 2 (w s ∘ torusProj) :=
        (contDiff_torusLift_slice hflat.1 ⟨hs.1, hs.2.le⟩).of_le (by simp)
      have hd := hflat.2 s (by rwa [interior_Ioc]) x
      refine hd.congr_deriv ?_
      change flatLap (w s) x + IccExtend hℓ.le f (-a + s) x = A s (w s) x + F s x
      rw [IccExtend_of_mem _ _ r.2, hf r x]
      change flatLap (w s) x + (((∑ j, D j (a + (r : ℝ)) x
        (torusPartial j (P' r).1.1 x)) + Z (a + (r : ℝ)) x ((P' r).1.1 x)) +
        F (a + (r : ℝ)) x) = _
      rw [hP' r, hval, hA s ⟨ha.trans hs.1, hs.2.le.trans hb⟩ _ hws x]
      abel
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, b, haz, hzb, _, hnear, hsol⟩ := hLocal z.1 hz.1
    apply (hsol.1 z ⟨⟨haz, hzb⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
    have hlo : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 z, a < q.1 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds haz)
    rcases hnear with rfl | hlt
    · filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq'
      exact ⟨⟨hq, hq'.1.2⟩, mem_univ _⟩
    have hhi : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 z, q.1 < b :=
      continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
    filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, hhi.filter_mono nhdsWithin_le_nhds]
      with q hq hq'
    exact ⟨⟨hq, hq'.le⟩, mem_univ _⟩
  rw [interior_Ioc]
  intro t ht x
  obtain ⟨a, b, ha, _, hb, _, hsol⟩ := hLocal t (Ioo_subset_Ioc_self ht)
  exact hsol.2 t (by rw [interior_Ioc]; exact ⟨ha, hb ht.2⟩) x

end PositiveSlabConversion

end YangMillsGlobal.Proofs

end
