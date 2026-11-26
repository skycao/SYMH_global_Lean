module

public import YangMillsGlobal.Global.OrdinaryRoughJumpFour
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.JumpCurlDiv
import YangMillsGlobal.Stochastic.JumpCurlSplit
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.RoughComparison

/-! # The deterministic and stochastic reductions at the ordinary forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#100; C7). Continuity of a positive-source terminal kernel on the incoming slab. -/
theorem roughJump_terminal_kernel_cont_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {a b T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) (hb : b - a ≤ T) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => q (z.1.1 - a) z.2 (b - a) z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ) := by
  let e := ((IsOpenQuotientMap.id (X := ℝ)).prodMap torusProj_isOpenQuotientMap).prodMap
    torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (e.restrictPreimage _).continuous_comp_iff.mp
  let R (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
      ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1.1 - a, z.2, b - a, z.1.2)
  have hR : Continuous R := by fun_prop
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨sub_pos.mpr z.property.1.1.1, sub_lt_sub_right z.property.1.1.2 a, hb⟩)

/-- Internal (#100; C7). Time and space integrals commute with a continuous terminal slice. -/
theorem roughJump_integral_duhamel_swap_internal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Torus2 → Torus2 → E} {D : ℝ}
    (hg : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => g z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    (hD : ∀ r ∈ Ioo a b, ∀ z, ‖∫ y, g r y z‖ ≤ D) :
    Continuous (fun z => ∫ r in a..b, ∫ y, g r y z) ∧
      ∀ {P : Torus2 → E →L[ℝ] F}, Continuous P →
        (∫ z, P z (∫ r in a..b, ∫ y, g r y z)) =
          ∫ r in a..b, ∫ y, ∫ z, P z (g r y z) := by
  let F₀ (r : ℝ) (z : Torus2) := ∫ y, g r y z
  let μ := volume.restrict (Ioo a b)
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hF₀ : ContinuousOn (Function.uncurry F₀) (Ioo a b ×ˢ univ) :=
    continuousOn_integral_of_compact_support isCompact_univ hg (by simp)
  have hFi (z : Torus2) : Integrable (fun r => F₀ r z) μ := by
    refine (integrable_const D).mono' ?_ (hμ.mono fun r hr => hD r hr z)
    exact (hF₀.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, trivial⟩)).aestronglyMeasurable measurableSet_Ioo
  constructor
  · simp only [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact continuous_of_dominated (bound := fun _ => D)
      (fun z => (hFi z).aestronglyMeasurable)
      (fun z => hμ.mono fun r hr => hD r hr z) (integrable_const _)
      (hμ.mono fun r hr => hF₀.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hr, trivial⟩))
  intro P hP
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  have hPF : Integrable (fun p : ℝ × Torus2 => P p.2 (F₀ p.1 p.2)) (μ.prod volume) := by
    refine (integrable_const (M * D)).mono' ?_ ?_
    · rw [show μ = volume.restrict (Ioo a b) from rfl, Measure.restrict_prod_eq_prod_univ]
      exact ((hP.comp continuous_snd).continuousOn.clm_apply hF₀).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
      exact ((P p.2).le_opNorm _).trans (mul_le_mul (hM p.2 (mem_univ _)) (hD p.1 hp p.2)
        (norm_nonneg _) ((norm_nonneg (P p.2)).trans (hM p.2 (mem_univ _))))
  simp only [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  calc
    _ = ∫ z, ∫ r, P z (F₀ r z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => ((P z).integral_comp_comm (hFi z)).symm)
    _ = ∫ r, (∫ z, P z (F₀ r z)) ∂μ := (integral_integral_swap hPF).symm
    _ = _ := by
      refine integral_congr_ae (hμ.mono fun r hr => ?_)
      have hgr : Continuous (fun p : Torus2 × Torus2 => g r p.2 p.1) :=
        hg.comp_continuous ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
          (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
      calc
        _ = ∫ z, ∫ y, P z (g r y z) := integral_congr_ae (ae_of_all _ fun z =>
          ((P z).integral_comp_comm
            ((hgr.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (.of_compactSpace _))).symm)
        _ = _ := integral_integral_swap
          (((hP.comp continuous_fst).clm_apply hgr).integrable_of_hasCompactSupport
            (.of_compactSpace _))
/-- Internal (#100; C7). Restrict the incoming curvature kernel to a positive restart. -/
private theorem roughJump_curvature_kernel_restart_internal (S : YMHSetting n 𝔤 V) {a m σ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (σ - a) (fun r => B (a + r)) q) (ham : a ≤ m) :
    IsCovHeatKernelCurv S S.bracket (σ - m) (fun r => B (m + r))
      (fun r y s x => q (m - a + r) y (m - a + s) x) := by
  have h := IsCovHeatKernelCurv.comp_const_add S S.bracket (sub_nonneg.mpr ham) hq
  simpa only [← add_assoc, add_sub_cancel, show σ - a - (m - a) = σ - m by ring] using h

/-- Internal (#100; C7). Trim the incoming response before its support. -/
private theorem roughJump_duhamel_restart_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a m s : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {h : ℝ × Torus2 → E}
    (ham : a ≤ m) (hms : m ≤ s) (hm : ∀ r < m, ∀ y, h (r, y) = 0) (x : Torus2) :
    (∫ r in a..s, ∫ y, q (r - a) y (s - a) x (h (r, y))) =
      ∫ r in m..s, ∫ y, q (r - a) y (s - a) x (h (r, y)) :=
  roughJump_integral_trim_internal ham hms fun r hr => by simp [hm r hr.2]

/-- Internal (#100; C7). Classical outgoing evolution of a smooth incoming endpoint. -/
private theorem roughJump_classical_outgoing_internal (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    ∃ u : ℝ → Torus2 → OneFormVal 𝔤,
      IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) u ∧ u 0 = f := by
  -- Subtract the time-independent negative datum from a zero-initial-data forced solution.
  let v (y : Torus2) := -f y
  let G (r : ℝ) (y : Torus2) := -covLapCurv S S.bracket (B r) v y
  let A := S.bracket.toContinuousBilinearMap
  have hv := hf.neg
  have hv' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => v (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    (hv.comp contDiff_snd).contDiffOn
  have hD (j : Fin 2) := contDiffOn_covLapCurvFirstOrder_lift A hB.1 j
  have hZ := contDiffOn_covLapCurvZerothOrder_lift S A hT (m := (⊤ : ℕ∞)) (by simpa using hB.1)
  have hpart (j : Fin 2) := contDiffOn_torusPartial_lift (f := fun _ => v) hT
    (m := (⊤ : ℕ∞)) (by simpa using hv') j
  have hpart₂ (j : Fin 2) := contDiffOn_torusPartial_lift (f := fun _ => torusPartial j v) hT
    (m := (⊤ : ℕ∞)) (by simpa using hpart j) j
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = S.bracket := by
    ext X y
    exact S.bracket.toContinuousBilinearMap_apply X y
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
    refine (((ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (hpart₂ j).add ((hD j).clm_apply (hpart j))).add
      (hZ.clm_apply hv')).neg).congr fun z hz => ?_
    simpa only [G, hAct] using congrArg Neg.neg
      (covLapCurv_eq_sum_torusPartial_add S A
        (contDiff_torusLift_slice (hB.1.of_le (by simp)) hz.1) (hv.of_le (by simp)) (torusProj z.2))
  obtain ⟨w, P, hw, hw₀, _, hwEq⟩ := exists_smooth_forcedCovLapCurvSlab_zero S S.bracket hT hB.1 hG
  refine ⟨fun r y => w r y - v y, ⟨hw.sub hv', ?_⟩, ?_⟩
  · intro r hr y
    have hr' := interior_subset hr
    have hd := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt r
      (((hwEq r hr').1).hasDerivAt (mem_interior_iff_mem_nhds.mp hr))
    have hd' := hd.sub_const (v y)
    change HasDerivAt (fun s => w s y - v y) (P r y) r at hd'
    rw [(hwEq r hr').2] at hd'
    dsimp only [G] at hd'
    rw [← sub_eq_add_neg] at hd'
    have hBs : ContDiff ℝ 1 (B r ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 hr').of_le (by simp)
    have hws : ContDiff ℝ 2 ((w r : Torus2 → OneFormVal 𝔤) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s x => w s x) hw hr').of_le (by simp)
    change HasDerivAt (fun s => w s y - v y)
      (covLapCurv S S.bracket (B r) (fun z => w r z - v z) y) r
    rw [covLapCurv_sub_of_spatialContDiff S S.bracket hBs hws (hv.of_le (by simp))]
    exact hd'
  · funext y
    simp [hw₀, v]

/-- Internal (#100; C7). A classical outgoing solution is represented by the closed source slice. -/
private theorem roughJump_classical_sourceSlice_internal (S : YMHSetting n 𝔤 V) {T b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {u : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) u)
    (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) {K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K z))) :
    Continuous K ∧ u b x = ∫ z, K z (u 0 z) := by
  obtain ⟨L, hL, hLq⟩ := exists_curvatureKernel_closed_source_slice S S.bracket
    S.inner_bracket_left (half_pos hb) (half_lt_self hb) hbT
    (hB.1.mono (prod_mono (Icc_subset_Icc_right hbT) Subset.rfl)) hq x
  have hL' := roughJump_continuousOn_slab_internal (f := fun z => L z.1 z.2) hL.continuousOn
  have h₀ : (0 : ℝ) ∈ Icc 0 (b / 2) := ⟨le_rfl, (half_pos hb).le⟩
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (b / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hb))] with r hr hr'
    exact ⟨hr, hr'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (hNear.mono fun _ hr => Ioc_subset_Icc_self hr))
  have hKL : K = L 0 := by
    funext z
    have hLz := hL'.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => show (r, z) ∈ Icc 0 (b / 2) ×ˢ univ from ⟨hr, trivial⟩)
    exact tendsto_nhds_unique_of_eventuallyEq (hK z) ((hLz 0 h₀).mono_left hFilter)
      (hNear.mono fun r hr => (hLq r hr z).symm)
  rw [hKL]
  refine ⟨hL'.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨h₀, trivial⟩), ?_⟩
  have hSmall : Icc 0 (b / 2) ⊆ Icc 0 T := Icc_subset_Icc_right ((half_lt_self hb).le.trans hbT)
  have hInt : ContinuousOn (fun r => ∫ z, L r z (u r z)) (Icc 0 (b / 2)) :=
    continuousOn_integral_of_compact_support isCompact_univ
      (hL'.clm_apply ((roughJump_continuousOn_slab_internal (f := fun z => u z.1 z.2)
        hu.1.continuousOn).mono
        (prod_mono hSmall Subset.rfl))) (by simp)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((hInt 0 h₀).mono_left hFilter) ?_
  filter_upwards [hNear] with r hr
  have hrb := hr.2.trans_lt (half_lt_self hb)
  have hrT := hrb.trans_le hbT
  have hr₀ : r ∈ Icc 0 T := ⟨hr.1.le, hrT.le⟩
  obtain ⟨w, hw, hw₀, hwRep⟩ := hq.2 r ⟨hr.1, hrT⟩ (u r) (contDiff_torusLift_slice hu.1 hr₀)
  have hsub : Icc r T ⊆ Icc 0 T := Icc_subset_Icc_left hr.1.le
  have hu' : IsClassicalSolOn (fun s => covLapCurv S S.bracket (B s)) (Icc r T) u :=
    ⟨hu.1.mono (prod_mono hsub Subset.rfl), fun s hs => hu.2 s (interior_mono hsub hs)⟩
  rw [(eqOn_isClassicalSolOn_covLapCurv S S.bracket S.inner_bracket_left hrT
    (hB.1.mono (prod_mono hsub Subset.rfl)) hu' hw hw₀.symm ⟨hrb.le, hbT⟩ : u b = w b),
    hwRep b ⟨hrb, hbT⟩ x]
  simp_rw [hLq r hr]

/-- Internal (#100; C7). A test supported inside the incoming window has a
continuous outgoing response through the jump time. -/
theorem roughJump_outgoing_response_cont_internal (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)))
    {c d : ℝ} (hac : a < c) (hdσ : d < σ)
    (hsupp : ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0)
    (haσ : a < σ) (horizon : σ < a + 2) :
    ∃ u : ℝ × Torus2 → Conn, ContinuousOn u (Icc σ (a + 2) ×ˢ univ) ∧
      ∀ r ∈ Ioc σ (a + 2), ∀ y, u (r, y) = ∫ s in a..σ, ∫ z, Q s z r y (h (s, z)) := by
  let T := a + 2 - σ
  let B (r : ℝ) := Bp (σ + r)
  have hT : 0 < T := sub_pos.mpr horizon
  have hB : IsYMFlowOn S (Icc 0 T) B :=
    (hBp.comp_const_add σ).mono fun _ hr =>
      ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
  let f (z : Torus2) := ∫ s in a..σ, ∫ y, qm (s - a) y (σ - a) z (h (s, y))
  let m := min ((a + c) / 2) ((a + σ) / 2)
  have ham : a < m := lt_min (by linarith) (by linarith)
  have hmσ : m < σ := (min_le_right _ _).trans_lt (by linarith)
  have hmc : m < c := (min_le_left _ _).trans_lt (by linarith)
  have hBm' := hBm.mono (show Icc m σ ⊆ Ioc a σ from fun _ hz => ⟨ham.trans_le hz.1, hz.2⟩)
  have hqm' := roughJump_curvature_kernel_restart_internal S hqm ham.le
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := by
    let w (t : ℝ) (x : Torus2) :=
      ∫ s in m..t, ∫ y, qm (m - a + (s - m)) y (m - a + (t - m)) x (h (s, y))
    have hsol := isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon S hBm' hqm'
      (h := fun r y => h (r, y)) hh.contDiffOn
    have hs := contDiff_torusLift_slice (f := w) hsol.1
      (show σ ∈ Icc m σ from ⟨hmσ.le, le_rfl⟩)
    have hfw : f = w σ := by
      funext z
      simpa only [f, w, show ∀ r : ℝ, m - a + (r - m) = r - a by intro r; ring] using
        (roughJump_duhamel_restart_internal (q := qm) ham.le hmσ.le
          (fun r hr y => hsupp (r, y) fun hz => (not_lt_of_ge hz.1) (hr.trans hmc)) z)
    rw [hfw]
    exact hs
  obtain ⟨u, hu, hu₀⟩ := roughJump_classical_outgoing_internal S hT hB hf
  let response (r : ℝ) (y : Torus2) := ∫ s in a..σ, ∫ z, Q s z r y (h (s, z))
  have hqmC := roughJump_terminal_kernel_cont_internal (show IsFundamentalSolOn _ _ qm from hqm)
    (b := σ) le_rfl
  have hhC : Continuous h := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hh.continuous
  have hg := hqmC.clm_apply
    (hhC.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
  have hsub : (Icc c d ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2) ⊆
      (Ioo a σ ×ˢ univ) ×ˢ univ :=
    prod_mono (prod_mono (fun _ hz => ⟨hac.trans_le hz.1, hz.2.trans_lt hdσ⟩) Subset.rfl)
      Subset.rfl
  obtain ⟨D, hD⟩ := ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ)
    |>.exists_bound_of_continuousOn (hg.mono hsub)
  have hD' (r : ℝ) (_hr : r ∈ Ioo a σ) (z : Torus2) :
      ‖∫ y, qm (r - a) y (σ - a) z (h (r, y))‖ ≤ ∫ _ : Torus2, max D 0 := by
    refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y => ?_)
    by_cases hr : r ∈ Icc c d
    · exact (hD ((r, z), y) ⟨⟨hr, trivial⟩, trivial⟩).trans (le_max_left _ _)
    · simp [hsupp (r, y) hr]
  have hpost (r : ℝ) (hr : r ∈ Ioc σ (a + 2)) : u (r - σ) = response r := by
    funext y
    obtain ⟨hKc, hrep⟩ := roughJump_classical_sourceSlice_internal S hB hqp hu
      (sub_pos.mpr hr.1) (sub_le_sub_right hr.2 σ) y (hKp r hr y)
    rw [hrep, hu₀]
    change (∫ z, Kp r y z (∫ s in a..σ, ∫ w, qm (s - a) w (σ - a) z (h (s, w)))) = response r y
    rw [(roughJump_integral_duhamel_swap_internal haσ.le hg hD').2 hKc]
    refine intervalIntegral.integral_congr_Ioo_of_le haσ.le fun s hs =>
      integral_congr_ae (ae_of_all _ fun z => ?_)
    have hcol : Continuous (fun w => qm (s - a) z (σ - a) w) :=
      hqmC.comp_continuous ((continuous_const.prodMk continuous_id).prodMk continuous_const)
        (fun _ => ⟨⟨hs, trivial⟩, trivial⟩)
    change (∫ w, Kp r y w (qm (s - a) z (σ - a) w (h (s, z)))) = Q s z r y (h (s, z))
    rw [hQ s hs z r hr y]
    exact (ContinuousLinearMap.integral_apply (integrable_kernel_comp_of_continuous hcol hKc)
      (h (s, z))).symm
  refine ⟨fun z => u (z.1 - σ) z.2, ?_, fun r hr y => congrFun (hpost r hr) y⟩
  exact (roughJump_continuousOn_slab_internal (f := fun z => u z.1 z.2) hu.1.continuousOn).comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨⟨sub_nonneg.mpr hz.1.1, sub_le_sub_right hz.1.2 σ⟩, hz.2⟩)

/-- Internal (#100; C7). The component of the covariant curvature derivative that
appears in the scalar curl equation. -/
@[expose] noncomputable def roughJump_curvatureDerivative_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (i : Fin 2) (z : ℝ × Torus2) : 𝔤 :=
  covD S.bracket (B z.1) i (fun y => curvature S (B z.1) y 0 1) z.2

/-- Internal (#100; C7). The rough part of the incoming derivative after removing
the adjoint transform of the smooth reference derivative. -/
@[expose] noncomputable def roughJump_roughDerivative_internal (S : YMHSetting n 𝔤 V)
    (Bm Bs : ℝ → Torus2 → Conn) (g : ℝ → Torus2 → S.G) (i : Fin 2) (z : ℝ × Torus2) : 𝔤 :=
  roughJump_curvatureDerivative_internal S Bm i z -
    S.matrixAdjointOperator (g z.1 z.2) (roughJump_curvatureDerivative_internal S Bs i z)

/-- Internal (#100; C7). The incoming bracket after scalar gluing. -/
@[expose] noncomputable def roughJump_incomingBracket_internal (S : YMHSetting n 𝔤 V)
    (s T : ℝ) (pm : Kernel 𝔤) (Pp : Torus2 → 𝔤 →L[ℝ] 𝔤)
    (v : ℝ → Torus2 → Conn) (i : Fin 2) (F : ℝ × Torus2 → 𝔤) : 𝔤 :=
  ∫ r in s..T, ∫ y, (∫ w, (Pp w).comp (pm (r - s) y (T - s) w))
    ((2 : ℝ) • S.bracket (F (r, y)) (v r y i))

/-- Internal (#100; C7). A function continuous at positive times and zero near
the lower endpoint is continuous on the closed slab. -/
private theorem roughJump_continuousOn_of_zero_prefix_internal {E : Type*}
    [TopologicalSpace E] [Zero E] {s T c : ℝ} (hsT : s < T) (hsc : s < c)
    {u : ℝ × Torus2 → E} (hu : ContinuousOn u (Ioc s T ×ˢ univ))
    (hz : ∀ z : ℝ × Torus2, z.1 ∈ Icc s T → z.1 < c → u z = 0) :
    ContinuousOn u (Icc s T ×ˢ univ) := by
  obtain ⟨m, hsm, hm⟩ := exists_between (lt_min hsc hsT)
  have hmc := hm.trans_le (min_le_left c T)
  have hmT := hm.trans_le (min_le_right c T)
  have h₁ : ContinuousOn u (Icc s m ×ˢ univ) := continuousOn_const.congr
    (fun z hz' => hz z ⟨hz'.1.1, hz'.1.2.trans hmT.le⟩ (hz'.1.2.trans_lt hmc))
  have h₂ := hu.mono (prod_mono_left (show Icc m T ⊆ Ioc s T from
    fun _ hr => ⟨hsm.trans_le hr.1, hr.2⟩))
  apply (h₁.union_of_isClosed h₂ (isClosed_Icc.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ)).mono
  intro z hz
  rcases le_total z.1 m with hr | hr
  · exact Or.inl ⟨⟨hz.1.1, hr⟩, hz.2⟩
  · exact Or.inr ⟨⟨hr, hz.1.2⟩, hz.2⟩

/-- Internal (#100; C7). Pairing with the scalar heat kernel preserves continuity
of the forced endpoint. -/
private theorem roughJump_scalar_endpoint_cont_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hsT : s < T) {Bm : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    {pm : Kernel 𝔤} (hpm : IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm)
    {f : ℝ × Torus2 → 𝔤} (hf : ContinuousOn f (Icc s T ×ˢ univ)) :
    Continuous (fun z => ∫ r in s..T, ∫ y, pm (r - s) y (T - s) z (f (r, y))) := by
  have hpmC := roughJump_terminal_kernel_cont_internal (show IsFundamentalSolOn _ _ pm from hpm)
    (b := T) le_rfl
  have hfc := hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z (hz : z ∈ (Ioo s T ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) =>
      show (z.1.1, z.2) ∈ Icc s T ×ˢ univ from ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  have hM₀ : 0 ≤ M := (norm_nonneg (f (s, 0))).trans (hM _ ⟨⟨le_rfl, hsT.le⟩, mem_univ _⟩)
  have hSlice (r : ℝ) (hr : r ∈ Ioo s T) (z : Torus2) :
      ‖∫ y, pm (r - s) y (T - s) z (f (r, y))‖ ≤ M := by
    have hLag := sub_pos.mpr hr.2
    have hc : Continuous (fun y => torusHeatKernel (T - r) (z - y)) :=
      (continuous_torusHeatKernel hLag).comp (continuous_const.sub continuous_id)
    have hnorm (y : Torus2) : ‖pm (r - s) y (T - s) z‖ ≤ torusHeatKernel (T - r) (z - y) := by
      have hh := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
        S.inner_bracket_left hpm (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 s) le_rfl
        (fun r' hr' => (contDiff_torusLift_slice hBm.1 (show s + r' ∈ Ioc s T from
          ⟨by linarith [hr.1, hr'.1], by linarith [hr'.2]⟩)).of_le (by simp)) y z
      simpa only [sub_sub_sub_cancel_right] using hh
    calc
      _ ≤ ∫ y, M * torusHeatKernel (T - r) (z - y) := by
        refine norm_integral_le_of_norm_le
          ((hc.const_mul M).integrable_of_hasCompactSupport (.of_compactSpace _))
          (ae_of_all _ fun y => ?_)
        rw [mul_comm M]
        exact ((pm (r - s) y (T - s) z).le_opNorm _).trans
          (mul_le_mul (hnorm y) (hM _ ⟨Ioo_subset_Icc_self hr, mem_univ _⟩)
            (norm_nonneg _) (torusHeatKernel_pos hLag _).le)
      _ = M := by
        rw [integral_const_mul]
        simp only [← neg_sub _ z, torusHeatKernel_neg hLag]
        rw [integral_sub_right_eq_self, integral_torusHeatKernel hLag, mul_one]
  exact (roughJump_integral_duhamel_swap_internal (F := 𝔤)
    (g := fun r y z => pm (r - s) y (T - s) z (f (r, y)))
    hsT.le (hpmC.clm_apply hfc) hSlice).1

/-- Internal (#100; C7). Joint continuity of the heat-weighted energy density on the open slab. -/
private theorem roughJump_continuousOn_heat_dissipation_internal {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2)) :
    ContinuousOn (fun z : Torus2 × (ℝ × Torus2) =>
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * d z.2.1 z.2.2)
      (univ ×ˢ (Ioo a b ×ˢ univ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : Continuous (fun q : Ioi (0 : ℝ) × Torus2 => torusHeatKernel q.1 q.2) :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hval := continuous_subtype_val
    (p := (· ∈ univ ×ˢ (Ioo a b ×ˢ univ) : Torus2 × (ℝ × Torus2) → Prop))
  have htime := continuous_fst.comp (continuous_snd.comp hval)
  have hy := continuous_snd.comp (continuous_snd.comp hval)
  exact (hp.comp (((continuous_const.sub htime).subtype_mk
    (fun z => sub_pos.mpr (z.property.2.1.2.trans_le hbt))).prodMk
      ((continuous_fst.comp hval).sub hy))).mul
    (hd.comp ((htime.subtype_mk
      (fun z => Ioo_subset_Icc_self z.property.2.1)).prodMk hy))

/-- Internal (#100; C7). Product integrability of the heat-weighted energy density. -/
private theorem roughJump_integrable_heat_dissipation_prod_internal {a b t : ℝ} (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    let μ := (volume : Measure Torus2)
    let ν := (volume : Measure ℝ).restrict (Ioo a b)
    let D (z : ℝ × Torus2) := d z.1 z.2
    let F (z : Torus2 × (ℝ × Torus2)) :=
      torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
    Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D := by
  intro μ ν D F
  have hd' : ContinuousOn D (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hd.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.property.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hD : Integrable D (ν.prod μ) := by
    have heq : ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) :=
      Measure.restrict_prod_eq_prod_univ (Ioo a b)
    rw [heq]
    exact (hd'.integrableOn_compact (μ := (volume : Measure ℝ).prod μ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hmeas : AEStronglyMeasurable F (μ.prod (ν.prod μ)) := by
    rw [show ν.prod μ = ((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ (Ioo a b)]
    have heq := Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ).prod μ)
      (univ : Set Torus2) (Ioo a b ×ˢ (univ : Set Torus2))
    rw [Measure.restrict_univ] at heq
    rw [heq]
    exact (roughJump_continuousOn_heat_dissipation_internal hbt hd).aestronglyMeasurable
      (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hs : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Ioo a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      (hν.mono fun _ hz => Filter.Eventually.of_forall fun _ => hz)
  have hslice {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) :
      Integrable (fun x => F (x, z)) μ := by
    have hK : Continuous (fun x : Torus2 => torusHeatKernel (t - z.1) (x - z.2)) :=
      (continuous_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt))).comp
        (continuous_id.sub (continuous_const (y := z.2)))
    have hc : Continuous (fun x => F (x, z)) :=
      hK.mul (continuous_const (y := D z))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass {z : ℝ × Torus2} (hz : z.1 ∈ Ioo a b) : ∫ x, F (x, z) ∂μ = D z := by
    simp only [F, integral_mul_const]
    rw [integral_sub_right_eq_self (torusHeatKernel (t - z.1)) z.2,
      integral_torusHeatKernel (sub_pos.mpr (hz.2.trans_le hbt)), one_mul]
  have hnorm : (fun z => ∫ x, ‖F (x, z)‖ ∂μ) =ᵐ[ν.prod μ] D := by
    filter_upwards [hs] with z hz
    rw [integral_congr_ae (Filter.Eventually.of_forall (fun x =>
      Real.norm_of_nonneg (mul_nonneg
        (torusHeatKernel_pos (sub_pos.mpr (hz.2.trans_le hbt)) (x - z.2)).le
        (hd₀ z.1 z.2)))), hmass hz]
  have hF : Integrable F (μ.prod (ν.prod μ)) :=
    (integrable_prod_iff' hmeas).2 ⟨hs.mono fun _ => hslice, hD.congr hnorm.symm⟩
  exact ⟨hF, hD, hs.mono fun _ => hmass⟩
/-- Internal (#100; C7). Heat mass one removes the terminal spatial weight. -/
private theorem roughJump_integrable_and_integral_heat_dissipation_internal {a b t : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t)
    {d : ℝ → Torus2 → ℝ} (hd : Continuous (fun q : Icc a b × Torus2 => d q.1 q.2))
    (hd₀ : ∀ s y, 0 ≤ d s y) :
    Integrable (fun x => ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) ∧
      (∫ x, ∫ s in a..b, ∫ y, torusHeatKernel (t - s) (x - y) * d s y) =
        ∫ s in a..b, ∫ y, d s y := by
  let μ := (volume : Measure Torus2)
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  let D (z : ℝ × Torus2) := d z.1 z.2
  let F (z : Torus2 × (ℝ × Torus2)) :=
    torusHeatKernel (t - z.2.1) (z.1 - z.2.2) * D z.2
  have hprod : Integrable F (μ.prod (ν.prod μ)) ∧ Integrable D (ν.prod μ) ∧
      (fun z => ∫ x, F (x, z) ∂μ) =ᵐ[ν.prod μ] D :=
    roughJump_integrable_heat_dissipation_prod_internal hbt hd hd₀
  obtain ⟨hF, hD, hmass⟩ := hprod
  have hinterval (g : ℝ → ℝ) : (∫ s in a..b, g s) = ∫ s, g s ∂ν :=
    (intervalIntegral.integral_of_le hab).trans integral_Ioc_eq_integral_Ioo
  simp only [hinterval]
  have hrow : (fun x => ∫ z, F (x, z) ∂(ν.prod μ)) =ᵐ[μ]
      (fun x => ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν) := by
    filter_upwards [hF.prod_right_ae] with x hx
    exact integral_prod _ hx
  refine ⟨hF.integral_prod_left.congr hrow, ?_⟩
  calc
    (∫ x, ∫ s, ∫ y, F (x, (s, y)) ∂μ ∂ν ∂μ) =
        ∫ x, ∫ z, F (x, z) ∂(ν.prod μ) ∂μ := integral_congr_ae hrow.symm
    _ = ∫ z, ∫ x, F (x, z) ∂μ ∂(ν.prod μ) :=
      integral_integral_swap (f := fun x z => F (x, z)) hF
    _ = ∫ z, D z ∂(ν.prod μ) := integral_congr_ae hmass
    _ = ∫ s, ∫ y, d s y ∂μ ∂ν := integral_prod _ hD

/-- Internal (#100; C7). Scalar propagation to the incoming endpoint followed
by an outgoing scalar source slice. -/
@[expose] noncomputable def roughJump_scalarThroughJump_internal
    (s T : ℝ) (pm : Kernel 𝔤) (Pp : Torus2 → 𝔤 →L[ℝ] 𝔤) (f : ℝ × Torus2 → 𝔤) : 𝔤 :=
  ∫ z, Pp z (∫ r in s..T, ∫ y, pm (r - s) y (T - s) z (f (r, y)))

/-- Internal (#100; C7). On a smooth slab the first covariant derivative of
curvature is continuous. -/
theorem roughJump_curvatureDerivative_cont_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hsT : s < T) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc s T) B)
    (i : Fin 2) :
    ContinuousOn (roughJump_curvatureDerivative_internal S B i) (Icc s T ×ˢ univ) := by
  apply roughJump_continuousOn_slab_internal
  have hCurv := Proofs.contDiffOn_curvature_torusLift S hsT (m := (⊤ : ℕ∞))
    (by simpa using hB.1) 0 1
  exact (Proofs.contDiffOn_covD_torusLift S.bracket hsT (m := (⊤ : ℕ∞))
    hB.1 (u := fun r y => curvature S (B r) y 0 1) (by simpa using hCurv) i).continuousOn

/-- Internal (#100; C7). Glue a zero incoming prefix to a continuous positive-time response. -/
theorem roughJump_zero_prefix_glue_internal {E : Type*} [TopologicalSpace E] [Zero E]
    {s m T : ℝ} {f : ℝ × Torus2 → E}
    (hf : ContinuousOn f (Icc m T ×ˢ univ)) (hz : ∀ z ∈ Icc s m ×ˢ (univ : Set Torus2),
      f z = 0) : ContinuousOn f (Icc s T ×ˢ univ) := by
  have h₀ : ContinuousOn f (Icc s m ×ˢ univ) :=
    (continuousOn_const (c := (0 : E))).congr hz
  apply (h₀.union_of_isClosed hf (isClosed_Icc.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ)).mono
  intro z hz'
  rcases le_total z.1 m with h | h
  · exact Or.inl ⟨⟨hz'.1.1, h⟩, hz'.2⟩
  · exact Or.inr ⟨⟨h, hz'.1.2⟩, hz'.2⟩

/-- Internal (#100; C7). The curl of a glued response splits into the scalar
forcing, the incoming curvature correction, the jump and the outgoing correction. -/
theorem roughJump_curl_split_internal (S : YMHSetting n 𝔤 V) {s T b : ℝ}
    (hsT : s < T) (hb : 0 < b) (ht : T + b ≤ s + 2)
    {Bm Bp : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    {qm qp Q : Kernel Conn} {pm pp : Kernel 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    (hpm : IsCovHeatKernel S.bracket (T - s) (fun r => Bm (s + r)) pm)
    (hpp : IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ t ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (t - T) x) (𝓝[>] 0) (𝓝 (Kp t x y)))
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ t ∈ Ioc T (s + 2), ∀ x,
      Q r y t x = ∫ w, (Kp t x w).comp (qm (r - s) y (T - s) w))
    {h : ℝ × Torus2 → Conn}
    (hh : ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)))
    {c d : ℝ} (hsc : s < c) (hdT : d < T)
    (hcut : ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0)
    (x : Torus2) {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hPp : ∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) :
    let u r y := ∫ v in s..r, ∫ z, qm (v - s) z (r - s) y (h (v, z))
    let v r y := ∫ w in s..T, ∫ z, Q w z r y (h (w, z))
    let W (i : Fin 2) (z : ℝ × Torus2) := (2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S Bm i z) (u z.1 z.2 i)
    let G (i : Fin 2) (r : ℝ) (y : Torus2) := (2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S Bp i (r, y)) (v r y i)
    covariantCurl S (Bp (T + b)) (v (T + b)) x =
      roughJump_scalarThroughJump_internal s T pm Pp
        (fun z => covariantCurl S (Bm z.1) (fun y => h (z.1, y)) z.2) +
      (∫ z, Pp z (covariantCurl S (Bp T) (u T) z - covariantCurl S (Bm T) (u T) z)) -
      roughJump_scalarThroughJump_internal s T pm Pp (W 1) -
      roughJump_scalarThroughJump_internal s T pm Pp (W 0) -
      (∫ r in T..(T + b), ∫ y, pp (r - T) y b x (G 1 r y)) -
      (∫ r in T..(T + b), ∫ y, pp (r - T) y b x (G 0 r y)) := by
  intro u v W G
  have hcut' (z : ℝ × Torus2) (hz : z.1 < c) : h z = 0 := hcut z (fun h => hz.not_ge h.1)
  obtain ⟨m, hsm, hm⟩ := exists_between (lt_min hsc hsT)
  have hmc := hm.trans_le (min_le_left c T)
  have hmT := hm.trans_le (min_le_right c T)
  have hB := hBm.mono (show Icc m T ⊆ Ioc s T from fun _ hz => ⟨hsm.trans_le hz.1, hz.2⟩)
  have hU := roughJump_incoming_response_cont_internal S hsT hsc hBm hInt hqm hh hcut'
  have huZero (r : ℝ) (hsr : s ≤ r) (hr : r < c) (y : Torus2) : u r y = 0 := by
    calc
      _ = ∫ _ in s..r, (0 : Conn) := intervalIntegral.integral_congr_Ioo_of_le hsr (fun w hw => by
        simp [hcut' (w, _) (hw.2.trans hr)])
      _ = 0 := intervalIntegral.integral_zero
  have hW (i : Fin 2) : ContinuousOn (W i) (Icc s T ×ˢ univ) := by
    refine roughJump_zero_prefix_glue_internal ?_ (fun z (hz : z ∈ Icc s m ×ˢ univ) => ?_)
    · let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
      exact ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (roughJump_curvatureDerivative_cont_internal S hmT hB i)).clm_apply
        (P.continuous.comp_continuousOn
          (hU.mono (prod_mono_left (Icc_subset_Icc_left hsm.le))))) |>.const_smul (2 : ℝ)
    · simp [W, huZero z.1 hz.1.1 (hz.1.2.trans_lt hmc) z.2]
  let F (z : ℝ × Torus2) := covariantCurl S (Bm z.1) (fun y => h (z.1, y)) z.2
  have hF : ContinuousOn F (Icc s T ×ˢ univ) := by
    refine roughJump_zero_prefix_glue_internal ?_ (fun z (hz : z ∈ Icc s m ×ˢ univ) => ?_)
    · have hPart (j : Fin 2) :
          ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2) j) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hh
      have hF' (i j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket hmT (m := (⊤ : ℕ∞))
        hB.1 (u := fun r y => h (r, y) j) ((hPart j).of_le (by simp)).contDiffOn i
      exact roughJump_continuousOn_slab_internal ((hF' 0 1).sub (hF' 1 0)).continuousOn
    · have hz' : (fun y => h (z.1, y)) = 0 := funext fun y => hcut' (z.1, y) (hz.1.2.trans_lt hmc)
      change covariantCurl S (Bm z.1) (fun y => h (z.1, y)) z.2 = 0
      rw [hz']
      simp [covariantCurl, covD, torusPartial]
  have hIn := fun z => covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq_of_Ioc S
    hBm hqm hpm hh hsc hcut' ⟨hsT, le_rfl⟩ z
  have ht' : T + b ∈ Ioc T (s + 2) := ⟨by linarith, ht⟩
  have hPp' (y : Torus2) : Tendsto (fun r => pp r y (T + b - T) x) (𝓝[>] 0) (𝓝 (Pp y)) := by
    simpa only [add_sub_cancel_left] using hPp y
  have hOut := covariantCurl_duhamel_jumpKernel_eq S hBm hBp hqm hqp hKp hQ hpp
    hh hsc hdT hcut ht' x hPp'
  let I (f : ℝ × Torus2 → 𝔤) z := ∫ r in s..T, ∫ y, pm (r - s) y (T - s) z (f (r, y))
  let J z := S.bracket (Bp T z 0 - Bm T z 0) (u T z 1) -
    S.bracket (Bp T z 1 - Bm T z 1) (u T z 0)
  have hIn' (z : Torus2) : covariantCurl S (Bm T) (u T) z = I F z - I (W 1) z - I (W 0) z :=
    hIn z
  have hJump (z : Torus2) : covariantCurl S (Bp T) (u T) z - covariantCurl S (Bm T) (u T) z =
      J z := covariantCurl_sub_covariantCurl_eq S (Bm T) (Bp T) (u T) z
  have hAdd (z : Torus2) :
      covariantCurl S (Bp T) (u T) z = I F z + J z - I (W 1) z - I (W 0) z := by
    rw [(sub_eq_iff_eq_add).mp (hJump z), hIn']
    abel
  have hB' : IsYMFlowOn S (Icc 0 (s + 2 - T)) (fun r => Bp (T + r)) :=
    (hBp.comp_const_add T).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hPc := (continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice S.bracket
    S.inner_bracket_left hpp hb (by linarith) (hB'.1.mono
      (prod_mono_left (Icc_subset_Icc_right (by linarith)))) hPp).1
  have hIntW (i : Fin 2) : Integrable (fun z => Pp z (I (W i) z)) :=
    (hPc.clm_apply (roughJump_scalar_endpoint_cont_internal S hsT hBm hpm (hW i)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIntF : Integrable (fun z => Pp z (I F z)) :=
    (hPc.clm_apply (roughJump_scalar_endpoint_cont_internal S hsT hBm hpm hF))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hUc := hU.comp_continuous ((continuous_const (y := T)).prodMk continuous_id)
    (fun z => ⟨⟨hsT.le, le_rfl⟩, mem_univ z⟩)
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hTmem : T ∈ Icc T (s + 2) := ⟨le_rfl, ht'.1.le.trans ht⟩
  have hΔ := (continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBp.1 hTmem).continuous).sub
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hBm.1 (show T ∈ Ioc s T from ⟨hsT, le_rfl⟩)).continuous)
  have hJc : Continuous J :=
    ((S.bracket.toContinuousBilinearMap.continuous.comp ((P 0).continuous.comp hΔ)).clm_apply
      ((P 1).continuous.comp hUc)).sub
    ((S.bracket.toContinuousBilinearMap.continuous.comp ((P 1).continuous.comp hΔ)).clm_apply
      ((P 0).continuous.comp hUc))
  have hIntJ := (hPc.clm_apply hJc).integrable_of_hasCompactSupport
    (μ := volume) (.of_compactSpace _)
  change covariantCurl S (Bp (T + b)) (v (T + b)) x = _
  have hOut' : covariantCurl S (Bp (T + b)) (v (T + b)) x =
      (∫ z, Pp z (covariantCurl S (Bp T) (u T) z)) -
        (∫ r in T..(T + b), ∫ y, pp (r - T) y b x (G 1 r y)) -
        (∫ r in T..(T + b), ∫ y, pp (r - T) y b x (G 0 r y)) := by
    simpa only [add_sub_cancel_left, G, u, v, roughJump_curvatureDerivative_internal] using hOut
  rw [hOut']
  change (∫ z, Pp z (covariantCurl S (Bp T) (u T) z)) - _ - _ = _
  have hLinearity : (∫ z, Pp z (covariantCurl S (Bp T) (u T) z)) =
      (∫ z, Pp z (I F z)) + (∫ z, Pp z (J z)) -
        (∫ z, Pp z (I (W 1) z)) - (∫ z, Pp z (I (W 0) z)) := by
    calc
      _ = ∫ z, (Pp z (I F z) + Pp z (J z) - Pp z (I (W 1) z) - Pp z (I (W 0) z)) := by
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [hAdd z, map_sub, map_sub, map_add]
      _ = _ := by
        have h₀ := integral_sub ((hIntF.add hIntJ).sub (hIntW 1)) (hIntW 0)
        have h₁ := integral_sub (hIntF.add hIntJ) (hIntW 1)
        have h₂ := integral_add hIntF hIntJ
        simp only [Pi.add_apply, Pi.sub_apply] at h₀ h₁ h₂
        rw [h₀, h₁, h₂]
  rw [hLinearity]
  simp_rw [hJump]
  rfl

/-- Internal (#100; C7). The difference from the transported smooth curvature
derivative is a zeroth-order bracket and the derivative of the curvature correction. -/
theorem roughJump_curvatureDerivative_split_internal (S : YMHSetting n 𝔤 V)
    {B A U : Torus2 → Conn} {g : Torus2 → S.G}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hU : ContDiff ℝ 2 (U ∘ torusProj))
    (hGauge : IsSmoothGaugeActionConn S g⁻¹ B (A + U)) (i : Fin 2) (x : Torus2) :
    let F y := curvature S A y 0 1
    let Q y := covariantCurl S A U y + S.bracket (U y 0) (U y 1)
    covD S.bracket B i (fun y => curvature S B y 0 1) x -
        S.matrixAdjointOperator (g x) (covD S.bracket A i F x) =
      S.matrixAdjointOperator (g x) (S.bracket (U x i) (F x)) +
        covD S.bracket B i (fun y => S.matrixAdjointOperator (g y) (Q y)) x := by
  intro F Q
  have hg : IsSmoothGauge S g := by simpa using S.isSmoothGauge_inv hGauge.1
  have hInv : A + U = S.matrixGaugeActionConn g⁻¹ B := by
    funext y
    refine PiLp.ext fun j => S.ι_injective ?_
    exact (hGauge.2 y j).trans
      (S.isSmoothGaugeActionConn_matrixGaugeActionConn _ hGauge.1 B |>.2 y j).symm
  have hB : S.matrixGaugeActionConn g (A + U) = B := by
    rw [hInv]
    simpa using S.matrixGaugeActionConn_inv hGauge.1 B
  have hAU : ContDiff ℝ 2 ((A + U) ∘ torusProj) := hA.add hU
  have hFn : Differentiable ℝ (F ∘ torusProj) :=
    (contDiff_curvature S (m := 1) (by simpa only [one_add_one_eq_two] using hA) 0 1)
      |>.differentiable (by norm_num)
  let F' y := curvature S (A + U) y 0 1
  have hFn' : Differentiable ℝ (F' ∘ torusProj) :=
    (contDiff_curvature S (m := 1) (by simpa only [one_add_one_eq_two] using hAU) 0 1)
      |>.differentiable (by norm_num)
  have hExp (y : Torus2) : F' y = F y + Q y := by
    let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have h₁ (j : Fin 2) : Differentiable ℝ (fun w => A (torusProj w) j) :=
      (p j).differentiable.comp (hA.differentiable (by norm_num))
    have h₂ (j : Fin 2) : Differentiable ℝ (fun w => U (torusProj w) j) :=
      (p j).differentiable.comp (hU.differentiable (by norm_num))
    dsimp only [F', F, Q]
    rw [curvature_zero_one_add_covariantCurl S h₁ h₂, add_assoc]
  have hQn : Differentiable ℝ (Q ∘ torusProj) := by
    have hEq : Q ∘ torusProj = F' ∘ torusProj - F ∘ torusProj := by
      funext w
      change Q (torusProj w) = F' (torusProj w) - F (torusProj w)
      rw [hExp]
      abel
    rw [hEq]
    exact hFn'.sub hFn
  have hCov : (fun y => curvature S B y 0 1) =
      fun y => S.matrixAdjointOperator (g y) (F y) + S.matrixAdjointOperator (g y) (Q y) := by
    funext y
    rw [← hB, S.curvature_matrixGaugeActionConn g hg (A + U)
      (hAU.differentiable (by norm_num))]
    change S.matrixAdjointOperator (g y) (F' y) = _
    rw [hExp, map_add]
  have hAdj := S.differentiable_matrixAdjointOperator_comp g hg
  have hD := S.covD_matrixGaugeActionConn g hg (A + U) hFn i x
  rw [hB, covD_add_connection, map_add] at hD
  rw [hCov, Proofs.covD_add_of_differentiable S.bracket B
    (u := fun y => S.matrixAdjointOperator (g y) (F y))
    (v := fun y => S.matrixAdjointOperator (g y) (Q y))
    (hAdj.clm_apply hFn) (hAdj.clm_apply hQn), hD]
  abel

/-- Internal (#100; C7). The indexed incoming correction remaining after the
transported smooth derivative is removed from the glued scalar integral. -/
@[expose] def roughJump_roughBracketSquare_internal (S : YMHSetting n 𝔤 V)
    (ϰ a γ₀ Krough : ℝ) : Prop :=
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  0 < ϰ → κ < 1 / 8 → 0 < a → 4 * a + α / 4 < (1 - κ) / 2 → 0 < Krough →
  ∀ᶠ C₀ : ℝ in atTop,
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
      ∀ (T b s : ℝ) (z : Split 𝔤 V) (L : ℕ) (d : Prepared S)
        (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → b ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δcap (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      IsLAdmissible S ϰ a ε δcap γ₀ L z →
      IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      IsYMFlowOn S (Icc T (s + 2)) Bp →
      ∀ (pm pp : Kernel 𝔤),
      IsCovHeatKernel S.bracket (T - s) (fun r => d.B (s + r)) pm →
      IsCovHeatKernel S.bracket (s + 2 - T) (fun r => Bp (T + r)) pp →
      ∀ (x : Torus2) (Pp : Torus2 → 𝔤 →L[ℝ] 𝔤),
      (∀ y, Tendsto (fun r => pp r y b x) (𝓝[>] 0) (𝓝 (Pp y))) →
      ∀ h : ℝ × Torus2 → Conn,
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c e : ℝ, s < c → e < T → (∀ z : ℝ × Torus2, z.1 ∉ Icc c e → h z = 0) →
      ∀ i : Fin 2,
      let u r y := ∫ v in s..r, ∫ w, d.q v w r y (h (v, w))
      let W (q : ℝ × Torus2) := (2 : ℝ) • S.bracket
        (roughJump_curvatureDerivative_internal S d.B i q) (u q.1 q.2 i)
      let F (q : ℝ × Torus2) := S.matrixAdjointOperator (d.g q.1 q.2)
        (roughJump_curvatureDerivative_internal S d.Bplus i q)
      ‖roughJump_scalarThroughJump_internal s T pm Pp W -
        roughJump_incomingBracket_internal S s T pm Pp u i F‖ ^ 2 ≤
        C * (T ^ (-2 * α + 1 / 4) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) *
          ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a))) *
          (∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The test energy over the open slab is the iterated integral. -/
private theorem roughJump_test_energy_integral_internal {s T : ℝ} (hsT : s ≤ T)
    {h : ℝ × Torus2 → Conn} (hh : Continuous h) :
    (∫ z in Prod.fst ⁻¹' Ioo s T, ‖h z‖ ^ 2) =
      ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2 := by
  have hμ : (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioo s T) =
      volume.restrict (Prod.fst ⁻¹' Ioc s T) := by
    apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Torus2))).preimage_ae_eq Ioo_ae_eq_Ioc
  rw [hμ, ← prod_univ, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    intervalIntegral.integral_of_le hsT]
  apply integral_prod
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ((hh.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)

/-- Internal (#100; C7). A pointwise bound on the curls of all incoming test
responses gives the Hilbert–Schmidt integral bound at that terminal point. -/
theorem roughJump_glued_square_of_test_internal (S : YMHSetting n 𝔤 V) {s T t M : ℝ}
    (hsT : s ≤ T) (hM : 0 ≤ M)
    {Bm Bp : ℝ → Torus2 → Conn} (hBm : IsYMFlowOn S (Ioc s T) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ y : Torus2, ‖curvature S (Bm r) y 0 1‖) volume s T)
    (hBp : IsYMFlowOn S (Icc T (s + 2)) Bp)
    {qm qp Q : Kernel Conn}
    (hqm : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => Bm (s + r)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => Bp (T + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → Conn →L[ℝ] Conn}
    (hKp : ∀ b ∈ Ioc T (s + 2), ∀ x y,
      Tendsto (fun r => qp r y (b - T) x) (𝓝[>] 0) (𝓝 (Kp b x y)))
    (hQ : ∀ r ∈ Ioo s T, ∀ y, ∀ b ∈ Ioc T (s + 2), ∀ x,
      Q r y b x = ∫ w, (Kp b x w).comp (qm (r - s) y (T - s) w))
    (ht : t ∈ Ioc T (s + 2)) (x : Torus2)
    (hTest : ∀ h : ℝ × Torus2 → Conn,
      ContDiff ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)) →
      ∀ c e : ℝ, s < c → e < T → (∀ z : ℝ × Torus2, z.1 ∉ Icc c e → h z = 0) →
      ‖covariantCurl S (Bp t) (fun x' => ∫ r in s..T, ∫ y, Q r y t x' (h (r, y))) x‖ ^ 2 ≤
        M * ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2) :
    (∫ z in Prod.fst ⁻¹' Ioo s T, ∑ i,
      ‖covariantCurl S (Bp t) (fun x' => Q z.1 z.2 t x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
      Module.finrank ℝ 𝔤 * M := by
  obtain ⟨K, hK⟩ := exists_curlDivKernel_jumpKernel S hBp hqm hqp hKp hQ ht (Bp t) x
  obtain ⟨D, hD, hnorm⟩ := exists_norm_curlDivKernel_jump_le_uniform
    S hBm hInt hBp hqm hqp hKp hQ ht
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) (0 : Fin 2)
  let Ku r y := P.comp (K r y)
  have hC : ContinuousOn (fun z : ℝ × Torus2 => Ku z.1 z.2) (Prod.fst ⁻¹' Ioo s T) := by
    rw [← prod_univ]
    exact continuousOn_const.clm_comp (roughJump_continuousOn_slab_internal
      (contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht x hK).continuousOn)
  have hKu (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) : ‖Ku r y‖ ≤ ‖P‖ * D :=
    (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hnorm x hK r hr y) (norm_nonneg _))
  have hEq : (∫ z in Prod.fst ⁻¹' Ioo s T, ∑ i,
      ‖Ku z.1 z.2 (stdOrthonormalBasis ℝ Conn i)‖ ^ 2) =
      ∫ z in Prod.fst ⁻¹' Ioo s T, ∑ i, ‖covariantCurl S (Bp t)
        (fun x' => Q z.1 z.2 t x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2 := by
    apply setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst)
    intro z hz
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v : 𝔤 => ‖v‖ ^ 2) (hK z.1 hz z.2 (stdOrthonormalBasis ℝ Conn i)).1
  rw [← hEq]
  apply roughJump_kernel_square_of_test_internal hM hC hKu
  intro h hh c e hsc heT hcut
  change ‖∫ z in Prod.fst ⁻¹' Ioo s T, K z.1 z.2 (h z) 0‖ ^ 2 ≤ _
  rw [(integral_curlDivKernel_jump_eq_covariantCurl_duhamel
    S hBp hqm hqp hKp hQ ht x hK hh hsc heT hcut).2.1,
    roughJump_test_energy_integral_internal hsT
      (((IsOpenQuotientMap.id (X := ℝ)).prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.1
        hh.continuous)]
  exact hTest h hh c e hsc heT hcut

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; C7). The square of an eight-term sum costs at most eight
times the sum of the squares. -/
private theorem roughJump_sum_eight_sq_internal (f : Fin 8 → 𝔤) :
    ‖∑ i, f i‖ ^ 2 ≤ 8 * ∑ i, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖))

/-- Internal (#100; C7). The energy density controls each derivative of curvature. -/
private theorem roughJump_norm_curvatureDerivative_le_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (i : Fin 2) (z : ℝ × Torus2) :
    ‖roughJump_curvatureDerivative_internal S B i z‖ ≤ ‖covDivCurvature S (B z.1) z.2‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_covDivCurvature_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Internal (#100; C7). Continuity of the norm of the divergence on a closed smooth slab. -/
private theorem roughJump_dissipation_cont_internal (S : YMHSetting n 𝔤 V) {u v : ℝ}
    (huv : u < v) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc u v) B) :
    ContinuousOn (fun z : ℝ × Torus2 => ‖covDivCurvature S (B z.1) z.2‖)
      (Icc u v ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hval := continuous_subtype_val
    (p := (· ∈ Icc u v ×ˢ (univ : Set Torus2) : ℝ × Torus2 → Prop))
  have h := (hB.continuous_energy_densities S huv).2.comp
    (((continuous_fst.comp hval).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp hval))
  change Continuous (fun z : {z : ℝ × Torus2 // z ∈ Icc u v ×ˢ univ} =>
    ‖covDivCurvature S (B z.1.1) z.1.2‖)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- Internal (#100; C7). The adjoint transform of the smooth derivative is
continuous in the interior of the incoming slab. -/
private theorem roughJump_transported_derivative_cont_internal (S : YMHSetting n 𝔤 V)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B) {g : ℝ → Torus2 → S.G}
    (hg : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (i : Fin 2) :
    ContinuousOn (fun z : ℝ × Torus2 => S.matrixAdjointOperator (g z.1 z.2)
      (roughJump_curvatureDerivative_internal S B i z)) (Ioo s T ×ˢ univ) := by
  have hBM := (roughJump_curvatureDerivative_cont_internal S (hs.trans_lt hsT) hB i).mono
    (prod_mono_left (show Ioo s T ⊆ Icc 0 T from fun _ h => ⟨hs.trans h.1.le, h.2.le⟩))
  apply ContinuousOn.clm_apply _ hBM
  have hM := (roughJump_continuousOn_slab_internal
    (f := fun z => gaugeMatrix S (g z.1) z.2) hg.continuousOn).mono
    (prod_mono_left (show Ioo s T ⊆ Ioc 0 T from fun _ h => ⟨hs.trans_lt h.1, h.2.le⟩))
  obtain ⟨C, _, hC⟩ := S.exists_lipschitz_matrixAdjointOperator
  rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
  apply continuous_iff_continuousAt.2
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => hC (g y.1.1 y.1.2) (g x.1.1 x.1.2)) ?_)
  let A (y : {z : ℝ × Torus2 // z ∈ Ioo s T ×ˢ univ}) :=
    gaugeMatrix S (g y.1.1) y.1.2
  have hcont : Continuous (fun y => C * ‖A y - A x‖) :=
    continuous_const.mul ((show Continuous A from hM).sub continuous_const).norm
  simpa [A, gaugeMatrix, YMHSetting.matrixOf] using hcont.tendsto x

/-- Internal (#100; C7). Continuous bounded profiles give integrable
heat-weighted spatial slices at every terminal point. -/
private theorem roughJump_heatEnergy_intervalIntegrable_internal {u v t : ℝ}
    (huv : u ≤ v) (hvt : v ≤ t) (x : Torus2) {D : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc u v ×ˢ univ)) :
    IntervalIntegrable
      (fun r => ∫ y, torusHeatKernel (t - r) (x - y) * D (r, y) ^ 2) volume u v := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hD
  have hC₀ := (norm_nonneg (D (u, 0))).trans (hC _ ⟨⟨le_rfl, huv⟩, mem_univ _⟩)
  obtain ⟨hk, hi⟩ := roughJump_heat_majorant_internal (a := u) hvt x
  have hD' := hD.mono (prod_mono_left Ioo_subset_Icc_self)
  have hμ : (volume.restrict (Ioo u v)).prod (volume : Measure Torus2) =
      volume.restrict (Ioo u v ×ˢ (univ : Set Torus2)) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hF : Integrable (fun z : ℝ × Torus2 =>
      torusHeatKernel (t - z.1) (x - z.2) * D z ^ 2)
      ((volume.restrict (Ioo u v)).prod (volume : Measure Torus2)) := by
    apply (hi.mul_const (C ^ 2)).mono'
    · rw [hμ]
      exact (hk.mul (hD'.pow 2)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · rw [hμ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      have hp := (torusHeatKernel_pos (sub_pos.mpr (hz.1.2.trans_le hvt)) (x - z.2)).le
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hp
      rw [← sq_abs (D z)]
      exact pow_le_pow_left₀ (abs_nonneg (D z))
        (hC z (prod_mono_left Ioo_subset_Icc_self hz)) 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
  exact hF.integral_prod_left

/-- Internal (#100; C7). Monotonicity of heat energy for nonnegative profiles. -/
private theorem roughJump_heatEnergy_mono_internal {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t)
    (x : Torus2) {D E : ℝ × Torus2 → ℝ}
    (hD : ContinuousOn D (Icc u v ×ˢ univ)) (hE : ContinuousOn E (Icc u v ×ˢ univ))
    (h : ∀ z, 0 ≤ D z ∧ D z ≤ E z) :
    roughJump_heatEnergy_internal u v t x D ≤ roughJump_heatEnergy_internal u v t x E := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo huv
    (roughJump_heatEnergy_intervalIntegrable_internal huv hvt x hD)
    (roughJump_heatEnergy_intervalIntegrable_internal huv hvt x hE)
  intro r hr
  have hc := (continuous_torusHeatKernel (sub_pos.mpr (hr.2.trans_le hvt))).comp
    (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
  have hCont (F : ℝ × Torus2 → ℝ) (hF : ContinuousOn F (Icc u v ×ˢ univ)) :
      Continuous (fun y => F (r, y)) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨Ioo_subset_Icc_self hr, mem_univ y⟩)
  apply integral_mono ((hc.mul ((hCont D hD).pow 2)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hc.mul ((hCont E hE).pow 2)).integrable_of_hasCompactSupport
    (.of_compactSpace _))
  intro y
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h (r, y)).1 (h (r, y)).2 2)
    (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_le hvt)) _).le

/-- Internal (#100; C7). A smooth scalar kernel has a right source trace at positive lag. -/
private theorem roughJump_scalar_source_trace_internal (S : YMHSetting n 𝔤 V) {b : ℝ}
    (hb : 0 < b) (hb₂ : b ≤ 2) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 b) B) {p : Kernel 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 B p) :
    ∃ K : Torus2 → Torus2 → 𝔤 →L[ℝ] 𝔤, ∀ x y,
      Tendsto (fun r => p r y b x) (𝓝[>] 0) (𝓝 (K y x)) := by
  obtain ⟨K, hK, hEq, _⟩ := exists_covHeatKernel_closed_source_joint S.bracket
    S.inner_bracket_left (half_pos hb) (half_lt_self hb) hb₂ hB.1 hp
  refine ⟨K 0, fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := torusProj_surjective x
  obtain ⟨y', rfl⟩ := torusProj_surjective y
  have hC : ContinuousOn (fun r => K r (torusProj y') (torusProj x')) (Icc 0 (b / 2)) :=
    hK.continuousOn.comp (continuous_id.prodMk
      (continuous_const (y := (y', x')))).continuousOn (fun _ hr => ⟨hr, trivial⟩)
  have hlim := hC 0 ⟨le_rfl, (half_pos hb).le⟩
  rw [ContinuousWithinAt] at hlim
  refine (hlim.mono_left ((nhdsWithin_mono _ Ioc_subset_Icc_self).trans_eq'
    (nhdsWithin_Ioc_eq_nhdsGT (half_pos hb)))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with r hr
  exact hEq r hr _ _

/-- Internal (#100; C7). The incoming rough bracket is the remaining estimate
in the deterministic glued curl-square bound. -/
theorem roughJump_gluedCurlSquare_of_roughBracketSquare_internal (S : YMHSetting n 𝔤 V)
    {ϰ a γ₀ Krough : ℝ} (hRough : roughJump_roughBracketSquare_internal S ϰ a γ₀ Krough) :
    roughJump_gluedCurlSquare_internal S ϰ a γ₀ Krough := by
  intro hϰ hκ ha hGap hK
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  let N := ‖S.bracket.toContinuousBilinearMap‖
  have hκ₀ : 0 < κ := pow_pos hϰ _
  have hκ₁ : κ < 1 := hκ.trans (by norm_num)
  have hα : 0 < α := pow_pos hϰ _
  obtain ⟨Cfor, hCfor, hFor⟩ := roughJump_forcing_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cjmp, hCjmp, hJmp⟩ :=
    roughJump_jump_row_internal (n := n) (𝔤 := 𝔤) (V := V) hκ₀ hκ₁
  obtain ⟨Cin, hCin, hIn⟩ :=
    roughJump_incoming_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨Cout, hCout, hOut⟩ :=
    roughJump_outgoing_dissipation_row_internal (n := n) (𝔤 := 𝔤) (V := V)
  filter_upwards [hRough hϰ hκ ha hGap hK, eventually_ge_atTop (5 * N)] with C₀ hR hC₀
  obtain ⟨εR, hεR, CR, hCR, hR⟩ := hR
  obtain ⟨εP, hεP, hL⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S
      (show 0 ≤ C₀ from (by positivity : 0 ≤ 5 * N).trans hC₀) hϰ hα
  let C := Cfor + Cjmp * N ^ 2 + 2 * Cin * N ^ 2 + 2 * Cout * N ^ 2 + 2 * CR
  have hC : 0 < C := by dsimp [C]; positivity
  let D := max 1 (Module.finrank ℝ 𝔤 : ℝ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let m := (volume : Measure Torus2).real univ
  let m' := max 1 m
  have hm' : 0 < m' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min εR (min εP (1 / 2)), lt_min hεR (lt_min hεP (by norm_num)),
    8 * D * C * m', by positivity, ?_⟩
  intro ε hε δcap hδ T b s z L Ln d A Hn Bext Bp hT hb hs hcap hcap'
    hAd hPrep hW hBp qp hqp Kp hKp Q₀ drop jump
  have hsT : s < T := hs.2.trans_lt (half_lt_self hT.1)
  have hTb : T < T + b := by linarith [hb.1]
  have ht : T + b ≤ s + 2 := by linarith [hT.2, hb.2, hs.1]
  have ht' : T + b ∈ Ioc T (s + 2) := ⟨hTb, ht⟩
  have H : s + 2 - T ≤ 2 := by linarith [hsT.le]
  have hbH : b ≤ s + 2 - T := by linarith
  let B := fun r => Bp (-T + r)
  have hBadd : (fun r => B (T + r)) = Bp := by
    funext r
    simp only [B, ← add_assoc, neg_add_cancel, zero_add]
  have hBend := congrFun hBadd b
  have hBstart : B T = A := by simpa only [B, neg_add_cancel] using hBp.2
  have hB₂ : IsYMFlowOn S (Icc T (T + 2)) B :=
    (hBp.1.comp_const_add (-T)).mono fun r hr =>
      show 0 ≤ -T + r by linarith [(show r ∈ Icc T (T + 2) from hr).1]
  have hB : IsYMFlowOn S (Icc T (s + 2)) B := hB₂.mono (Icc_subset_Icc_right (by linarith))
  have hqp' : IsCovHeatKernelCurv S S.bracket (s + 2 - T) (fun r => B (T + r)) qp := by
    rw [hBadd]
    exact hqp
  have hPr := hPrep.1
  unfold IsPrepared at hPr
  rw [Real.coe_toNNReal _ hT.1.le] at hPr
  obtain ⟨_, _, _, _, hBs, _, _, _, hInit, _, _, _, _, _, _, hqm, _⟩ := hPr
  have hBm : IsYMFlowOn S (Ioc 0 T) d.B := hInit.1.2.1
  have hBm' : IsYMFlowOn S (Ioc s T) d.B :=
    hBm.mono fun _ hr => ⟨hs.1.trans_lt hr.1, hr.2⟩
  have hLoss : lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-α)) := by
    simpa only [Real.coe_toNNReal _ hT.1.le] using hPrep.2.2.2
  have hεR' : ε ∈ Ioc 0 εR := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεP' := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεhalf := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCapP : b ≤ (min (min (timeScale1 S ε δcap (rOf ϰ) γ₀ A Hn)
      (timeScale2 S ε A)) (ENNReal.ofReal ((Ln : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hcap'
  have hLoss' : lossFactor S C₀ ϰ b (fun r => B (T + r)) ≤ ENNReal.ofReal (b ^ (-α)) := by
    rw [hBadd]
    exact hL hBp hε.1 hεP' hεhalf hb.1 hCapP
  obtain ⟨hInt, _⟩ := roughJump_response_growth_internal S hs.1 hsT hBm hC₀ hLoss
  let qm' : Kernel Conn := fun r y t x => d.q (s + r) y (s + t) x
  have hqm' : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) qm' :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs.1 hqm
  have hBshift : IsYMFlowOn S (Ioc 0 (T - s)) (fun r => d.B (s + r)) :=
    (hBm'.comp_const_add s).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨pm, hpm⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S hBshift).1
  obtain ⟨pp, hpp₂⟩ := (exists_isCovHeatKernel_bracket_and_unique_on S
    (hBp.1.mono (show Ioc (0 : ℝ) 2 ⊆ Ici 0 from fun _ hr => hr.1.le))).1
  have hpp₂' : IsCovHeatKernel S.bracket 2 (fun r => B (T + r)) pp := by
    rw [hBadd]
    exact hpp₂
  have hpp : IsCovHeatKernel S.bracket (s + 2 - T) (fun r => B (T + r)) pp :=
    IsFundamentalSolOn.mono_horizon H hpp₂'
  have hBb : IsYMFlowOn S (Icc 0 b) Bp := hBp.1.mono Icc_subset_Ici_self
  obtain ⟨Pp, hPp⟩ := roughJump_scalar_source_trace_internal S hb.1 (hbH.trans H) hBb hpp₂
  let Q : Kernel Conn := fun r y t x => ∫ w, (Kp t x w).comp (d.q r y T w)
  have hQ (r : ℝ) (_hr : r ∈ Ioo s T) (y : Torus2)
      (t : ℝ) (_ht : t ∈ Ioc T (s + 2)) (x : Torus2) :
      Q r y t x = ∫ w, (Kp t x w).comp (qm' (r - s) y (T - s) w) := by
    simp only [Q, qm', add_sub_cancel]
  let F (i : Fin 2) (q : ℝ × Torus2) := S.matrixAdjointOperator (d.g q.1 q.2)
    (roughJump_curvatureDerivative_internal S d.Bplus i q)
  let Dm (q : ℝ × Torus2) := ‖covDivCurvature S (d.Bplus q.1) q.2‖
  let Dp (q : ℝ × Torus2) := ‖covDivCurvature S (B q.1) q.2‖
  have hBs' : IsYMFlowOn S (Icc 0 T) d.Bplus := hBs.1.mono Icc_subset_Ici_self
  have hg := hW.choose_spec.choose_spec.1.2.2.2.1
  have hF (i : Fin 2) : ContinuousOn (F i) (Ioo s T ×ˢ univ) :=
    roughJump_transported_derivative_cont_internal S hs.1 hsT hBs' hg i
  have hDm₀ := roughJump_dissipation_cont_internal S hT.1 hBs'
  have hDm : ContinuousOn Dm (Icc s T ×ˢ univ) :=
    hDm₀.mono (prod_mono_left (Icc_subset_Icc_left hs.1))
  have hBTb := hB.mono (Icc_subset_Icc_right ht)
  have hDp : ContinuousOn Dp (Icc T (T + b) ×ˢ univ) :=
    roughJump_dissipation_cont_internal S hTb hBTb
  have hFd (i : Fin 2) (q : ℝ × Torus2) : ‖F i q‖ ≤ Dm q := by
    change ‖S.matrixAdjointOperator (d.g q.1 q.2)
      (roughJump_curvatureDerivative_internal S d.Bplus i q)‖ ≤ Dm q
    rw [S.norm_matrixAdjointOperator_apply]
    exact roughJump_norm_curvatureDerivative_le_internal S d.Bplus i q
  let w₀ := b⁻¹
  let w₁ := T ^ (-2 * α + 4 / 3) * b ^ (-1 / 3 : ℝ)
  let w₂ := T ^ (-2 * α + 1 / 2) * b ^ (-2 * α + 1 / 2)
  let w₃ := T ^ (-2 * α + 1 - κ) * b ^ (-1 + κ) * jump ^ 2
  let w₄ := T ^ (-2 * α + 1 / 4) * b ^ (-3 / 8 - 2 * κ) * (T + b) ^ (1 / 8 : ℝ) *
    ((L : ℝ) ^ (2 * a) * T ^ (-α) + (L : ℝ) ^ (4 * a))
  let Em x := roughJump_heatEnergy_internal s T (T + b) x Dm
  let Ep x := roughJump_heatEnergy_internal T (T + b) (T + b) x Dp
  let M x := w₀ + w₁ * Em x + w₂ * Ep x + w₃ + w₄
  have hw₀ : 0 ≤ w₀ := inv_nonneg.mpr hb.1.le
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; positivity [hT.1, hb.1]
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity [hT.1, hb.1]
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; positivity [hT.1, hb.1]
  have hw₄ : 0 ≤ w₄ := by dsimp [w₄]; positivity [hT.1, hb.1]
  have hEm x : 0 ≤ Em x := roughJump_heatEnergy_nonneg_internal hsT.le hTb.le x Dm
  have hEp x : 0 ≤ Ep x := roughJump_heatEnergy_nonneg_internal hTb.le le_rfl x Dp
  have hM x : 0 ≤ M x := by dsimp only [M]; positivity [hEm x, hEp x]
  have hPoint (x : Torus2) :
      (∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i,
        ‖covariantCurl S (Bp b)
          (fun x' => Q₀ ζ.1 ζ.2 x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤
        8 * D * C * M x := by
    rw [← hBend]
    change (∫ ζ in Prod.fst ⁻¹' Ioo s T, ∑ i, ‖covariantCurl S (B (T + b))
      (fun x' => Q ζ.1 ζ.2 (T + b) x' (stdOrthonormalBasis ℝ Conn i)) x‖ ^ 2) ≤ _
    refine (roughJump_glued_square_of_test_internal S hsT.le
      (show 0 ≤ 8 * C * M x by positivity [hM x]) hBm' hInt hB hqm' hqp' hKp hQ ht' x ?_).trans ?_
    swap
    · exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity [hM x] : 0 ≤ 8 * C * M x)).trans_eq (by ring)
    intro h hh c e hsc heT hcut
    have hhc := ((IsOpenQuotientMap.id (X := ℝ)).prodMap
      torusProj_isOpenQuotientMap).continuous_comp_iff.1 hh.continuous
    have hzero (q : ℝ × Torus2) (hq : q.1 < c) : h q = 0 := hcut q fun hq' => hq.not_ge hq'.1
    let u r y := ∫ v in s..r, ∫ w, d.q v w r y (h (v, w))
    let W (i : Fin 2) (q : ℝ × Torus2) := (2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S d.B i q) (u q.1 q.2 i)
    let J (i : Fin 2) := roughJump_incomingBracket_internal S s T pm (fun y => Pp y x) u i (F i)
    let R (i : Fin 2) := roughJump_scalarThroughJump_internal s T pm (fun y => Pp y x) (W i) - J i
    let f := roughJump_scalarThroughJump_internal s T pm (fun y => Pp y x)
      (fun q => covariantCurl S (d.B q.1) (fun y => h (q.1, y)) q.2)
    let j := ∫ y, Pp y x (covariantCurl S (B T) (u T) y - covariantCurl S (d.B T) (u T) y)
    let G (i : Fin 2) := ∫ r in T..(T + b), ∫ y, pp (r - T) y b x ((2 : ℝ) • S.bracket
      (roughJump_curvatureDerivative_internal S B i (r, y))
      ((∫ v in s..T, ∫ w, Q v w r y (h (v, w))) i))
    let E := ∫ r in s..T, ∫ y, ‖h (r, y)‖ ^ 2
    have hE : 0 ≤ E := intervalIntegral.integral_nonneg hsT.le fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    have hf : ‖f‖ ^ 2 ≤ Cfor * w₀ * E :=
      hFor S hsT hb.1 ht hBm' hB₂ hpm hpp₂' x (hPp x) hh hsc hzero
    have hj : ‖j‖ ^ 2 ≤ Cjmp * N ^ 2 * w₃ * E := by
      simpa only [j, u, qm', add_sub_cancel, w₃, jump, hBstart, N, E] using
        hJmp S hs.1 hsT hb.1 ht hBm hB hqm' hpp hC₀ hLoss x (hPp x) hhc.continuousOn
    have hJ (i : Fin 2) : ‖J i‖ ^ 2 ≤ Cin * N ^ 2 * w₁ * Em x * E :=
      (hIn S hs.1 hsT (hT.2.trans (by norm_num)) hb.1 ht hBm hB hqm hpm hpp hC₀ hLoss
        x (hPp x) hh hsc hzero i (hF i) hDm (hFd i)).2
    have hR' (i : Fin 2) : ‖R i‖ ^ 2 ≤ CR * w₄ * E :=
      hR ε hεR' δcap hδ T b s z L d Bext B hT hb hs hcap hAd hPrep hW hB
        pm pp hpm hpp x (fun y => Pp y x) (hPp x) h hh c e hsc heT hcut i
    obtain ⟨v, hv, hvEq⟩ := roughJump_outgoing_response_cont_internal
      S hBm' hB hqm' hqp' hKp hQ hh hsc heT hcut hsT (hTb.trans_le ht)
    have hG (i : Fin 2) : ‖G i‖ ^ 2 ≤ Cout * N ^ 2 * w₂ * Ep x * E := by
      have hv' := hv.mono (prod_mono_left (Icc_subset_Icc_right ht))
      have hLe := (hOut S hs.1 hsT hb.1 ht hBm hB hqm' hqp' hpp hKp hQ hC₀ hLoss hLoss'
        hhc.continuousOn x i hv' (fun r hr y => hvEq r ⟨hr.1, hr.2.le.trans ht⟩ y)).2
      have hcont := (roughJump_curvatureDerivative_cont_internal S hTb hBTb i).norm
      have hmono := roughJump_heatEnergy_mono_internal hTb.le le_rfl x hcont hDp (fun q =>
        ⟨norm_nonneg _, roughJump_norm_curvatureDerivative_le_internal S B i q⟩)
      refine le_trans ?_ (le_trans hLe ?_)
      · apply le_of_eq
        congr 2
        apply intervalIntegral.integral_congr_Ioo_of_le hTb.le
        intro r hr
        exact integral_congr_ae (ae_of_all _ fun y => by
          simp only [hvEq r ⟨hr.1, hr.2.le.trans ht⟩ y, roughJump_curvatureDerivative_internal])
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (by positivity [hw₂] : 0 ≤ Cout * N ^ 2 * w₂)) hE
    let g : Fin 8 → 𝔤 := ![f, j, -J 1, -R 1, -J 0, -R 0, -G 1, -G 0]
    have hsplit := roughJump_curl_split_internal S hsT hb.1 ht hBm' hB hInt hqm' hqp'
      hpm hpp hKp hQ hh hsc heT hcut x (hPp x)
    have hEq : covariantCurl S (B (T + b))
        (fun x' => ∫ r in s..T, ∫ y, Q r y (T + b) x' (h (r, y))) x = ∑ i, g i := by
      simp only [qm', add_sub_cancel] at hsplit
      rw [hsplit]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, g, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      change f + j - _ - _ - G 1 - G 0 = _
      dsimp only [R, W]
      abel
    rw [hEq]
    refine (roughJump_sum_eight_sq_internal g).trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, g, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, norm_neg]
    have hsum := add_le_add hf (add_le_add hj (add_le_add (hJ 1) (add_le_add (hR' 1)
      (add_le_add (hJ 0) (add_le_add (hR' 0) (add_le_add (hG 1) (hG 0)))))))
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    dsimp only [M]
    have hc₁ : 0 ≤ 2 * Cin * N ^ 2 := by positivity
    have hc₂ : 0 ≤ 2 * Cout * N ^ 2 := by positivity
    have hc₃ : 0 ≤ Cjmp * N ^ 2 := by positivity
    have hc₄ : 0 ≤ 2 * CR := by positivity
    have h₀ : Cfor ≤ C := by dsimp only [C]; linarith only [hc₁, hc₂, hc₃, hc₄]
    have h₁ : 2 * Cin * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₂, hc₃, hc₄]
    have h₂ : 2 * Cout * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₃, hc₄]
    have h₃ : Cjmp * N ^ 2 ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₂, hc₄]
    have h₄ : 2 * CR ≤ C := by dsimp only [C]; linarith only [hCfor, hc₁, hc₂, hc₃]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hw₀ hE),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg hw₁ (hEm x)) hE),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hw₂ (hEp x)) hE),
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hw₃ hE),
      mul_le_mul_of_nonneg_right h₄ (mul_nonneg hw₄ hE)]
  have hDmC : Continuous (fun q : Icc s T × Torus2 => Dm (q.1, q.2) ^ 2) :=
    (hDm.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun q => ⟨q.1.property, trivial⟩)).pow 2
  have hDpC : Continuous (fun q : Icc T (T + b) × Torus2 => Dp (q.1, q.2) ^ 2) :=
    (hDp.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun q => ⟨q.1.property, trivial⟩)).pow 2
  obtain ⟨hEment, hEmMass⟩ :=
    roughJump_integrable_and_integral_heat_dissipation_internal hsT.le hTb.le
      (d := fun r y => Dm (r, y) ^ 2) hDmC
      (fun _ _ => sq_nonneg _)
  obtain ⟨hEpent, hEpMass⟩ :=
    roughJump_integrable_and_integral_heat_dissipation_internal hTb.le le_rfl
      (d := fun r y => Dp (r, y) ^ 2) hDpC
      (fun _ _ => sq_nonneg _)
  have hMent : Integrable M := (((integrable_const w₀).add (hEment.const_mul w₁)).add
    (hEpent.const_mul w₂)).add (integrable_const w₃) |>.add (integrable_const w₄)
  have hMass : (∫ x, M x) =
      m * w₀ + w₁ * (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) +
        w₂ * (∫ r in T..(T + b), ∫ y, Dp (r, y) ^ 2) + m * w₃ + m * w₄ := by
    have h₀ := integrable_const (μ := (volume : Measure Torus2)) w₀
    have h₁ : Integrable (fun x => w₁ * Em x) := hEment.const_mul w₁
    have h₂ : Integrable (fun x => w₂ * Ep x) := hEpent.const_mul w₂
    have h₃ := integrable_const (μ := (volume : Measure Torus2)) w₃
    have h₄ := integrable_const (μ := (volume : Measure Torus2)) w₄
    have h₅ := integral_add (((h₀.add h₁).add h₂).add h₃) h₄
    have h₆ := integral_add ((h₀.add h₁).add h₂) h₃
    have h₇ := integral_add (h₀.add h₁) h₂
    have h₈ := integral_add h₀ h₁
    simp only [Pi.add_apply] at h₅ h₆ h₇ h₈
    dsimp only [M]
    rw [h₅, h₆, h₇, h₈]
    simp only [integral_const_mul, Em, Ep, roughJump_heatEnergy_internal, hEmMass, hEpMass,
      integral_const, smul_eq_mul, m]
  have hBpMass : (∫ r in T..(T + b), ∫ y, Dp (r, y) ^ 2) = drop Bp b := by
    simpa only [Dp, B, ← sub_eq_neg_add, drop, sub_self, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right (a := T) (b := T + b)
        (f := fun r => ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) T)
  have hBmMass : (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) ≤ drop d.Bplus T := by
    apply intervalIntegral.integral_mono_interval hs.1 hsT.le le_rfl
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    exact (continuousOn_integral_of_compact_support isCompact_univ (hDm₀.pow 2) (by simp))
      |>.intervalIntegrable_of_Icc hT.1.le
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hMent.const_mul (8 * D * C)) (ae_of_all _ hPoint)).trans ?_
  rw [integral_const_mul, hMass, hBpMass]
  rw [mul_assoc (8 * D * C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ m' * (w₀ + w₁ * drop d.Bplus T + w₂ * drop Bp b + w₃ + w₄)
  have hdrop₀ : 0 ≤ drop d.Bplus T := intervalIntegral.integral_nonneg hT.1.le
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hdrop₁ : 0 ≤ drop Bp b := intervalIntegral.integral_nonneg hb.1.le
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hMone : 1 ≤ m' := le_max_left _ _
  have hMle : m ≤ m' := le_max_right _ _
  have hEarlyMass : w₁ * (∫ r in s..T, ∫ y, Dm (r, y) ^ 2) ≤ m' * (w₁ * drop d.Bplus T) :=
    (mul_le_mul_of_nonneg_left hBmMass hw₁).trans
      (le_mul_of_one_le_left (mul_nonneg hw₁ hdrop₀) hMone)
  calc
    _ ≤ m' * w₀ + m' * (w₁ * drop d.Bplus T) + m' * (w₂ * drop Bp b) + m' * w₃ + m' * w₄ :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hMle hw₀) hEarlyMass)
        (le_mul_of_one_le_left (mul_nonneg hw₂ hdrop₁) hMone))
          (mul_le_mul_of_nonneg_right hMle hw₃)) (mul_le_mul_of_nonneg_right hMle hw₄)
    _ = _ := by ring

/-- Internal (#100; C7). Reduction of the forecast bound to the indexed
incoming rough correction on the deterministic scalar glue. -/
theorem roughJumpForecastSquare_of_roughBracketSquare_internal (S : YMHSetting n 𝔤 V)
    {ϰ a γ₀ Krough : ℝ} (hRough : roughJump_roughBracketSquare_internal S ϰ a γ₀ Krough) :
    roughJumpForecastSquare_internal S ϰ a γ₀ Krough :=
  roughJumpForecastSquare_of_gluedCurlSquare_internal S
    (roughJump_gluedCurlSquare_of_roughBracketSquare_internal S hRough)

/-- Internal (#100; C7). Applying a composed, spatially integrated kernel to
a spatial test commutes with the outgoing and incoming spatial integrals. -/
private theorem roughJump_glued_spatial_integral_internal
    {p : Torus2 → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : Continuous (Function.uncurry p))
    {P : Torus2 → 𝔤 →L[ℝ] 𝔤} (hP : Continuous P)
    {f : Torus2 → 𝔤} (hf : Continuous f) :
    (∫ w, P w (∫ y, p y w (f y))) =
      ∫ y, (∫ w, (P w).comp (p y w)) (f y) := by
  have hjoint : Continuous (fun q : Torus2 × Torus2 => P q.1 (p q.2 q.1 (f q.2))) :=
    (hP.comp continuous_fst).clm_apply
      ((hp.comp continuous_swap).clm_apply (hf.comp continuous_snd))
  calc
    _ = ∫ w, ∫ y, P w (p y w (f y)) := by
      apply integral_congr_ae (ae_of_all _ fun w => ?_)
      have hc := (hp.comp (continuous_id.prodMk (continuous_const (y := w)))).clm_apply hf
      have hi := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
      exact ((P w).integral_comp_comm hi).symm
    _ = ∫ y, ∫ w, P w (p y w (f y)) :=
      integral_integral_swap (hjoint.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      have hc := hP.clm_comp (hp.comp ((continuous_const (y := y)).prodMk continuous_id))
      exact (ContinuousLinearMap.apply ℝ 𝔤 (f y)).integral_comp_comm
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Internal (#100; C7). The first differentiated scalar source row is jointly
continuous in its two spatial variables at a fixed positive time gap. -/
theorem roughJump_continuous_source_row_internal (S : YMHSetting n 𝔤 V)
    {r T : ℝ} (hr : 0 < r) (hrT : r < T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel 𝔤} (hp : IsCovHeatKernel S.bracket T B p) (i : Fin 2) :
    Continuous (fun q : Torus2 × Torus2 =>
      Proofs.mixedKernelRow S.bracket B p T [] [i] 0 r q.1 T q.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let f (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := p r (torusProj q.1) T (torusProj q.2)
  have hf : ContDiff ℝ ∞ f := hp.1.comp_contDiff
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hr, hrT, le_rfl⟩)
  have hPart (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
      torusPartial i (fun y => p r y T (torusProj q.2)) (torusProj q.1) =
        fderiv ℝ f q (Pi.single i 1, 0) := by
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      (ContinuousLinearMap.id ℝ _).prod 0
    have hMap : HasFDerivAt (fun z : Fin 2 → ℝ => (z, q.2)) L q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hd := (hf.differentiable (by simp) q).hasFDerivAt.comp q.1 hMap
    change HasFDerivAt ((fun y => p r y T (torusProj q.2)) ∘ torusProj) _ _ at hd
    rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
    rfl
  have hP : Continuous (fun q => fderiv ℝ f q (Pi.single i 1, 0)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let act := (Proofs.kernelSourceAction S.bracket).toContinuousBilinearMap
  have hA := contDiff_torusLift_slice hB.1 (show r ∈ Ioc 0 T from ⟨hr, hrT.le⟩)
  have hc : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => B r (torusProj q.1) i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      hA.continuous).comp continuous_fst
  refine (hP.add ((act.continuous.comp hc).clm_apply hf.continuous)).congr fun q => ?_
  change _ = covD (Proofs.kernelSourceAction S.bracket) (B r) i
    (fun y => p r y T (torusProj q.2)) (torusProj q.1)
  rw [covD, hPart q]
  rfl

/-- Internal (#100; C7). Spatial integration by parts on the incoming slab
places the derivative on the unshifted source kernel and on the response. -/
theorem roughJump_glued_source_ibp_internal (S : YMHSetting n 𝔤 V)
    {r T : ℝ} (hr : 0 < r) (hrT : r < T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel 𝔤} (hp : IsCovHeatKernel S.bracket T B p) (i : Fin 2)
    {P : Torus2 → 𝔤 →L[ℝ] 𝔤} (hP : Continuous P) {Q v : Torus2 → 𝔤}
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) :
    let R y := ∫ w, (P w).comp (p r y T w)
    let J y := ∫ w, (P w).comp (Proofs.mixedKernelRow S.bracket B p T [] [i] 0 r y T w)
    (∫ y, R y (S.bracket (covD S.bracket (B r) i Q y) (v y))) =
      -(∫ y, J y (S.bracket (Q y) (v y))) -
        ∫ y, R y (S.bracket (Q y) (covD S.bracket (B r) i v y)) := by
  intro R J
  let D := covD S.bracket (B r) i
  let F y := S.bracket (Q y) (v y)
  let G y := S.bracket (Q y) (D v y)
  let H y := S.bracket (D Q y) (v y)
  let k y w := Proofs.mixedKernelRow S.bracket B p T [] [i] 0 r y T w
  have hk := roughJump_continuous_source_row_internal S hr hrT hB hp i
  have hp' := Proofs.continuous_fundamentalSol_spatial_pair_lp
    (show IsFundamentalSolOn _ _ p from hp) hr hrT le_rfl
  let br := S.bracket.toContinuousBilinearMap
  have hA := contDiff_torusLift_slice hB.1 (show r ∈ Ioc 0 T from ⟨hr, hrT.le⟩)
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  have hDc {f : Torus2 → 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) : Continuous (D f) :=
    (continuous_torusPartial hf i).add
      ((br.continuous.comp ((PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Fin 2 => 𝔤) i).continuous.comp hAc)).clm_apply
          (continuous_of_continuous_comp_torusProj hf.continuous))
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := (br.contDiff.comp hQ).clm_apply hv
  have hFc := continuous_of_continuous_comp_torusProj hF.continuous
  have hQc := continuous_of_continuous_comp_torusProj hQ.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hGc : Continuous G := (br.continuous.comp hQc).clm_apply (hDc hv)
  have hHc : Continuous H := (br.continuous.comp (hDc hQ)).clm_apply hvc
  have hProduct (y : Torus2) : H y = D F y - G y := by
    dsimp only [H, D, F, G]
    rw [covD_bracket_apply S (B r) (hQ.differentiable (by simp))
      (hv.differentiable (by simp)), add_sub_cancel_right]
  have hIBP (w : Torus2) :
      (∫ y, p r y T w (D F y)) = -∫ y, k y w (F y) := by
    have hpi := hp'.comp (continuous_id.prodMk (continuous_const (y := w)))
    have hki := hk.comp (continuous_id.prodMk (continuous_const (y := w)))
    have hpi' : Integrable (fun y => p r y T w (D F y)) :=
      (hpi.clm_apply (hDc hF)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hki' : Integrable (fun y => k y w (F y)) :=
      (hki.clm_apply hFc).integrable_of_hasCompactSupport (.of_compactSpace _)
    apply ext_inner_left ℝ
    intro u
    change (innerSL ℝ u) (∫ y, p r y T w (D F y)) = (innerSL ℝ u) (-∫ y, k y w (F y))
    rw [map_neg, ← (innerSL ℝ u).integral_comp_comm hpi',
      ← (innerSL ℝ u).integral_comp_comm hki']
    have hAdj (y : Torus2) : (innerSL ℝ u) (k y w (F y)) =
        inner ℝ (D (fun z => (p r z T w).adjoint u) y) (F y) := by
      change inner ℝ u (k y w (F y)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun z => inner ℝ z (F y))
        (Proofs.adjoint_mixedKernelRow_sourceWord S.bracket S.inner_bracket_left
          hB.1 hp.1 hr hrT le_rfl [i] y w u)
    simp_rw [hAdj]
    exact Proofs.integral_inner_isCovHeatKernel_covD_eq_neg_source S S.bracket
      S.inner_bracket_left hB hp hr hrT le_rfl hF i w u
  change (∫ y, R y (H y)) = -(∫ y, J y (F y)) - ∫ y, R y (G y)
  dsimp only [R, J]
  rw [← roughJump_glued_spatial_integral_internal (p := fun y w => p r y T w) hp' hP hHc,
    ← roughJump_glued_spatial_integral_internal (p := k) hk hP hFc,
    ← roughJump_glued_spatial_integral_internal (p := fun y w => p r y T w) hp' hP hGc,
    ← integral_neg]
  have hInt {f : Torus2 → 𝔤} (hf : Continuous f) :
      Integrable (fun w => P w (∫ y, p r y T w (f y))) := by
    have hc : Continuous (fun w => ∫ y, p r y T w (f y)) := by
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ)
        ((hp'.comp continuous_swap).clm_apply (hf.comp continuous_snd)) isCompact_univ
    exact (hP.clm_apply hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIntJ : Integrable (fun w => -(P w (∫ y, k y w (F y)))) := by
    have hc : Continuous (fun w => ∫ y, k y w (F y)) := by
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ)
        ((hk.comp continuous_swap).clm_apply (hFc.comp continuous_snd)) isCompact_univ
    exact ((hP.clm_apply hc).integrable_of_hasCompactSupport (.of_compactSpace _)).neg
  have hsplit := integral_sub hIntJ (hInt hGc)
  rw [← hsplit]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  have hpc := hp'.comp (continuous_id.prodMk (continuous_const (y := w)))
  have h₀ : Integrable (fun y => p r y T w (D F y)) :=
    (hpc.clm_apply (hDc hF)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun y => p r y T w (G y)) :=
    (hpc.clm_apply hGc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlin := integral_sub h₀ h₁
  simp_rw [hProduct, map_sub]
  change P w (∫ y, p r y T w (D F y) - p r y T w (G y)) = _
  rw [show (∫ y, p r y T w (D F y) - p r y T w (G y)) =
    (∫ y, p r y T w (D F y)) - ∫ y, p r y T w (G y) from hlin, hIBP, map_sub, map_neg]

end YangMillsGlobal

end

