module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Flat heat domination of rough-start scalar covariant propagation

For continuous initial data on a background that is smooth only on `(0, T]`, the norm of
the propagated field is dominated by the flat heat flow of the norm of the data. The proof
restricts the solution to positive closed slabs, uses the actual Volterra correction to
reach time zero, and passes to the limit by strong continuity of the flat heat flow. -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

section Slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of a classical solution on `(0, T]` to a positive closed slab. -/
private theorem isClassicalSolOn_Icc_of_Ioc {L : ℝ → (Torus2 → E) → Torus2 → E}
    {T s t : ℝ} {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn L (Ioc 0 T) u)
    (hs : 0 < s) (ht : t ≤ T) : IsClassicalSolOn L (Icc s t) u := by
  have hsub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  exact ⟨hu.1.mono (prod_mono hsub Subset.rfl), fun r hr => hu.2 r (interior_mono hsub hr)⟩

end Slab

section Domination

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Positive closed-slab domination for the given propagation, against any continuous
majorant of the norm at the earlier time. -/
private theorem norm_le_flatHeatEvolution_of_slab (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) {M : C(Torus2, ℝ)}
    (hM : ∀ y, ‖v s y‖ ≤ M y) (x : Torus2) :
    ‖v t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) M x := by
  have hv' : IsPropagationFrom
      (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r)) κ T v₀ v := hv
  obtain ⟨U, _, hU, hClass⟩ :=
    Proofs.kernel_bundle_classical hst.le (isClassicalSolOn_Icc_of_Ioc hv'.1 hs ht)
  have hBs (r : ℝ) (hr : r ∈ Ioo s t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le (by simp)
  have hc := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
    ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left hst.le hBs hClass x
  rw [congrFun (hU t ⟨hst.le, le_rfl⟩) x] at hc
  refine hc.trans (Proofs.pointwise_flatHeat_mono _ (fun y => ?_) x)
  change ‖U s y‖ ≤ M y
  rw [congrFun (hU s ⟨le_rfl, hst.le⟩) y]
  exact hM y

/-- At a small positive time, the actual Volterra correction plus flat strong continuity
bound the solution by the data plus an explicit error. -/
private theorem norm_le_add_initialError {s K a b : ℝ} (hs : 0 < s) (f : C(Torus2, V))
    {v₀ : TestDual V} (hf : IsRepresentedBy v₀ f) {w : Torus2 → V}
    (hw : ∀ y, ‖w y - heatFlow s v₀ y‖ ≤ K * (s ^ a + s ^ b)) (y : Torus2) :
    ‖w y‖ ≤ ‖f y‖ + (K * (s ^ a + s ^ b) + ‖flatHeatEvolution (Real.toNNReal s) f - f‖) := by
  have hrep := flatHeatEvolution_eq_heatFlow hs f hf y
  have h₁ : ‖flatHeatEvolution (Real.toNNReal s) f y - f y‖ ≤
      ‖flatHeatEvolution (Real.toNNReal s) f - f‖ :=
    (flatHeatEvolution (Real.toNNReal s) f - f).norm_coe_le_norm y
  calc ‖w y‖ = ‖(w y - heatFlow s v₀ y) +
        (flatHeatEvolution (Real.toNNReal s) f y - f y) + f y‖ := by
        rw [hrep]; congr 1; abel
    _ ≤ ‖w y - heatFlow s v₀ y‖ + ‖flatHeatEvolution (Real.toNNReal s) f y - f y‖ + ‖f y‖ :=
        norm_add₃_le
    _ ≤ _ := by linarith [hw y, h₁]

private theorem tendsto_initialError {K a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : C(Torus2, V)) :
    Tendsto (fun s : ℝ => K * (s ^ a + s ^ b) + ‖flatHeatEvolution (Real.toNNReal s) f - f‖)
      (𝓝 0) (𝓝 0) := by
  have hpow (c : ℝ) (hc : 0 < c) : Tendsto (fun s : ℝ => s ^ c) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hc.ne'] using
      (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
  have hheat : Tendsto (fun s : ℝ => flatHeatEvolution (Real.toNNReal s) f) (𝓝 0) (𝓝 f) := by
    have h := (continuousAt_flatHeatEvolution_zero f).tendsto.comp
      (continuous_real_toNNReal.tendsto' 0 0 Real.toNNReal_zero)
    simpa only [Function.comp_def, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using h
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hheat
  simpa only [add_zero, mul_zero] using
    ((((hpow a ha).add (hpow b hb)).const_mul K).add hnorm)

/-- Flat heat domination of rough-start scalar covariant propagation with continuous data.
The proof recovers the uniform initial trace from the positive-time Volterra estimate. -/
theorem norm_le_flatHeatEvolution_of_isCovHeatPropagation_of_continuous
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    (f : C(Torus2, V)) {v₀ : TestDual V} (hf : IsRepresentedBy v₀ f)
    {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖v t x‖ ≤ flatHeatEvolution (Real.toNNReal t)
      ((⟨fun w : V => ‖w‖, continuous_norm⟩ : C(V, ℝ)).comp f) x := by
  let N : C(Torus2, ℝ) := (⟨fun w : V => ‖w‖, continuous_norm⟩ : C(V, ℝ)).comp f
  have hv' : IsPropagationFrom
      (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r)) κ T v₀ v := hv
  -- trace membership from the solution's own C⁰_t 𝒞^{-κ} trace at `0 ∈ Icc 0 T`
  have hv₀ : v₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨w, hw, hw₀, -⟩ := hv'.2.1
    rw [← hw₀]
    exact hw.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨-, ⟨K, -, τ, hτ, -, hEst⟩, -⟩ :=
    exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB hDF hv₀
  have ha : 0 < 1 - 3 * κ / 2 := by linarith
  have hb : 0 < 1 / 2 - κ := by linarith
  let ε (s : ℝ) := K * (s ^ (1 - 3 * κ / 2) + s ^ (1 / 2 - κ)) +
    ‖flatHeatEvolution (Real.toNNReal s) f - f‖
  have hbound : ∀ s ∈ Ioo 0 (min τ t),
      ‖v t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) N x + ε s := by
    intro s hs
    have hsτ : s ≤ τ := (hs.2.trans_le (min_le_left _ _)).le
    have hst : s < t := hs.2.trans_le (min_le_right _ _)
    have hM (y : Torus2) : ‖v s y‖ ≤ (N + ContinuousMap.const Torus2 (ε s)) y := by
      rw [ContinuousMap.add_apply, ContinuousMap.const_apply]
      exact norm_le_add_initialError hs.1 f hf (hEst v hv s ⟨hs.1, hsτ⟩) y
    have h := norm_le_flatHeatEvolution_of_slab S hB hv hs.1 hst ht.2 hM x
    simpa only [map_add, flatHeatEvolution_const, ContinuousMap.add_apply,
      ContinuousMap.const_apply] using h
  have hmain : Tendsto (fun s : ℝ => flatHeatEvolution (Real.toNNReal (t - s)) N x) (𝓝 0)
      (𝓝 (flatHeatEvolution (Real.toNNReal t) N x)) := by
    have hc : Continuous (fun s : ℝ => flatHeatEvolution (Real.toNNReal (t - s)) N x) :=
      (ContinuousMap.evalCLM ℝ x).continuous.comp ((continuous_flatHeatEvolution N).comp
        (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))
    simpa only [sub_zero] using hc.tendsto 0
  have hlim : Tendsto (fun s => flatHeatEvolution (Real.toNNReal (t - s)) N x + ε s)
      (𝓝[>] 0) (𝓝 (flatHeatEvolution (Real.toNNReal t) N x + 0)) :=
    (hmain.add (tendsto_initialError ha hb f)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖v t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) N x + ε s :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hτ ht.1)) hbound
  simpa only [add_zero] using ge_of_tendsto hlim hev

end Domination

end YangMillsGlobal

end
