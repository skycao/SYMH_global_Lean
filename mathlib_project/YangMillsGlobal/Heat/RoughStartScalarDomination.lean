/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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

For integrable initial data on a background that is smooth only on `(0, T]`, the norm of
the propagated field is dominated by the flat heat flow of the norm of the data. On positive
slabs, the flat convolution supplies a continuous majorant. The semigroup identity and
decay of the Volterra correction let the slab approach time zero. -/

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

/-- Flat heat convolution dominates rough-start scalar propagation with integrable data.
On each positive slab use the convolution at the earlier time as a continuous majorant,
then let that time decrease to zero in the Volterra correction. -/
theorem norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {f : Torus2 → V} (hf : Integrable f) {v₀ : TestDual V} (hrep : IsRepresentedBy v₀ f)
    {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖v t x‖ ≤ ∫ y, torusHeatKernel t (x - y) • ‖f y‖ := by
  have hv' : IsPropagationFrom
      (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r)) κ T v₀ v := hv
  have hv₀ : v₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨w, hw, hw₀, -⟩ := hv'.2.1
    rw [← hw₀]
    exact hw.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨-, ⟨K, -, τ, hτ, -, hEst⟩, -⟩ :=
    exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB hDF hv₀
  let ε (s : ℝ) := K * (s ^ (1 - 3 * κ / 2) + s ^ (1 / 2 - κ))
  let M : ℝ := ∫ y, torusHeatKernel t (x - y) • ‖f y‖
  have hbound : ∀ s ∈ Ioo 0 (min τ t), ‖v t x‖ ≤ M + ε s := by
    intro s hs
    have hsτ : s ≤ τ := (hs.2.trans_le (min_le_left _ _)).le
    have hst : s < t := hs.2.trans_le (min_le_right _ _)
    let N : C(Torus2, ℝ) :=
      ⟨fun y => ∫ z, torusHeatKernel s (y - z) • ‖f z‖,
        continuous_torusHeatKernel_convolution hs.1 hf.norm⟩
    have hFree (y : Torus2) : ‖heatFlow s v₀ y‖ ≤ N y := by
      rw [← torusHeatKernel_convolution_eq_heatFlow hs.1 hf hrep y]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change ‖torusHeatKernel s (y - z) • f z‖ = torusHeatKernel s (y - z) • ‖f z‖
        rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos hs.1 (y - z)).le, smul_eq_mul]
    have hN (y : Torus2) : ‖v s y‖ ≤ (N + ContinuousMap.const Torus2 (ε s)) y := by
      calc
        ‖v s y‖ ≤ ‖v s y - heatFlow s v₀ y‖ + ‖heatFlow s v₀ y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (v s y - heatFlow s v₀ y) (heatFlow s v₀ y)
        _ ≤ ε s + N y := add_le_add (hEst v hv s ⟨hs.1, hsτ⟩ y) (hFree y)
        _ = _ := by rw [ContinuousMap.add_apply, ContinuousMap.const_apply, add_comm]
    have h := norm_le_flatHeatEvolution_of_slab S hB hv hs.1 hst ht.2 hN x
    have hlag : (Real.toNNReal (t - s) : ℝ) = t - s :=
      Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)
    have hCompose : flatHeatEvolution (Real.toNNReal (t - s)) N x = M := by
      rw [flatHeatEvolution_apply_pos_kernel_sub (by rw [hlag]; exact sub_pos.mpr hst), hlag]
      change (∫ y, torusHeatKernel (t - s) (x - y) •
          ∫ z, torusHeatKernel s (y - z) • ‖f z‖) = _
      rw [← torusHeatKernel_convolution_add (sub_pos.mpr hst) hs.1 hf.norm, sub_add_cancel]
    simpa only [map_add, flatHeatEvolution_const, ContinuousMap.add_apply,
      ContinuousMap.const_apply, hCompose] using h
  have hpow (a : ℝ) (ha : 0 < a) : Tendsto (fun s : ℝ => s ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  have ha : 0 < 1 - 3 * κ / 2 := by linarith
  have hb : 0 < 1 / 2 - κ := by linarith
  have hε : Tendsto ε (𝓝 0) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hpow _ ha).add (hpow _ hb)).const_mul K
  have hlim : Tendsto (fun s => M + ε s) (𝓝[>] 0) (𝓝 (M + 0)) :=
    (tendsto_const_nhds.add hε).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖v t x‖ ≤ M + ε s :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hτ ht.1)) hbound
  simpa only [add_zero] using ge_of_tendsto hlim hev

/-- Flat heat domination of rough-start scalar covariant propagation with continuous data. -/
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
  have ht' : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht.1.le
  have hfInt : Integrable (f : Torus2 → V) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rw [ht']; exact ht.1), ht']
  exact norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
    S hκ hκ' hT hB hDF hfInt hf hv ht x

end Domination

end YangMillsGlobal

end
