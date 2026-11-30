/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparation
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.HiggsDerivativeClosedRows
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Left exhaustion of the ordinary certificate -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; H4). Preparation puts the regularity exponents in the restriction range. -/
theorem IsPrepared.exponents_internal {S : YMHSetting n 𝔤 V} {ϰ : ℝ} {cap : ℝ≥0}
    {z : Split 𝔤 V} {d : Prepared S} (h : IsPrepared S ϰ cap z d) :
    0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ 0 < thetaOf ϰ := by
  obtain ⟨_, _, _, _, _, hg, _⟩ := h
  have hκ : 0 < kappaOf ϰ := by linarith only [hg.1.2.1]
  have hκ' : kappaOf ϰ < 1 / 2 := by linarith only [hg.1.1]
  have hϰ : ϰ ≠ 0 := by
    intro hzero
    simp [hzero, kappaOf] at hκ
  exact ⟨hκ, hκ', (by decide : Even (16 : ℕ)).pow_pos hϰ⟩

/-- Internal (#100; H4). A running supremum exhausts its endpoint under left lower
semicontinuity of the entries there. -/
theorem runningIocSup_tendsto_left_internal {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ≥0∞}
    (hg : LowerSemicontinuousWithinAt g (Iio T) T) :
    Tendsto (fun s => ⨆ t ∈ Ioc (0 : ℝ) s, g t) (𝓝[<] T)
      (𝓝 (⨆ t ∈ Ioc (0 : ℝ) T, g t)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp hb
    obtain ⟨htT, hbt⟩ := lt_iSup_iff.mp ht
    have he : ∃ r ∈ Ioo 0 T, b < g r := by
      rcases htT.2.lt_or_eq with hlt | heq
      · exact ⟨t, ⟨htT.1, hlt⟩, hbt⟩
      · subst t
        exact ((show ∀ᶠ r in 𝓝[<] T, r ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).and
          (hg b hbt)).exists
    obtain ⟨r, hr, hbr⟩ := he
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
    exact hbr.trans_le (le_iSup₂_of_le r (show r ∈ Ioc 0 s from ⟨hr.1, hs.1.le⟩) le_rfl)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
    exact (iSup₂_le fun t ht => le_iSup₂_of_le t (Ioc_subset_Ioc_right hs.le ht) le_rfl).trans_lt hb

/-- Internal (#100; H4). Fixed-lag value and gradient continuity imply lower semicontinuity
of the weighted supremum over all positive lags. -/
theorem covHolderNormOf_lsc_left_internal {E : Type*} [NormedAddCommGroup E]
    {T cap α : ℝ} {v : ℝ → ℝ → Torus2 → E}
    {D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hValue : ∀ r ∈ Ioc 0 cap, ∀ x,
      ContinuousWithinAt (fun t => v t r x) (Iio T) T)
    (hGradient : ∀ r ∈ Ioc 0 cap, ∀ i x,
      ContinuousWithinAt (fun t => D t r i (v t r) x) (Iio T) T) :
    LowerSemicontinuousWithinAt (fun t => covHolderNormOf (D t) α cap (v t)) (Iio T) T := by
  unfold covHolderNormOf
  refine LowerSemicontinuousWithinAt.sup ?_ ?_
  · apply lowerSemicontinuousWithinAt_biSup
    intro r hr
    simp only [ENNReal.mul_iSup]
    apply lowerSemicontinuousWithinAt_iSup
    intro x
    apply ContinuousWithinAt.lowerSemicontinuousWithinAt
    exact (ENNReal.continuous_const_mul (by simp)).continuousAt.comp_continuousWithinAt
      (continuous_enorm.continuousAt.comp_continuousWithinAt (hValue r hr x))
  · apply lowerSemicontinuousWithinAt_biSup
    intro r hr
    let c := ENNReal.ofReal (min (r ^ ((-α + 1) / 2)) 1)
    have hc : Continuous (fun a : ℝ≥0∞ => c * a) := ENNReal.continuous_const_mul (by simp [c])
    apply hc.continuousAt.comp_lowerSemicontinuousWithinAt _ (fun _ _ h => mul_le_mul_right h _)
    apply lowerSemicontinuousWithinAt_sum
    intro i _
    apply lowerSemicontinuousWithinAt_iSup
    intro x
    exact ContinuousWithinAt.lowerSemicontinuousWithinAt
      (continuous_enorm.continuousAt.comp_continuousWithinAt (hGradient r hr i x))

/-- Internal (#100; H4). Restrict continuity on a positive-start box to a fixed lag and point. -/
private theorem continuousOn_box_slice_internal {E : Type*} [TopologicalSpace E]
    {a b R : ℝ} (hR : 0 < R) (x : Torus2)
    {f : ℝ → ℝ → Torus2 → E}
    (hf : Continuous fun p : (Icc a b × Icc R (2 * R)) × Torus2 =>
      f p.1.1 p.1.2 p.2) : ContinuousOn (fun t => f t (2 * R) x) (Icc a b) := by
  let r : Icc R (2 * R) := ⟨2 * R, by constructor <;> linarith⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.comp ((continuous_id.prodMk (continuous_const (y := r))).prodMk
    (continuous_const (y := x)))

/-- Internal (#100; H4). Continuity on a positive-start box gives its left terminal limit. -/
private theorem tendsto_box_left_internal {E : Type*} [TopologicalSpace E]
    {T a R : ℝ} (haT : a < T) (hR : 0 < R) (x : Torus2)
    {f : ℝ → ℝ → Torus2 → E}
    (hf : Continuous fun p : (Icc a T × Icc R (2 * R)) × Torus2 =>
      f p.1.1 p.1.2 p.2) :
    ContinuousWithinAt (fun t => f t (2 * R) x) (Iio T) T := by
  have hJ := continuousOn_box_slice_internal hR x hf
  apply (hJ T ⟨haT.le, le_rfl⟩).mono_left
  rw [← nhdsWithin_Ioo_eq_nhdsLT haT]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

/-- Internal (#100; H4). A constant positive-time kernel integral equals the tested source
slice by continuity of the negative Hölder trace. -/
private theorem eq_pairKernel_of_restart_integrals_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {κ b r cap H : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hb : 0 < b)
    (hr : 0 < r) (hrcap : r ≤ cap) (hbH : b + r ≤ H)
    {K : Proofs.OperatorKernel E} (hK : Proofs.IsPositiveGapSmooth K H)
    {W : ℝ → TestDual E} (hW : IsContNegHolderOn (-κ) (Icc 0 cap) W)
    {v : ℝ → Torus2 → E} {x : Torus2} {z : E}
    (hRep : ∀ s ∈ Ioc 0 cap, IsRepresentedBy (W s) (v s))
    (hv : ∀ s ∈ Ioc 0 cap, Continuous (v s))
    (hEq : ∀ s ∈ Ioo 0 r, z = ∫ y, K (b + s) y (b + r) x (v s y)) :
    z = pairKernel (W 0) (fun y => K b y (b + r) x) := by
  let δ := min b r / 2
  have hδ : 0 < δ := half_pos (lt_min hb hr)
  have hδb : δ < b := (half_lt_self (lt_min hb hr)).trans_le (min_le_left _ _)
  have hδr : δ < r := (half_lt_self (lt_min hb hr)).trans_le (min_le_right _ _)
  let e (s : ℝ) := δ * (1 - s)
  let W' (s : ℝ) := W (e s)
  let K' (s : ℝ) (y : Torus2) (_ : ℝ) (x : Torus2) := K (b + e s) y (b + r) x
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have hMaps : MapsTo e (Icc 0 1) (Icc 0 cap) := by
    intro s hs
    have h0 : 0 ≤ e s := mul_nonneg hδ.le (sub_nonneg.mpr hs.2)
    have h1 : e s ≤ δ := by dsimp [e]; nlinarith [hs.1]
    exact ⟨h0, h1.trans (hδr.le.trans hrcap)⟩
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) W' :=
    ⟨fun s hs => hW.1 _ (hMaps hs), fun s hs =>
      (hW.2 _ (hMaps hs)).comp (hec.continuousWithinAt.tendsto_nhdsWithin hMaps)⟩
  have hK' : Proofs.IsPositiveGapSmooth K' (1 + 1) := by
    let Q := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)
    let L (p : Q) : Q := (b + e p.1, p.2.1, b + r, p.2.2.2)
    have hL : ContDiff ℝ ∞ L :=
      (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    refine hK.comp hL.contDiffOn ?_
    intro p hp
    rcases hp with ⟨h0, h1, h2⟩
    have hp₂ : p.1 < 2 := by linarith only [h1, h2]
    change 0 < b + e p.1 ∧ b + e p.1 < b + r ∧ b + r ≤ H
    refine ⟨?_, ?_, hbH⟩
    · dsimp only [e]; nlinarith [mul_lt_mul_of_pos_left hp₂ hδ]
    · dsimp only [e]; nlinarith [mul_pos hδ h0]
  let f (s : ℝ) := pairKernel (W' s) (fun y => K' s y (s + 1) x)
  have hf : ContinuousOn f (Icc (1 / 2) 1) := by
    have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    have hbox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
      hκ hκ' hhalf (by norm_num) hhalf
      (by norm_num) hK' hW'
    exact continuousOn_box_slice_internal hhalf x
      (f := fun s t x => pairKernel (W' s) (fun y => K' s y (s + t) x)) hbox
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hf' := (hf 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
  have hf1 : f 1 = pairKernel (W 0) (fun y => K b y (b + r) x) := by simp [f, K', W', e]
  rw [hf1] at hf'
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hf' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
  have hs' : e s ∈ Ioo 0 r := by
    refine ⟨mul_pos hδ (sub_pos.mpr hs.2), ?_⟩
    dsimp only [e]
    nlinarith [mul_pos hδ ((by norm_num : (0 : ℝ) < 1 / 2).trans hs.1)]
  have hsc : e s ∈ Ioc 0 cap := ⟨hs'.1, hs'.2.le.trans hrcap⟩
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSlice : ContDiff ℝ ∞ (fun y => K (b + e s) (torusProj y) (b + r) (torusProj ξ)) :=
    hK.comp_contDiff (contDiff_const.prodMk
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨add_pos hb hs'.1, by linarith [hs'.2], hbH⟩)
  exact (hEq _ hs').trans (pairKernel_eq_integral_of_isRepresentedBy
    (K := fun y => K (b + e s) y (b + r) (torusProj ξ)) (hRep _ hsc) (hv _ hsc) hSlice).symm

/-- Internal (#100; H4). A smooth closed slab has bounded curvature and divergence
with a continuous negative Hölder trace. -/
private theorem propagation_data_of_smooth_slab_internal
    (S : YMHSetting n 𝔤 V) {κ cap : ℝ} (hκ : 0 < κ) (hc : 0 < cap)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 cap) B) :
    (∃ A : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 cap) A ∧
      ∀ s ∈ Ioc 0 cap, IsRepresentedBy (A s) (B s)) ∧
    (∃ C : ℝ, ∀ s ∈ Ioc 0 cap, ∀ x,
      s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤ C) ∧
    (∃ C : ℝ, ∀ s ∈ Ioc 0 cap, ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ C) := by
  obtain ⟨A, hA, hRepA⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hB.1
  obtain ⟨M, N, _, _, hBounds⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hc hB
  have hF : ∃ C : ℝ, ∀ s ∈ Ioc 0 cap, ∀ x,
      s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤ C := by
    refine ⟨cap ^ ((1 + κ) / 2) * M, fun s hs x => ?_⟩
    exact mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2 (by linarith))
      (hBounds s (Ioc_subset_Icc_self hs) x).1 (Real.sqrt_nonneg _) (Real.rpow_nonneg hc.le _)
  have hDF : ∃ C : ℝ, ∀ s ∈ Ioc 0 cap, ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ C := by
    refine ⟨cap ^ ((2 + κ) / 2) * N, fun s hs x => ?_⟩
    exact mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2 (by linarith))
      (hBounds s (Ioc_subset_Icc_self hs) x).2 (norm_nonneg _) (Real.rpow_nonneg hc.le _)
  exact ⟨⟨A, hA, fun s hs => hRepA s (Ioc_subset_Icc_self hs)⟩, hF, hDF⟩

/-- Internal (#100; H4). The outgoing Higgs norm is computed by the physical heat kernel
and its first terminal derivatives. -/
private theorem covHolderNormHiggs_eq_of_pairKernel_internal (S : YMHSetting n 𝔤 V)
    {κ b cap H : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hb : 0 < b)
    (hc : 0 < cap) (hbH : b + cap ≤ H)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 H) B)
    {p : Proofs.OperatorKernel V} (hp : IsCovHeatKernel (higgsAct S) H B p)
    {u : TestDual V} (hu : u ∈ negHolderSpace (-κ)) :
    let D (s : ℝ) (i : Fin 2) := covD (higgsAct S) (B (b + s)) i
    let v (s : ℝ) (x : Torus2) := pairKernel u (fun y => p b y (b + s) x)
    covHolderNorm (higgsAct S) κ (-κ) cap (fun s => B (b + s)) u =
        covHolderNormOf D (-κ) cap v ∧
      ∀ s ∈ Ioc 0 cap, ∀ i x,
        D s i (v s) x =
          pairKernel u (fun y => higgsTerminalGradientKernel S B p i b y (b + s) x) := by
  intro D v
  let B' (s : ℝ) := B (b + s)
  have hB' : IsYMFlowOn S (Icc 0 cap) B' :=
    (hB.comp_const_add b).mono fun s hs =>
      ⟨add_pos_of_pos_of_nonneg hb hs.1, by linarith [hs.2]⟩
  have hBpos := hB'.mono Ioc_subset_Icc_self
  obtain ⟨hA, hF, hDF⟩ := propagation_data_of_smooth_slab_internal S hκ hc hB'
  obtain ⟨⟨v', hv'⟩, hUnique⟩ := existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ'
    hc hBpos hA hF hDF hu
  have hp' : IsCovHeatKernel (higgsAct S) cap B' (fun s y r x => p (b + s) y (b + r) x) :=
    IsFundamentalSolOn.mono_horizon (show cap ≤ H - b by linarith)
      (IsFundamentalSolOn.comp_const_add hb.le hp)
  obtain ⟨W, hW, hW0, hRep⟩ := hv'.2.1
  have hVc (s : ℝ) (hs : s ∈ Ioc 0 cap) : Continuous (v' s) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv'.1.1 hs).continuous
  have hκ₁ : κ < 1 := by linarith
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 cap) : v' s = v s := by
    funext x
    have heq := eq_pairKernel_of_restart_integrals_internal hκ hκ₁ hb hs.1 hs.2
      (show b + s ≤ H by linarith [hs.2]) hp.1 hW hRep hVc
      (fun r hr => (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hBpos
        hv' hp' hr.1 hr.2 hs.2 x).symm)
    simpa only [hW0, v] using heq
  constructor
  · have hNorm : covHolderNorm (higgsAct S) κ (-κ) cap B' u =
        covHolderNormOf D (-κ) cap v' := by
      unfold covHolderNorm
      exact le_antisymm (iInf_le_of_le v' (iInf_le _ hv'))
        (le_iInf fun w => le_iInf fun hw =>
          (covHolderNormOf_congr_Ioc _ _ _ (hUnique v' w hv' hw)).le)
    exact hNorm.trans (covHolderNormOf_congr_Ioc _ _ _ hEq)
  · intro s hs i x
    rw [← hEq s hs]
    have hSmooth := contDiffOn_higgsTerminalGradientKernel S (hb.trans_le
      (show b ≤ H by linarith)) hB hp i
    have heq := eq_pairKernel_of_restart_integrals_internal hκ hκ₁ hb hs.1 hs.2
      (show b + s ≤ H by linarith [hs.2]) hSmooth hW hRep hVc
      (fun r hr => covariantDerivativeWord_isCovHeatPropagation_eq_integral S hBpos
        hv' hp' hr.1 hr.2 hs.2 [i] x)
    change covD (higgsAct S) (B' s) i (v' s) x = _
    simpa only [hW0, covariantDerivativeWord] using heq

/-- Internal (#100; H4). The positive-gap slab permits differentiation at its terminal face. -/
private theorem uniqueDiffOn_outgoing_kernel_internal {H : ℝ} (hH : 0 < H) :
    UniqueDiffOn ℝ {p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) |
      0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ H} := by
  let X := Fin 2 → ℝ
  let Q := ℝ × X × ℝ × X
  let a : Q →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (X × ℝ × X)
  let b : Q →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ X).comp
    ((LinearMap.snd ℝ X (ℝ × X)).comp (LinearMap.snd ℝ ℝ (X × ℝ × X)))
  let D : Set Q := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ H}
  have hD : D = {p | 0 < a p} ∩ {p | 0 < (b - a) p} ∩ {p | b p ≤ H} := by
    ext p
    change (0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ H) ↔
      (0 < p.1 ∧ 0 < p.2.2.1 - p.1) ∧ p.2.2.1 ≤ H
    simp only [sub_pos, and_assoc]
  have hConv : Convex ℝ D := by
    rw [hD]
    exact ((convex_halfSpace_gt a.isLinear (0 : ℝ)).inter
      (convex_halfSpace_gt (b - a).isLinear (0 : ℝ))).inter (convex_halfSpace_le b.isLinear H)
  let O : Set Q := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < H}
  have hc : Continuous (fun p : Q => p.2.2.1) := continuous_fst.comp
    (continuous_snd.comp continuous_snd)
  have hOpen : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hc).inter (isOpen_lt hc continuous_const))
  have hSub : O ⊆ D := fun _ p => ⟨p.1, p.2.1, p.2.2.le⟩
  have hp : (H / 3, 0, 2 * H / 3, 0) ∈ O :=
    ⟨by linarith, by linarith, by linarith⟩
  exact uniqueDiffOn_convex hConv ⟨_, interior_maximal hSub hOpen hp⟩

/-- Internal (#100; H4). A terminal covariant derivative of a smooth outgoing kernel is
again smooth on its positive-gap slab. -/
private theorem positiveGapSmooth_terminal_word_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (S : YMHSetting n 𝔤 V) {H : ℝ} (hH : 0 < H)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 H) B)
    {q : Proofs.OperatorKernel E} (hq : Proofs.IsPositiveGapSmooth q H) (i : Fin 2) :
    Proofs.IsPositiveGapSmooth
      (fun s y t => covariantDerivativeKernelWord act (B t) (q s y t) [i]) H := by
  let X := Fin 2 → ℝ
  let Q := ℝ × X × ℝ × X
  let D : Set Q := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ H}
  let K (p : Q) := q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let w : Q := (0, 0, 0, Pi.single i 1)
  have hK : ContDiffOn ℝ ∞ K D := hq
  have hFd := hK.fderivWithin (uniqueDiffOn_outgoing_kernel_internal hH)
    (show (↑(⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ↑(⊤ : ℕ∞) by simp)
  have hPartial : ContDiffOn ℝ ∞ (fun p : Q =>
      torusPartial i (q p.1 (torusProj p.2.1) p.2.2.1) (torusProj p.2.2.2)) D := by
    refine ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).contDiff.comp_contDiffOn hFd).congr ?_
    rintro ⟨s, η, t, ξ⟩ hp
    let p : Q := (s, η, t, ξ)
    let f (z : X) : Q := (s, η, t, z)
    let L : X →L[ℝ] Q := (0 : X →L[ℝ] ℝ).prod
      ((0 : X →L[ℝ] X).prod ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)))
    have hf : HasFDerivAt f L ξ := (hasFDerivAt_const s ξ).prodMk
      ((hasFDerivAt_const η ξ).prodMk ((hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ)))
    have h := (hK.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasFDerivAt ξ hf
      (Eventually.of_forall (fun z => show f z ∈ D from hp))
    change HasFDerivAt (q s (torusProj η) t ∘ torusProj) _ ξ at h
    change torusPartial i (q s (torusProj η) t) (torusProj ξ) = fderivWithin ℝ K D p w
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl
  have htx : ContDiff ℝ ∞ (fun p : Q => p.2.2) := contDiff_snd.comp contDiff_snd
  have hBt : ContDiffOn ℝ ∞ (fun p : Q => B p.2.2.1 (torusProj p.2.2.2)) D :=
    hB.1.comp htx.contDiffOn (fun p hp => ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, mem_univ _⟩)
  have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hBt
  exact hPartial.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi).clm_comp hK)

/-- Internal (#100; H4). Positive-time restart gives the integral of the terminal
kernel derivative for the curvature propagation. -/
private theorem covDOneForm_curved_restart_internal (S : YMHSetting n 𝔤 V)
    {κ H : ℝ} {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 H) B)
    {q : Proofs.OperatorKernel Conn} (hq : IsCovHeatKernelCurv S S.bracket H B q)
    {u : TestDual Conn} {v : ℝ → Torus2 → Conn}
    (hv : IsCovHeatPropagationCurv S S.bracket κ H B u v)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ H) (i : Fin 2) (x : Torus2) :
    covDOneForm S.bracket (B t) i (v t) x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) [i] x (v s y) := by
  let act := oneFormAct S.bracket
  have hA := contDiff_torusLift_slice hB.1 ⟨hs.trans hst, ht⟩
  have hvs := contDiff_torusLift_slice hv.1.1 ⟨hs, hst.le.trans ht⟩
  have hvt := contDiff_torusLift_slice hv.1.1 ⟨hs.trans hst, ht⟩
  have hF : ContDiff ℝ ∞ (fun q' : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q s (torusProj q'.1) t (torusProj q'.2) (v s (torusProj q'.1))) :=
    (hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).clm_apply (hvs.comp contDiff_fst)
  have hRestart : v t = fun z => ∫ y, q s y t z (v s y) :=
    funext (hv.eq_kernelIntegral_of_pos hB hq hs hst ht)
  have hWord : covDOneForm S.bracket (B t) i (v t) x =
      covariantDerivativeWord act (B t) (v t) [i] x := by
    apply PiLp.ext
    intro l
    exact (Proofs.covariantDerivativeWord_oneFormAct_apply S.bracket hA hvt [i] x l).symm
  rw [hWord, hRestart]
  refine (covariantDerivativeWord_integral_of_joint_contDiff act hA hF [i] x).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hQ : ContDiff ℝ ∞ (q s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  exact (Proofs.covariantDerivativeKernelWord_apply_of_contDiff act hA hQ [i] x (v s y)).symm

/-- Internal (#100; H4). The outgoing connection norm uses the paired kernel and its
terminal derivative at every positive lag. -/
private theorem covHolderNormConn_eq_of_pairKernel_internal (S : YMHSetting n 𝔤 V)
    {κ b cap H : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hb : 0 < b)
    (hc : 0 < cap) (hbH : b + cap ≤ H)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 H) B)
    {q : Proofs.OperatorKernel Conn} (hq : IsCovHeatKernelCurv S S.bracket H B q)
    {u : TestDual Conn} (hu : u ∈ negHolderSpace (-κ)) :
    let D (s : ℝ) (i : Fin 2) := covDOneForm S.bracket (B (b + s)) i
    let v (s : ℝ) (x : Torus2) := pairKernel u (fun y => q b y (b + s) x)
    covHolderNormCurv S S.bracket κ (-κ) cap (fun s => B (b + s)) u =
        covHolderNormOf D (-κ) cap v ∧
      ∀ s ∈ Ioc 0 cap, ∀ i x,
        D s i (v s) x = pairKernel u (fun y =>
          covariantDerivativeKernelWord (oneFormAct S.bracket) (B (b + s)) (q b y (b + s))
            [i] x) := by
  intro D v
  let B' (s : ℝ) := B (b + s)
  have hB' : IsYMFlowOn S (Icc 0 cap) B' :=
    (hB.comp_const_add b).mono fun s hs =>
      ⟨add_pos_of_pos_of_nonneg hb hs.1, by linarith [hs.2]⟩
  have hBpos := hB'.mono Ioc_subset_Icc_self
  obtain ⟨hA, hF, hDF⟩ := propagation_data_of_smooth_slab_internal S hκ hc hB'
  obtain ⟨⟨v', hv'⟩, hUnique⟩ := existsUnique_isCovHeatPropagationCurv_of_roughEvolution S hκ hκ'
    hc hBpos hA hF hDF hu
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 cap) : v' s = v s := funext
    (lollipop_propagation_eq_pairKernel hB' hq hb hbH hκ (by linarith) hv' hs)
  constructor
  · have hNorm : covHolderNormCurv S S.bracket κ (-κ) cap B' u =
        covHolderNormOf D (-κ) cap v' := by
      unfold covHolderNormCurv
      exact le_antisymm (iInf_le_of_le v' (iInf_le _ hv'))
        (le_iInf fun w => le_iInf fun hw =>
          (covHolderNormOf_congr_Ioc _ _ _ (hUnique v' w hv' hw)).le)
    exact hNorm.trans (covHolderNormOf_congr_Ioc _ _ _ hEq)
  · intro s hs i x
    rw [← hEq s hs]
    obtain ⟨W, hW, hW0, hRep⟩ := hv'.2.1
    have hVc (r : ℝ) (hr : r ∈ Ioc 0 cap) : Continuous (v' r) :=
      continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv'.1.1 hr).continuous
    have hq' := IsCovHeatKernelCurv.mono_horizon S S.bracket (show cap ≤ H - b by linarith)
      (IsCovHeatKernelCurv.comp_const_add S S.bracket hb.le hq)
    have hSmooth := positiveGapSmooth_terminal_word_internal (oneFormAct S.bracket) S
      (by linarith : 0 < H) hB hq.1 i
    have heq := eq_pairKernel_of_restart_integrals_internal hκ (by linarith) hb hs.1 hs.2
      (show b + s ≤ H by linarith [hs.2]) hSmooth hW hRep hVc
      (fun r hr => covDOneForm_curved_restart_internal S hBpos hq' hv' hr.1 hr.2 hs.2 i x)
    simpa only [hW0] using heq

/-- Internal (#100; H4). A kernel formula for the weighted values and derivatives
gives left exhaustion of their running norm. -/
private theorem runningNorm_tendsto_left_of_pairKernel_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {κ T cap : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hT : 0 < T)
    {u : ℝ → TestDual E} (hu : IsContNegHolderOn (-κ) (Icc 0 T) u)
    {q : Proofs.OperatorKernel E} {Q : Fin 2 → Proofs.OperatorKernel E}
    (hq : Proofs.IsPositiveGapSmooth q (T + cap))
    (hQ : ∀ i, Proofs.IsPositiveGapSmooth (Q i) (T + cap))
    {D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {g : ℝ → ℝ≥0∞}
    (hEq : ∀ t ∈ Ioc 0 T,
      let v (r : ℝ) (x : Torus2) := pairKernel (u t) (fun y => q t y (t + r) x)
      g t = covHolderNormOf (D t) (-κ) cap v ∧ ∀ r ∈ Ioc 0 cap, ∀ i x,
        D t r i (v r) x = pairKernel (u t) (fun y => Q i t y (t + r) x)) :
    Tendsto (fun s => ⨆ t ∈ Ioc (0 : ℝ) s, g t) (𝓝[<] T)
      (𝓝 (⨆ t ∈ Ioc (0 : ℝ) T, g t)) := by
  let a := T / 2
  have ha : 0 < a := half_pos hT
  have haT : a < T := half_lt_self hT
  have hPair (K : Proofs.OperatorKernel E) (hK : Proofs.IsPositiveGapSmooth K (T + cap))
      (r : ℝ) (hr : r ∈ Ioc 0 cap) (x : Torus2) :
      ContinuousWithinAt (fun t => pairKernel (u t) (fun y => K t y (t + r) x)) (Iio T) T := by
    have hR : 0 < r / 2 := half_pos hr.1
    have hr' : 2 * (r / 2) = r := by ring
    have hC := continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁ ha haT.le hR
      (show 2 * (r / 2) ≤ cap by rw [hr']; exact hr.2) hK hu
    simpa only [hr'] using
      tendsto_box_left_internal haT hR x
        (f := fun t r x => pairKernel (u t) (fun y => K t y (t + r) x)) hC
  let v (t r : ℝ) (x : Torus2) := pairKernel (u t) (fun y => q t y (t + r) x)
  have hLSC : LowerSemicontinuousWithinAt
      (fun t => covHolderNormOf (D t) (-κ) cap (v t)) (Iio T) T := by
    refine covHolderNormOf_lsc_left_internal (hPair q hq) fun r hr i x => ?_
    have hLeft := hPair (Q i) (hQ i) r hr x
    change Tendsto (fun t => D t r i (v t r) x) _ (𝓝 (D T r i (v T r) x))
    rw [show D T r i (v T r) x = _ from (hEq T ⟨hT, le_rfl⟩).2 r hr i x]
    refine hLeft.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact ((hEq t ⟨ht.1, ht.2.le⟩).2 r hr i x).symm
  apply runningIocSup_tendsto_left_internal hT
  intro c hcg
  rw [(hEq T ⟨hT, le_rfl⟩).1] at hcg
  filter_upwards [Ioo_mem_nhdsLT hT, hLSC c hcg] with t ht hct
  rwa [(hEq t ⟨ht.1, ht.2.le⟩).1]

/-- Internal (#100; H4). The outgoing connection test exhausts its left endpoint on a smooth
continuation. -/
theorem linearConnTest_tendsto_left_internal (S : YMHSetting n 𝔤 V)
    {ϰ cap T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hT : 0 < T) (hTcap : T ≤ cap)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 (2 * cap)) B)
    {U : ℝ → TestDual Conn} (hU : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) U) :
    Tendsto (fun t => linearConnTest S ϰ cap t B U) (𝓝[<] T)
      (𝓝 (linearConnTest S ϰ cap T B U)) := by
  have hc := hT.trans_le hTcap
  have hLong := add_pos hT hc
  have hB' : IsYMFlowOn S (Ioc 0 (T + cap)) B :=
    hB.mono (Ioc_subset_Ioc_right (by linarith))
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hLong hB').1
  have hU' : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) U :=
    ⟨fun t ht => hU.1 t (Icc_subset_Icc_right hTcap ht), fun t ht =>
      (hU.2 t (Icc_subset_Icc_right hTcap ht)).mono_left
        (nhdsWithin_mono t (Icc_subset_Icc_right hTcap))⟩
  unfold linearConnTest
  refine runningNorm_tendsto_left_of_pairKernel_internal hκ (by linarith) hT hU' hq.1
    (positiveGapSmooth_terminal_word_internal (oneFormAct S.bracket) S hLong hB' hq.1)
    (D := fun t r i => covDOneForm S.bracket (B (t + r)) i) ?_
  intro t ht
  exact covHolderNormConn_eq_of_pairKernel_internal S hκ hκ' ht.1 hc
    (by linarith [ht.2]) hB' hq (hU'.1 _ (Ioc_subset_Icc_self ht))

/-- Internal (#100; H4). The outgoing Higgs test exhausts its left endpoint on a smooth
continuation. -/
theorem linearHiggsTest_tendsto_left_internal (S : YMHSetting n 𝔤 V)
    {ϰ cap T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hT : 0 < T) (hTcap : T ≤ cap)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 (2 * cap)) B)
    {Z : ℝ → TestDual V} (hZ : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 cap) Z) :
    Tendsto (fun t => linearHiggsTest S ϰ cap t B Z) (𝓝[<] T)
      (𝓝 (linearHiggsTest S ϰ cap T B Z)) := by
  have hc := hT.trans_le hTcap
  have hLong := add_pos hT hc
  have hB' : IsYMFlowOn S (Ioc 0 (T + cap)) B :=
    hB.mono (Ioc_subset_Ioc_right (by linarith))
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hLong hB').1
  have hZ' : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Z :=
    ⟨fun t ht => hZ.1 t (Icc_subset_Icc_right hTcap ht), fun t ht =>
      (hZ.2 t (Icc_subset_Icc_right hTcap ht)).mono_left
        (nhdsWithin_mono t (Icc_subset_Icc_right hTcap))⟩
  unfold linearHiggsTest
  refine runningNorm_tendsto_left_of_pairKernel_internal hκ (by linarith) hT hZ' hp.1
    (contDiffOn_higgsTerminalGradientKernel S hLong hB' hp)
    (D := fun t r i => covD (higgsAct S) (B (t + r)) i) ?_
  intro t ht
  exact covHolderNormHiggs_eq_of_pairKernel_internal S hκ hκ' ht.1 hc
    (by linarith [ht.2]) hB' hp (hZ'.1 _ (Ioc_subset_Icc_self ht))

/-- Internal (#100; H4). Both fixed-reference running tests converge to their closed endpoint. -/
theorem linearTests_tendsto_left_internal (S : YMHSetting n 𝔤 V)
    {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise}
    {U : ℝ → TestDual Conn} {Z : ℝ → TestDual V}
    (hPrep : IsPrepared S ϰ cap z d)
    (hBext : IsInitialClassFlow S (kappaOf ϰ) (2 * cap) d.A₀ Bext)
    (hLimit : IsLinearLimit ϰ cap χ ρ d.q d.p w U Z)
    (T : ℝ) (hT : 0 < T) (hTcap : T ≤ cap) :
    Tendsto (fun s => max (linearConnTest S ϰ cap s Bext U)
        (linearHiggsTest S ϰ cap s Bext Z)) (𝓝[<] T)
      (𝓝 (max (linearConnTest S ϰ cap T Bext U) (linearHiggsTest S ϰ cap T Bext Z))) := by
  obtain ⟨hκ, hκ', _⟩ := hPrep.exponents_internal
  exact (linearConnTest_tendsto_left_internal S hκ hκ' hT hTcap hBext.1.2.1 hLimit.1).max
    (linearHiggsTest_tendsto_left_internal S hκ hκ' hT hTcap hBext.1.2.1 hLimit.2.2.1)

/-- Internal (#100; H4). The ordinary certificate is downward-closed and attains its
positive supremum. The outgoing tests use a background defined through twice the cap. -/
@[expose] def certifiedAt_mono_and_closed_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V}
    {d : Prepared S} {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise},
    0 < cap → (cap : ℝ) ≤ 1 / 128 →
    χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass → IsPrepared S ϰ cap z d →
    EqOn Bext d.B (Ioc 0 (cap : ℝ)) →
    IsInitialClassFlow S (kappaOf ϰ) (2 * cap) d.A₀ Bext →
    explicitLocalEvent S ϰ cap χ ρ d w ∨
      (sizeAt S ϰ cap χ ρ d w < ⊤ ∧
        ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p w U Z ∧
          let D := fun m => makeEnhancedData S d.B ϰ cap (yKernel d.p' d.p) χ ρ m
            (cutoffEnhancedAnsatz S d.B cap χ ρ d.q d.p w m)
          Tendsto (fun mm : ℕ × ℕ => enhancedDataDistance S d.B ϰ cap (D mm.1) (D mm.2))
            atTop (𝓝 0)) →
    (∀ T T' : ℝ≥0, 0 < T' → T' ≤ T → T ≤ cap →
      certifiedAt S ϰ cap T χ ρ d Bext w → certifiedAt S ϰ cap T' χ ρ d Bext w) ∧
    (let τ := ordinaryLifetime S ϰ cap χ ρ d Bext w
     0 < τ → certifiedAt S ϰ cap τ χ ρ d Bext w)

/-- Internal (#100; H4). Within the size restriction range, a finite cap size and cap
convergence give both certificate conclusions. -/
theorem certifiedAt_mono_and_closed_of_finite_cap_internal (S : YMHSetting n 𝔤 V)
    {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {z : Split 𝔤 V}
    {d : Prepared S} {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise}
    (hcap : (cap : ℝ) ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass)
    (hPrep : IsPrepared S ϰ cap z d)
    (hBext : IsInitialClassFlow S (kappaOf ϰ) (2 * cap) d.A₀ Bext)
    (hEvent : explicitLocalEvent S ϰ cap χ ρ d w ∨
      (sizeAt S ϰ cap χ ρ d w < ⊤ ∧
        ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p w U Z ∧
          Tendsto (distanceAt S ϰ cap χ ρ d w) atTop (𝓝 0))) :
    (∀ T T' : ℝ≥0, 0 < T' → T' ≤ T → T ≤ cap →
      certifiedAt S ϰ cap T χ ρ d Bext w → certifiedAt S ϰ cap T' χ ρ d Bext w) ∧
    (let τ := ordinaryLifetime S ϰ cap χ ρ d Bext w
     0 < τ → certifiedAt S ϰ cap τ χ ρ d Bext w) := by
  obtain ⟨hκ, hκ', hθ⟩ := hPrep.exponents_internal
  refine ⟨fun _ _ hT' hTT' hTcap => ?_, ?_⟩
  · exact certifiedAt_downward_of_data_restrict_internal S
      (enhancedData_size_distance_restrict_internal_thm S) d Bext w hκ hθ hT' hTT' hTcap hcap hχ
  · have hData : sizeAt S ϰ cap χ ρ d w < ⊤ ∧
        ∃ U Z, IsLinearLimit ϰ cap χ ρ d.q d.p w U Z ∧
          Tendsto (distanceAt S ϰ cap χ ρ d w) atTop (𝓝 0) := by
      rcases hEvent with ⟨hSize, hCauchy, U, Z, hLimit⟩ | hData
      · exact ⟨hSize.trans_lt ENNReal.ofReal_lt_top, U, Z, hLimit, hCauchy⟩
      · exact hData
    obtain ⟨hSize, U, Z, hLimit, hCauchy⟩ := hData
    exact ordinaryLifetime_attained_of_cap_internal_thm S d Bext w U Z hκ hκ' hθ hcap hχ hSize
      hCauchy hLimit (linearTests_tendsto_left_internal S hPrep hBext hLimit)

/-- Internal (#100; H4). The ordinary certificate restricts and attains its positive lifetime
on the prepared short cap with the continued background. -/
theorem certifiedAt_mono_and_closed_internal_thm (S : YMHSetting n 𝔤 V) :
    certifiedAt_mono_and_closed_internal S := by
  intro ϰ cap χ ρ z d Bext w _hPos hCap hχ _hρ hPrep _hEq hBext hEvent
  exact certifiedAt_mono_and_closed_of_finite_cap_internal S hCap hχ hPrep hBext hEvent

end YangMillsGlobal

end
