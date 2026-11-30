/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCertificateMeasurability

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.HiggsDerivativeClosedRows
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Concrete norm tests for ordinary restart certificates -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

section Propagation

/-- Internal (#100; H13 concrete). Restrict continuity to a fixed lag and point. -/
private theorem continuousOn_box_slice_internal {E : Type*} [TopologicalSpace E]
    {a b R : ℝ} (hR : 0 < R) (x : Torus2)
    {f : ℝ → ℝ → Torus2 → E}
    (hf : Continuous fun p : (Icc a b × Icc R (2 * R)) × Torus2 =>
      f p.1.1 p.1.2 p.2) : ContinuousOn (fun t => f t (2 * R) x) (Icc a b) := by
  let r : Icc R (2 * R) := ⟨2 * R, by constructor <;> linarith⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.comp ((continuous_id.prodMk (continuous_const (y := r))).prodMk
    (continuous_const (y := x)))

/-- Internal (#100; H13 concrete). A constant positive-time kernel integral equals the tested source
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

/-- Internal (#100; H13 concrete). A smooth closed slab has bounded curvature and divergence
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

/-- Internal (#100; H13 concrete). The outgoing Higgs norm is computed by the physical heat kernel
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

/-- Internal (#100; H13 concrete). The positive-gap slab permits terminal differentiation. -/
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

/-- Internal (#100; H13 concrete). A terminal covariant derivative of a smooth outgoing kernel is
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

/-- Internal (#100; H13 concrete). Positive-time restart gives the integral of the terminal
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

/-- Internal (#100; H13 concrete). The outgoing connection norm uses the paired kernel and its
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

end Propagation

section Observations

variable {M E : Type*} [mM : MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H13 concrete). A moving kernel is paired by finite Fourier observations. -/
private noncomputable def certificatePair (K : Torus2 → E →L[ℝ] E) (u : TestDual E) : E :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, ∑ j, (limsup (fun m => ∑ k ∈ fourierBox m, (2 * Real.pi)⁻¹ ^ 2 *
    ((∫ y, (trigCos k : Torus2 → ℝ) y * inner ℝ (e j) (K y (e i))) *
        inner ℝ (u (trigCos k)) (e i) +
      (∫ y, (trigSin k : Torus2 → ℝ) y * inner ℝ (e j) (K y (e i))) *
        inner ℝ (u (trigSin k)) (e i))) atTop) • e j

/-- Internal (#100; H13 concrete). The moving kernel formula agrees with the tested pairing. -/
private theorem certificatePair_eq {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) {u : TestDual E} (hu : IsDistribution u) :
    certificatePair K u = pairKernel u K := by
  rw [pairKernel_eq_sum_pairKernelEntry u (fun _ : Unit => K) ()]
  unfold certificatePair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let φ := pairKernelMatrixTest K hK i j
  let x : TestedWienerPath E := fun z => inner ℝ (u z.2.1) z.2.2
  have he : fourierTestedEval (fun _ : Unit => φ) 0 (stdOrthonormalBasis ℝ E i) ((), x) =
      inner ℝ (u φ) (stdOrthonormalBasis ℝ E i) := fourierTestedEval_eq hu (fun _ => rfl)
  have hφ : pairKernelEntry (fun _ : Unit => K) i j () = φ := by
    unfold pairKernelEntry
    exact dite_eq_left φ.property
  rw [hφ]
  exact congrArg (fun a : ℝ => a • stdOrthonormalBasis ℝ E j) he

/-- Internal (#100; H13 concrete). The Fourier kernel formula is measurable on all inputs. -/
private theorem measurable_certificatePair {K : M → Torus2 → E →L[ℝ] E} {u : M → TestDual E}
    (hK : Measurable[_, borel (E →L[ℝ] E)] (fun z : M × Torus2 => K z.1 z.2))
    (hu : ∀ φ, Measurable[mM, borel E] (fun z => u z φ)) :
    Measurable[mM, borel E] (fun z => certificatePair (K z) (u z)) := by
  borelize E
  borelize (E →L[ℝ] E)
  unfold certificatePair
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  let e := stdOrthonormalBasis ℝ E
  have hEntry : Measurable[mM.prod (inferInstance : MeasurableSpace Torus2), borel ℝ]
      (fun z : M × Torus2 => inner ℝ (e j) (K z.1 z.2 (e i))) :=
    (continuous_const.inner (ContinuousLinearMap.apply ℝ E (e i)).continuous).measurable.comp hK
  have hCoeff {f : Torus2 → ℝ} (hf : Continuous f) :
      Measurable[mM, borel ℝ] (fun z => ∫ y, f y * inner ℝ (e j) (K z y (e i))) :=
    (((hf.measurable.comp measurable_snd).mul hEntry).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Torus2))).measurable
  have hInner (φ : testFunctions) :
      Measurable[mM, borel ℝ] (fun z => inner ℝ (u z φ) (e i)) :=
    (continuous_id.inner continuous_const).measurable.comp (hu φ)
  apply Measurable.smul_const
  apply Measurable.limsup
  intro m
  refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
  exact ((hCoeff (continuous_testFunction (trigCos k))).mul (hInner (trigCos k))).add
    ((hCoeff (continuous_testFunction (trigSin k))).mul (hInner (trigSin k)))

end Observations

section TerminalDerivatives

variable {M E : Type*} [mM : MeasurableSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- Internal (#100; H13 concrete). Measurable difference quotients model a torus derivative
where the lift is differentiable. -/
private theorem exists_certificatePartial (F : M → Torus2 → E)
    (hF : ∀ x, Measurable[mM, borel E] (fun b => F b x)) (i : Fin 2) (x : Torus2) :
    ∃ G : M → E, Measurable[mM, borel E] G ∧
      ∀ b, Differentiable ℝ (F b ∘ torusProj) → G b = torusPartial i (F b) x := by
  borelize E
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let w : Fin 2 → ℝ := Pi.single i 1
  let step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let D (k : ℕ) (b : M × TestedWienerPath Unit) :=
    (step k)⁻¹ • (F b.1 (torusProj (ξ + step k • w)) - F b.1 (torusProj ξ))
  refine ⟨fun b => restartLimitKernel D (b, 0), ?_, ?_⟩
  · exact (measurable_restartLimitKernel fun k =>
      (((hF _).sub (hF _)).const_smul (step k)⁻¹).comp measurable_fst).comp
        (measurable_id.prodMk measurable_const)
  · intro b hb
    apply restartLimitKernel_eq_of_tendsto
    have hstep : Tendsto step atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => mem_compl_singleton_iff.mpr
          (show 0 < step k by dsimp [step]; positivity).ne'⟩
    have hline : HasDerivAt (fun t : ℝ => ξ + t • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ξ
    have hspace : HasFDerivAt (F b ∘ torusProj)
        (fderiv ℝ (F b ∘ torusProj) ξ) (ξ + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using (hb ξ).hasFDerivAt
    rw [torusPartial_torusProj (hb ξ)]
    simpa only [D, zero_add, slope_def_field, sub_zero, Function.comp_def, zero_smul,
      add_zero] using
      (hspace.comp_hasDerivAt 0 hline).tendsto_slope_zero.comp hstep

end TerminalDerivatives

section KernelObservations

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H13 concrete). A spatial derivative of the measurable kernel
has a measurable observation at each terminal point. -/
private theorem exists_certificateGradient (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : X → ℝ → Torus2 → Conn) (K : X → Kernel E)
    (hB : Measurable[_, borel Conn] (fun z : X × ℝ × Torus2 => B z.1 z.2.1 z.2.2))
    (hK : Measurable[_, borel (E →L[ℝ] E)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (i : Fin 2) (t s : ℝ) (x : Torus2) :
    ∃ Q : X → Torus2 → E →L[ℝ] E,
      Measurable[_, borel (E →L[ℝ] E)] (fun z : X × Torus2 => Q z.1 z.2) ∧
      ∀ b y, Differentiable ℝ (K b t y s ∘ torusProj) →
        Q b y = covariantDerivativeKernelWord act (B b s) (K b t y s) [i] x := by
  borelize (E →L[ℝ] E)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F (z : X × Torus2) := K z.1 t z.2 s
  have hF (u : Torus2) : Measurable[_, borel (E →L[ℝ] E)] (fun z : X × Torus2 => F z u) :=
    hK.comp (measurable_fst.prodMk (measurable_const.prodMk
      (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
  obtain ⟨D, hD, hDEq⟩ := exists_certificatePartial F hF i x
  let C (b : X) := act.toContinuousBilinearMap (B b s x i)
  have hC : Measurable[mX, borel (E →L[ℝ] E)] C := by
    borelize Conn
    have hpr := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous
    exact (act.toContinuousBilinearMap.continuous.comp hpr).measurable.comp
      (hB.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  refine ⟨fun b y => D (b, y) + (C b).comp (F (b, y) x), ?_, ?_⟩
  · exact hD.add ((continuous_fst.clm_comp continuous_snd).measurable.comp
      ((hC.comp measurable_fst).prodMk (hF x)))
  · intro b y hd
    change D (b, y) + (C b).comp (F (b, y) x) = _
    rw [hDEq (b, y) hd]
    rfl

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; H13 concrete). A positive-gap kernel has smooth spatial slices
in both variables, including at the terminal face of the time slab. -/
private theorem certificateKernel_slices {K : Kernel E} {H t s : ℝ}
    (hK : Proofs.IsPositiveGapSmooth K H) (ht : 0 < t) (hts : t < s) (hs : s ≤ H) :
    (∀ x, ContDiff ℝ (⊤ : ℕ∞) ((fun y => K t y s x) ∘ torusProj)) ∧
      ∀ y, ContDiff ℝ (⊤ : ℕ∞) (K t y s ∘ torusProj) := by
  constructor
  · intro x
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hK.comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨ht, hts, hs⟩)
  · intro y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hK.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨ht, hts, hs⟩)

end KernelObservations

section DenseObservations

/-- Internal (#100; H13 concrete). A nondegenerate real interval has dense rational points,
including when one endpoint is irrational. -/
private theorem dense_rat_Icc {a b : ℝ} (hab : a < b) :
    Dense {s : Icc a b | ∃ q : ℚ, (q : ℝ) = s} := by
  intro s
  rw [closure_subtype]
  have h := Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen
    (s := Ioo a b) isOpen_Ioo
  have hs : Ioo a b ⊆ closure
      ((↑) '' {s : Icc a b | ∃ q : ℚ, (q : ℝ) = s} : Set ℝ) :=
    h.trans (closure_mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, Ioo_subset_Icc_self hq⟩, ⟨q, rfl⟩, rfl⟩))
  exact (closure_minimal hs isClosed_closure) ((closure_Ioo hab.ne).symm ▸ s.2)

/-- Internal (#100; H13 concrete). Use absolute rational source times and lags in the slab. -/
private noncomputable def rationalSlabSup {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α]
    (T H : ℝ) (f : ℝ → ℝ → α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ q : ℚ, ⨆ r : ℚ, ⨆ j : ℕ,
    if (q : ℝ) ∈ Ioc 0 T ∧ (r : ℝ) ∈ Ioc 0 H
    then f q r (TopologicalSpace.denseSeq α j) else 0

/-- Internal (#100; H13 concrete). The rational supremum only reads the indicated slab. -/
private theorem rationalSlabSup_congr {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α]
    {T H : ℝ} {f g : ℝ → ℝ → α → ℝ≥0∞}
    (he : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, f t s x = g t s x) :
    rationalSlabSup T H f = rationalSlabSup T H g := by
  unfold rationalSlabSup
  refine iSup_congr fun q => iSup_congr fun r => iSup_congr fun j => ?_
  split_ifs with h
  · exact he q h.1 r h.2 _
  · rfl

/-- Internal (#100; H13 concrete). The moving upper lag bound is a measurable guard. -/
private theorem measurable_rationalSlabSup {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] [mM : MeasurableSpace M]
    (T : ℝ) {H : M → ℝ} (hH : Measurable[mM, borel ℝ] H)
    {f : M → ℝ → ℝ → α → ℝ≥0∞}
    (hf : ∀ t s x, Measurable[mM, borel ℝ≥0∞] (fun b => f b t s x)) :
    Measurable[mM, borel ℝ≥0∞] (fun b => rationalSlabSup T (H b) (f b)) := by
  classical
  refine Measurable.iSup fun q => Measurable.iSup fun r => Measurable.iSup fun j => ?_
  by_cases h : (q : ℝ) ∈ Ioc 0 T ∧ 0 < (r : ℝ)
  · simpa only [mem_Ioc, h.1, h.2, true_and] using
      (hf q r (TopologicalSpace.denseSeq α j)).ite
        (measurableSet_le measurable_const hH) measurable_const
  · have he (b : M) : ¬ ((q : ℝ) ∈ Ioc 0 T ∧ (r : ℝ) ∈ Ioc 0 (H b)) :=
      fun hh => h ⟨hh.1, hh.2.1⟩
    simp only [he]
    exact measurable_const

/-- Internal (#100; H13 concrete). Positive-box continuity makes the rational slab supremum
exact at every point of the closed terminal faces. -/
private theorem rationalSlabSup_eq {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {T H : ℝ} {f : ℝ → ℝ → α → ℝ≥0∞}
    (hf : ∀ {a R : ℝ}, 0 < a → a ≤ T → 0 < R → 2 * R ≤ H →
      Continuous (fun p : (Icc a T × Icc R (2 * R)) × α => f p.1.1 p.1.2 p.2)) :
    rationalSlabSup T H f = ⨆ t ∈ Ioc 0 T, ⨆ s ∈ Ioc 0 H, ⨆ x, f t s x := by
  classical
  apply le_antisymm
  · refine iSup_le fun q => iSup_le fun r => iSup_le fun j => ?_
    split_ifs with h
    · exact le_iSup₂_of_le (q : ℝ) h.1 (le_iSup₂_of_le (r : ℝ) h.2 (le_iSup _ _))
    · exact zero_le
  · refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun x => ?_
    let a := t / 2
    let R := min (3 * s / 4) (H / 2)
    have ha : 0 < a := half_pos ht.1
    have hat : a < t := half_lt_self ht.1
    have hR : 0 < R := lt_min (by linarith [hs.1]) (half_pos (hs.1.trans_le hs.2))
    have hRs : R ≤ s := (min_le_left ..).trans (by linarith [hs.1])
    have hsR : s ≤ 2 * R := by
      by_cases h : 3 * s / 4 ≤ H / 2
      · dsimp only [R]; rw [min_eq_left h]; linarith [hs.1]
      · dsimp only [R]; rw [min_eq_right (le_of_not_ge h)]; linarith [hs.2]
    have hRH : 2 * R ≤ H := by linarith [min_le_right (3 * s / 4) (H / 2)]
    let D : Set ((Icc a T × Icc R (2 * R)) × α) :=
      ({u : Icc a T | ∃ q : ℚ, (q : ℝ) = u} ×ˢ
        {v : Icc R (2 * R) | ∃ r : ℚ, (r : ℝ) = v}) ×ˢ
        range (TopologicalSpace.denseSeq α)
    have hDense : Dense D :=
      ((dense_rat_Icc (hat.trans_le ht.2)).prod
        (dense_rat_Icc (by linarith))).prod (TopologicalSpace.denseRange_denseSeq α)
    let S := {p : (Icc a T × Icc R (2 * R)) × α |
      f p.1.1 p.1.2 p.2 ≤ rationalSlabSup T H f}
    have hClosed : IsClosed S := isClosed_le (hf ha (hat.le.trans ht.2) hR hRH) continuous_const
    have hDS : D ⊆ S := by
      rintro ⟨⟨u, v⟩, _⟩ ⟨⟨⟨q, hq⟩, ⟨r, hr⟩⟩, ⟨j, rfl⟩⟩
      have hu : (q : ℝ) ∈ Ioc 0 T := hq ▸ ⟨ha.trans_le u.2.1, u.2.2⟩
      have hv : (r : ℝ) ∈ Ioc 0 H := hr ▸ ⟨hR.trans_le v.2.1, v.2.2.trans hRH⟩
      change f u v _ ≤ _
      rw [← hq, ← hr]
      exact le_iSup_of_le q (le_iSup_of_le r (le_iSup_of_le j
        ((ite_eq_left ⟨hu, hv⟩).symm.le)))
    exact closure_minimal hDS hClosed (hDense ((⟨t, hat.le, ht.2⟩, ⟨s, hRs, hsR⟩), x))

end DenseObservations

section RunningObservations

variable {E : Type*} [NormedAddCommGroup E]

/-- Internal (#100; H13 concrete). The two spatial maxima for the covariant gradient
are represented by independent dense spatial coordinates at the same lag. -/
private noncomputable def rationalOutgoingNorm (κ T H : ℝ)
    (v : ℝ → ℝ → Torus2 → E) (g : Fin 2 → ℝ → ℝ → Torus2 → E) : ℝ≥0∞ :=
  max (rationalSlabSup T H (fun t s x => ENNReal.ofReal (min (s ^ (κ / 2)) 1) * ‖v t s x‖ₑ))
    (rationalSlabSup T H (fun t s (x : Torus2 × Torus2) =>
      ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1) * (‖g 0 t s x.1‖ₑ + ‖g 1 t s x.2‖ₑ)))

/-- Internal (#100; H13 concrete). The countable observation formula equals the
frozen running covariant norm for continuous positive-box evaluations. -/
private theorem rationalOutgoingNorm_eq {κ T H : ℝ}
    {v : ℝ → ℝ → Torus2 → E} {g : Fin 2 → ℝ → ℝ → Torus2 → E}
    {D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hv : ∀ {a R : ℝ}, 0 < a → a ≤ T → 0 < R → 2 * R ≤ H →
      Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 => v p.1.1 p.1.2 p.2))
    (hg : ∀ i {a R : ℝ}, 0 < a → a ≤ T → 0 < R → 2 * R ≤ H →
      Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 => g i p.1.1 p.1.2 p.2))
    (he : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ i x, g i t s x = D t s i (v t s) x) :
    rationalOutgoingNorm κ T H v g = ⨆ t ∈ Ioc 0 T, covHolderNormOf (D t) (-κ) H (v t) := by
  have hw {a R : ℝ} (hR : 0 < R) (p : ℝ) :
      Continuous (fun z : (Icc a T × Icc R (2 * R)) × Torus2 =>
        min ((z.1.2 : ℝ) ^ p) 1) :=
    (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).rpow_const
      (fun z => Or.inl (hR.trans_le z.1.2.2.1).ne')).min continuous_const)
  have h₀ := rationalSlabSup_eq (f := fun t s x => ENNReal.ofReal (min (s ^ (κ / 2)) 1) *
      ‖v t s x‖ₑ) (T := T) (H := H) (fun {_ _} ha haT hR hRH =>
    (ENNReal.continuous_ofReal.comp (hw hR _)).ennreal_mul (hv ha haT hR hRH).enorm
      (fun _ => Or.inr enorm_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top))
  have h₁ := rationalSlabSup_eq
    (f := fun t s (x : Torus2 × Torus2) => ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1) *
      (‖g 0 t s x.1‖ₑ + ‖g 1 t s x.2‖ₑ)) (T := T) (H := H) (fun {a R} ha haT hR hRH => by
    let Q := (Icc a T × Icc R (2 * R)) × (Torus2 × Torus2)
    have hL : Continuous (fun p : Q => (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hR' : Continuous (fun p : Q => (p.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (ENNReal.continuous_ofReal.comp ((hw hR _).comp hL)).ennreal_mul
      (((hg 0 ha haT hR hRH).comp hL).enorm.add (((hg 1 ha haT hR hRH).comp hR').enorm))
      (fun _ => Or.inr (ENNReal.add_ne_top.mpr ⟨enorm_ne_top, enorm_ne_top⟩))
      (fun _ => Or.inr ENNReal.ofReal_ne_top))
  unfold rationalOutgoingNorm covHolderNormOf
  rw [h₀, h₁]
  simp only [neg_neg, iSup_sup_eq]
  apply congrArg₂ (· ⊔ ·)
  · refine iSup_congr fun t => iSup_congr fun _ => iSup_congr fun s => iSup_congr fun _ => ?_
    rw [ENNReal.mul_iSup]
  · refine iSup_congr fun t => iSup_congr fun ht => iSup_congr fun s => iSup_congr fun hs => ?_
    simp only [he t ht s hs, Fin.sum_univ_two]
    rw [ENNReal.iSup_add, iSup_prod, ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    rw [ENNReal.add_iSup, ENNReal.mul_iSup]

end RunningObservations

section MeasuredOutgoing

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "XP" => (X × TestedWienerPath Noise)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

omit [FiniteDimensional ℝ V] in
/-- Internal (#100; H13 concrete). Jointly measurable kernel coefficients and causal tested
data yield a measurable running norm from the rational value and gradient observations. -/
private theorem exists_measurable_outgoingObservation (κ : ℝ)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn) (K : X → Kernel E)
    (hB : Measurable[_, borel Conn] (fun z : X × ℝ × Torus2 => B z.1 z.2.1 z.2.2))
    (hK : Measurable[_, borel (E →L[ℝ] E)] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hSmooth : ∀ b, Proofs.IsPositiveGapSmooth (K b) (2 * (cap b : ℝ)))
    (hGrad : ∀ b i, Proofs.IsPositiveGapSmooth
      (fun t y s => covariantDerivativeKernelWord act (B b s) (K b t y s) [i])
      (2 * (cap b : ℝ)))
    (u : ℝ≥0 → XP → TestDual E)
    (hu : ∀ t φ, Measurable[mXP, borel E] (fun z => u t z φ))
    (hCausal : ∀ b x x' (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
      u t (b, x) = u t (b, x')) :
    ∃ N : ℝ≥0 → XP → ℝ≥0∞,
      (∀ T, Measurable[mXP, borel ℝ≥0∞] (N T)) ∧
      (∀ b x x' (T : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
        N T (b, x) = N T (b, x')) ∧
      ∀ b x T (v : ℝ → TestDual E), T ≤ cap b →
        (∀ t ∈ Ioc 0 (T : ℝ), IsDistribution (v t) ∧ u (Real.toNNReal t) (b, x) = v t) →
        N T (b, x) = rationalOutgoingNorm κ T (cap b)
          (fun t s z => pairKernel (v t) (fun y => K b t y (t + s) z))
          (fun i t s z => pairKernel (v t) (fun y =>
            covariantDerivativeKernelWord act (B b (t + s)) (K b t y (t + s)) [i] z)) := by
  choose Q hQm hQeq using exists_certificateGradient act B K hB hK
  let f (z : XP) (t s : ℝ) (x : Torus2) :=
    certificatePair (fun y => K z.1 t y (t + s) x) (u (Real.toNNReal t) z)
  let g (z : XP) (i : Fin 2) (t s : ℝ) (x : Torus2) :=
    certificatePair (Q i t (t + s) x z.1) (u (Real.toNNReal t) z)
  have hf (t s : ℝ) (x : Torus2) : Measurable[mXP, borel E] (fun z => f z t s x) := by
    apply measurable_certificatePair _ (hu _)
    exact hK.comp (measurable_fst.fst.prodMk (measurable_const.prodMk
      (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
  have hg (i : Fin 2) (t s : ℝ) (x : Torus2) : Measurable[mXP, borel E] (fun z => g z i t s x) :=
    measurable_certificatePair ((hQm i t (t + s) x).comp
      (measurable_fst.fst.prodMk measurable_snd)) (hu _)
  refine ⟨fun T z => rationalOutgoingNorm κ T (cap z.1) (f z) (g z), ?_, ?_, ?_⟩
  · intro T
    borelize E
    have h := (measurable_coe_nnreal_real.comp hcap).comp
      (measurable_fst : Measurable[mXP, mX] (Prod.fst : XP → X))
    exact (measurable_rationalSlabSup T h (fun t s x => measurable_const.mul (hf t s x).enorm)).max
      (measurable_rationalSlabSup T h (fun t s (x : Torus2 × Torus2) =>
        measurable_const.mul ((hg 0 t s x.1).enorm.add (hg 1 t s x.2).enorm)))
  · intro b x x' T hxx
    have he (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) :
        u (Real.toNNReal t) (b, x) = u (Real.toNNReal t) (b, x') := by
      apply hCausal
      intro i hi
      exact hxx i (hi.trans (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    apply congrArg₂ max
    · exact rationalSlabSup_congr fun t ht _ _ _ => by simp only [f, he t ht]
    · exact rationalSlabSup_congr fun t ht _ _ _ => by simp only [g, he t ht]
  · intro b x T v hT hv
    have hEnd (t s : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) (hs : s ∈ Ioc 0 (cap b : ℝ)) :
        t + s ≤ 2 * (cap b : ℝ) := by
      linarith [ht.2.trans (NNReal.coe_le_coe.mpr hT), hs.2]
    apply congrArg₂ max
    · apply rationalSlabSup_congr
      intro t ht s hs z
      rw [show f (b, x) t s z = _ from
        (congrArg (certificatePair _) (hv t ht).2).trans
          (certificatePair_eq ((certificateKernel_slices (hSmooth b) ht.1
            (lt_add_of_pos_right _ hs.1) (hEnd t s ht hs)).1 z) (hv t ht).1)]
    · apply rationalSlabSup_congr
      intro t ht s hs z
      have hEq (i : Fin 2) (z : Torus2) :
          g (b, x) i t s z = pairKernel (v t) (fun y =>
            covariantDerivativeKernelWord act (B b (t + s)) (K b t y (t + s)) [i] z) := by
        have hs' := lt_add_of_pos_right t hs.1
        have hDiff := (certificateKernel_slices (hSmooth b) ht.1 hs' (hEnd t s ht hs)).2
        have hQ : Q i t (t + s) z b = _ :=
          funext fun y => hQeq i t (t + s) z b y ((hDiff y).differentiable (by simp))
        change certificatePair (Q i t (t + s) z b) (u (Real.toNNReal t) (b, x)) = _
        rw [(hv t ht).2, hQ]
        exact certificatePair_eq
          ((certificateKernel_slices (hGrad b i) ht.1 hs' (hEnd t s ht hs)).1 z) (hv t ht).1
      rw [hEq 0, hEq 1]

end MeasuredOutgoing

section LinearTests

variable {X : Type*} [mX : MeasurableSpace X]

local notation "XP" => (X × TestedWienerPath Noise)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

/-- Internal (#100; H13 concrete). A kernel and its gradient use the same positive-gap box. -/
private theorem certificateOutgoingNorm_eq_of_kernels
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {κ T H L : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hL : T + H ≤ L)
    {K : Kernel E} {Q : Fin 2 → Kernel E}
    (hK : Proofs.IsPositiveGapSmooth K L) (hQ : ∀ i, Proofs.IsPositiveGapSmooth (Q i) L)
    {u : ℝ → TestDual E} (hu : IsContNegHolderOn (-κ) (Icc 0 T) u)
    {D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (he : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ i x,
      pairKernel (u t) (fun y => Q i t y (t + s) x) =
        D t s i (fun z => pairKernel (u t) (fun y => K t y (t + s) z)) x) :
    rationalOutgoingNorm κ T H
      (fun t s x => pairKernel (u t) (fun y => K t y (t + s) x))
      (fun i t s x => pairKernel (u t) (fun y => Q i t y (t + s) x)) =
      ⨆ t ∈ Ioc 0 T, covHolderNormOf (D t) (-κ) H
        (fun s x => pairKernel (u t) (fun y => K t y (t + s) x)) := by
  have hCut {J : Kernel E} (hj : Proofs.IsPositiveGapSmooth J L) :
      Proofs.IsPositiveGapSmooth J (T + H) := hj.mono fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans hL⟩
  exact rationalOutgoingNorm_eq
    (fun {_ _} ha haT hR hRH =>
      continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁ ha haT hR hRH (hCut hK) hu)
    (fun i {_ _} ha haT hR hRH =>
      continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁ ha haT hR hRH (hCut (hQ i)) hu) he

/-- Internal (#100; H13 concrete). The continued heat kernels give measurable, causal
outgoing tests of tested data. They agree with both frozen norms on continuous
negative Hölder traces that agree with the tested data at the observation times. -/
theorem exists_measurable_causal_certificateLinearTests_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hPos : ∀ b, 0 < cap b) (B : X → ℝ → Torus2 → Conn)
    (hB : ∀ b, IsYMFlowOn S (Ioc 0 (2 * (cap b : ℝ))) (B b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (A : ℝ≥0 → XP → TestDual Conn) (H : ℝ≥0 → XP → TestDual V)
    (hMeas : ∀ t φ, Measurable[mXP, borel Conn] (fun p => A t p φ) ∧
      Measurable[mXP, borel V] (fun p => H t p φ))
    (hCausal : ∀ b x x' (t : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
      A t (b, x) = A t (b, x') ∧ H t (b, x) = H t (b, x')) :
    ∃ NA NH : ℝ≥0 → XP → ℝ≥0∞,
      (∀ T, Measurable[mXP, borel ℝ≥0∞] (NA T) ∧ Measurable[mXP, borel ℝ≥0∞] (NH T)) ∧
      (∀ b x x' (T : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
        NA T (b, x) = NA T (b, x') ∧ NH T (b, x) = NH T (b, x')) ∧
      ∀ b x (T : ℝ≥0) (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V), 0 < T → T ≤ cap b →
        IsContNegHolderOn (-kappaOf ϰ) (Icc 0 (T : ℝ)) U →
        IsContNegHolderOn (-kappaOf ϰ) (Icc 0 (T : ℝ)) Z →
        (∀ t ∈ Ioc 0 (T : ℝ), A (Real.toNNReal t) (b, x) = U t ∧
          H (Real.toNNReal t) (b, x) = Z t) →
        NA T (b, x) = linearConnTest S ϰ (cap b) T (B b) U ∧
        NH T (b, x) = linearHiggsTest S ϰ (cap b) T (B b) Z := by
  let upper (b : X) : ℝ := 2 * (cap b : ℝ)
  have hm : Measurable[mX, borel ℝ] upper := measurable_const.mul
    (measurable_coe_nnreal_real.comp hcap)
  have huPos (b : X) : 0 < upper b := mul_pos (by norm_num) (NNReal.coe_pos.mpr (hPos b))
  obtain ⟨q, p', p, hK, hqm, hpm⟩ :=
    measurable_preparationKernels_internal S upper B hm (fun b => ⟨huPos b, hB b⟩) hBm
  let actC := oneFormAct S.bracket
  let actH := higgsAct S
  have hQ (b : X) : Proofs.IsPositiveGapSmooth (q b) (upper b) := ((hK b).1).1
  have hP (b : X) : Proofs.IsPositiveGapSmooth (p b) (upper b) := ((hK b).2.2).1
  have hQ' (b : X) (i : Fin 2) : Proofs.IsPositiveGapSmooth
      (fun s y t => covariantDerivativeKernelWord actC (B b t) (q b s y t) [i]) (upper b) :=
    positiveGapSmooth_terminal_word_internal actC S (huPos b) (hB b) (hQ b) i
  have hP' (b : X) (i : Fin 2) : Proofs.IsPositiveGapSmooth
      (fun s y t => covariantDerivativeKernelWord actH (B b t) (p b s y t) [i]) (upper b) :=
    positiveGapSmooth_terminal_word_internal actH S (huPos b) (hB b) (hP b) i
  obtain ⟨NA, hNAm, hNAc, hNA⟩ := exists_measurable_outgoingObservation (kappaOf ϰ)
    cap hcap actC B q hBm (hqm q (Or.inl rfl)) hQ hQ' A
    (fun t φ => (hMeas t φ).1) (fun b x x' t hh => (hCausal b x x' t hh).1)
  obtain ⟨NH, hNHm, hNHc, hNH⟩ := exists_measurable_outgoingObservation (kappaOf ϰ)
    cap hcap actH B p hBm hpm hP hP' H
    (fun t φ => (hMeas t φ).2) (fun b x x' t hh => (hCausal b x x' t hh).2)
  refine ⟨NA, NH, fun T => ⟨hNAm T, hNHm T⟩,
    fun b x x' T hh => ⟨hNAc b x x' T hh, hNHc b x x' T hh⟩, ?_⟩
  intro b x T U Z _hT hTC hU hZ he
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hc : 0 < (cap b : ℝ) := NNReal.coe_pos.mpr (hPos b)
  have hTC' : (T : ℝ) ≤ cap b := NNReal.coe_le_coe.mpr hTC
  have hWithin : (T : ℝ) + cap b ≤ upper b := by dsimp [upper]; linarith
  have hEnd (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) : t + cap b ≤ upper b :=
    by linarith [ht.2]
  have hC t (ht : t ∈ Ioc 0 (T : ℝ)) :=
    covHolderNormConn_eq_of_pairKernel_internal S hκ hκ' ht.1 hc (hEnd t ht)
      (hB b) (hK b).1 (hU.1 t (Ioc_subset_Icc_self ht))
  have hH t (ht : t ∈ Ioc 0 (T : ℝ)) :=
    covHolderNormHiggs_eq_of_pairKernel_internal S hκ hκ' ht.1 hc (hEnd t ht)
      (hB b) (hK b).2.2 (hZ.1 t (Ioc_subset_Icc_self ht))
  rw [hNA b x T U hTC (fun t ht => ⟨(hU.1 _ (Ioc_subset_Icc_self ht)).1, (he t ht).1⟩),
    hNH b x T Z hTC (fun t ht => ⟨(hZ.1 _ (Ioc_subset_Icc_self ht)).1, (he t ht).2⟩)]
  constructor
  · refine (certificateOutgoingNorm_eq_of_kernels hκ hκ₁ hWithin (hQ b) (hQ' b) hU
      (D := fun t s i => covDOneForm S.bracket (B b (t + s)) i)
      (fun t ht s hs i y => ((hC t ht).2 s hs i y).symm)).trans ?_
    exact iSup_congr fun t => iSup_congr fun ht => (hC t ht).1.symm
  · refine (certificateOutgoingNorm_eq_of_kernels hκ hκ₁ hWithin (hP b) (hP' b) hZ
      (D := fun t s i => covD (higgsAct S) (B b (t + s)) i)
      (fun t ht s hs i y => ((hH t ht).2 s hs i y).symm)).trans ?_
    exact iSup_congr fun t => iSup_congr fun ht => (hH t ht).1.symm

/-- Internal (#100; H13 concrete). H5 responses yield both outgoing tests on a common
full-measure event at each state and all positive horizons up to the cap. -/
theorem exists_measurable_causal_ordinaryLinearTests_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (Bext : X → ℝ → Torus2 → Conn)
    (hB : ∀ b, IsYMFlowOn S (Ioc 0 (2 * (cap b : ℝ))) (Bext b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bext p.1 p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ NA NH : ℝ≥0 → XP → ℝ≥0∞,
      (∀ T, Measurable[mXP, borel ℝ≥0∞] (NA T) ∧ Measurable[mXP, borel ℝ≥0∞] (NH T)) ∧
      (∀ b x x' (T : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
        NA T (b, x) = NA T (b, x') ∧ NH T (b, x) = NH T (b, x')) ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P,
          (∃ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z) ∧
          ∀ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z →
            ∀ T : ℝ≥0, 0 < T → T ≤ cap b →
              NA T (b, testedWienerPath W sample) = linearConnTest S ϰ (cap b) T (Bext b) U ∧
              NH T (b, testedWienerPath W sample) = linearHiggsTest S ϰ (cap b) T (Bext b) Z := by
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  have hData (b : X) : IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (d b).B (d b).q ∧
      IsCovHeatKernel (higgsAct S) (cap b) (d b).B (d b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, hq, _, hp⟩ := hPrep b
    exact ⟨hf, hq, hp⟩
  obtain ⟨Aapprox, Happrox, C, _, hMeas, hCausal, hAE, hRep⟩ :=
    measurable_closed_restartResponse_internal_thm S cap (fun b => (d b).B) (fun b => (d b).A₀)
      (fun b => (d b).q) (fun b => (d b).p) ϰ χ ρ hκ hκ₁ hχ hρ hcap hqm hpm
      (fun b => ⟨(hShort b).1, (hShort b).2, hData b⟩)
  obtain ⟨_, A, H, _, _, _, hM, hC, hLim, _⟩ :=
    measurable_causal_closedStep_internal_thm S ϰ χ ρ cap d Bext (fun _ => univ)
      (fun _ => MeasurableSet.univ) (fun _ _ _ _ _ _ _ _ => Iff.rfl)
      Aapprox Happrox hMeas (fun b x x' t he m => hCausal m b x x' t he) hcap
  obtain ⟨NA, NH, hNm, hNc, hNeq⟩ := exists_measurable_causal_certificateLinearTests_internal S
    ϰ hκ hκ' cap hcap (fun b => (hShort b).1) Bext hB hBm A H
    (fun t φ => ⟨((hM φ).1.comp (measurable_const.prodMk measurable_id)),
      ((hM φ).2.comp (measurable_const.prodMk measurable_id))⟩) hC
  refine ⟨NA, NH, hNm, hNc, ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  have hZero := Proofs.ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκ₁
    (NNReal.coe_pos.mpr (hShort b).1) (hShort b).2 (hData b).1 (hData b).2.1 (hData b).2.2 hχ hρ
  filter_upwards [hAE hW b, hZero] with sample hsample hver
  constructor
  · obtain ⟨a, h, U, Z, hApp, hRep', hUc, hU0, hZc, hZ0, hA, hH⟩ := hver
    exact ⟨U, Z, hUc, hU0, hZc, hZ0, a, h,
      fun m => ⟨(hApp m).2.1, (hApp m).2.2.2, (hApp m).1, (hApp m).2.2.1, hRep' m⟩, hA, hH⟩
  · intro U Z hL T hT hTC
    obtain ⟨hU, _, hZ, _, a, h, hApp, hA, hH⟩ := hL
    have hSub : Icc 0 (T : ℝ) ⊆ Icc 0 (cap b : ℝ) :=
      Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hTC)
    apply hNeq b _ T U Z hT hTC
      ⟨fun t ht => hU.1 t (hSub ht), fun t ht => (hU.2 t (hSub ht)).mono_left
        (nhdsWithin_mono _ hSub)⟩
      ⟨fun t ht => hZ.1 t (hSub ht), fun t ht => (hZ.2 t (hSub ht)).mono_left
        (nhdsWithin_mono _ hSub)⟩
    intro t ht
    have htcap : t ∈ Ioc 0 (cap b : ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hTC) ht
    have htcc := Ioc_subset_Icc_self htcap
    have ht' : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1.le
    let x := testedWienerPath W sample
    have hEq (m : ℕ) : Aapprox m (Real.toNNReal t) (b, x) = a m t ∧
        Happrox m (Real.toNNReal t) (b, x) = h m t := by
      have hRep' := hRep W sample b hsample (hW.isDistribution_apply sample) (hW.continuous sample)
        m (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1)
        (Real.toNNReal_le_iff_le_coe.mpr htcap.2)
      rw [ht'] at hRep'
      exact ⟨hRep'.1.testDual_eq ((hApp m).2.2.2.2 t htcap).1,
        hRep'.2.testDual_eq ((hApp m).2.2.2.2 t htcap).2⟩
    apply hLim b x (Real.toNNReal t) (U t) (Z t) (hU.1 _ htcc) (hZ.1 _ htcc)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
        (fun m => (congrArg (fun v => negHolderNorm _ (v - U t)) (hEq m).1).le.trans
          (le_iSup₂_of_le t htcc le_rfl))
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH (fun _ => zero_le)
        (fun m => (congrArg (fun v => negHolderNorm _ (v - Z t)) (hEq m).2).le.trans
          (le_iSup₂_of_le t htcc le_rfl))

end LinearTests

section TemporalNorm

/-- Internal (#100; H13 concrete). Fatou extends spatial increment bounds from dense times. -/
private theorem certificate_eLpNorm_sub_le_of_dense_time
    {E : Type*} [NormedAddCommGroup E] [mE : MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {T γ : ℝ} {D : Set ℝ} (hD : closure D = Icc 0 T)
    (hγ : 0 ≤ γ) {r C : ℝ≥0∞} (hC : C ≠ ⊤) {F : ℝ → Torus2 → E}
    (hM : ∀ t, Measurable[_, mE] (F t))
    (hF : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => F t x) (Icc 0 T))
    (hB : ∀ s ∈ D, ∀ t ∈ D, eLpNorm (fun x => F t x - F s x) r volume ≤
      C * ENNReal.ofReal (|t - s| ^ γ))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x => F t x - F s x) r volume ≤ C * ENNReal.ofReal (|t - s| ^ γ) := by
  have hsub : D ⊆ Icc 0 T := hD ▸ subset_closure
  rw [← hD] at hs ht
  obtain ⟨a, ha, hal⟩ := mem_closure_iff_seq_limit.1 hs
  obtain ⟨b, hb, hbl⟩ := mem_closure_iff_seq_limit.1 ht
  have has : Tendsto a atTop (𝓝[Icc 0 T] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hal, .of_forall fun n => hsub (ha n)⟩
  have hbt : Tendsto b atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbl, .of_forall fun n => hsub (hb n)⟩
  have hLim : ∀ᵐ x ∂(volume : Measure Torus2),
      Tendsto (fun n => F (b n) x - F (a n) x) atTop (𝓝 (F t x - F s x)) := by
    filter_upwards [hF] with x hx
    have hsI : s ∈ Icc 0 T := hD ▸ hs
    have htI : t ∈ Icc 0 T := hD ▸ ht
    exact ((hx t htI).tendsto.comp hbt).sub ((hx s hsI).tendsto.comp has)
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
    (fun n => ((hM (b n)).sub (hM (a n))).aestronglyMeasurable)
    (fun x => F t x - F s x) ((hM t).sub (hM s)).aestronglyMeasurable hLim
  have hReal : Tendsto (fun n => |b n - a n| ^ γ) atTop (𝓝 (|t - s| ^ γ)) :=
    (Real.continuous_rpow_const hγ).continuousAt.tendsto.comp ((hbl.sub hal).abs)
  have hLimit : Tendsto (fun n => C * ENNReal.ofReal (|b n - a n| ^ γ)) atTop
      (𝓝 (C * ENNReal.ofReal (|t - s| ^ γ))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hReal) (Or.inr hC)
  exact hle.trans ((liminf_le_liminf (.of_forall fun n =>
    hB (a n) (ha n) (b n) (hb n))).trans_eq hLimit.liminf_eq)


/-- Internal (#100; H13 concrete). Almost-everywhere time continuity recovers the time norm.
-/
private theorem certificate_timeHolderLrENorm_eq_of_dense_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T γ : ℝ} {D : Set ℝ} (hD : closure D = Icc 0 T)
    (hγ : 0 ≤ γ) {r : ℝ≥0∞} {F : ℝ → Torus2 → E}
    (hM : ∀ t, Measurable[_, mE] (F t))
    (hF : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => F t x) (Icc 0 T)) :
    timeHolderLrENorm T γ r F =
      (⨆ t : D, eLpNorm (F t.1) r volume) +
        ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
          eLpNorm (F t.1 - F s.1) r volume / ENNReal.ofReal ((t.1 - s.1) ^ γ) else 0 := by
  classical
  have hsub : D ⊆ Icc 0 T := hD ▸ subset_closure
  let A := ⨆ t : D, eLpNorm (F t.1) r volume
  let B := ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
    eLpNorm (F t.1 - F s.1) r volume / ENNReal.ofReal ((t.1 - s.1) ^ γ) else 0
  have hA : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (F t) r volume) = A := by
    apply le_antisymm
    · apply iSup_le
      intro t
      apply iSup_le
      intro ht
      have ht' : t ∈ closure D := hD.symm ▸ ht
      obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 ht'
      have hWithin : Tendsto u atTop (𝓝[Icc 0 T] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hul, .of_forall fun n => hsub (hu n)⟩
      have hLim : ∀ᵐ x ∂(volume : Measure Torus2), Tendsto (fun n => F (u n) x) atTop (𝓝 (F t x)) :=
        hF.mono fun x hx => (hx t ht).tendsto.comp hWithin
      have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
        (fun n => (hM (u n)).aestronglyMeasurable) (F t) (hM t).aestronglyMeasurable hLim
      exact hle.trans ((liminf_le_liminf (.of_forall fun n =>
        le_iSup (fun z : D => eLpNorm (F z.1) r volume) ⟨u n, hu n⟩)).trans_eq (liminf_const A))
    · refine iSup_le fun t => ?_
      exact le_iSup_of_le t.1 (le_iSup_of_le (hsub t.2) le_rfl)
  have hB : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      eLpNorm (F t - F s) r volume / ENNReal.ofReal ((t - s) ^ γ)) = B := by
    apply le_antisymm
    · by_cases htop : B = ⊤
      · simp [htop]
      have hDense (s t : ℝ) (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) :
          eLpNorm (fun x => F t x - F s x) r volume ≤ B * ENNReal.ofReal (|t - s| ^ γ) := by
        have harg : 0 < ENNReal.ofReal ((t - s) ^ γ) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)
        have hq : (if s < t then
            eLpNorm (F t - F s) r volume / ENNReal.ofReal ((t - s) ^ γ) else 0) ≤ B := by
          let f (a b : D) := if a.1 < b.1 then
              eLpNorm (F b.1 - F a.1) r volume / ENNReal.ofReal ((b.1 - a.1) ^ γ) else 0
          exact (le_iSup (f ⟨s, hs⟩) ⟨t, ht⟩).trans (le_iSup (fun a => ⨆ b, f a b) ⟨s, hs⟩)
        rw [ite_eq_left hst] at hq
        rw [abs_of_pos (sub_pos.mpr hst)]
        exact (ENNReal.div_le_iff_le_mul (Or.inl harg.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hq
      have hAll : ∀ s ∈ D, ∀ t ∈ D, eLpNorm (fun x => F t x - F s x) r volume ≤
          B * ENNReal.ofReal (|t - s| ^ γ) := by
        intro s hs t ht
        rcases lt_trichotomy s t with hst | he | hts
        · exact hDense s t hs ht hst
        · subst t
          simp
        · have heq : (fun x => F t x - F s x) = -(fun x => F s x - F t x) :=
            funext fun x => (neg_sub (F s x) (F t x)).symm
          rw [heq, eLpNorm_neg, abs_sub_comm]
          exact hDense t s ht hs hts
      refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht => ?_
      have htI : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      have hle := certificate_eLpNorm_sub_le_of_dense_time hD hγ htop hM hF hAll hs htI
      have harg : 0 < ENNReal.ofReal ((t - s) ^ γ) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)
      apply (ENNReal.div_le_iff_le_mul (Or.inl harg.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      change eLpNorm (fun x => F t x - F s x) r volume ≤ _
      simpa only [abs_of_pos (sub_pos.mpr ht.1)] using hle
    · refine iSup_le fun s => iSup_le fun t => ?_
      by_cases hst : s.1 < t.1
      · rw [ite_eq_left hst]
        exact le_iSup_of_le s.1 (le_iSup_of_le (hsub s.2)
          (le_iSup_of_le t.1 (le_iSup_of_le ⟨hst, (hsub t.2).2⟩ le_rfl)))
      · rw [ite_eq_right hst]
        exact zero_le
  rw [timeHolderLrENorm, hA, hB]

/-- Internal (#100; H13 concrete). A jointly measurable field has a measurable
negative temporal norm, including the exact almost-everywhere integrability guard. -/
theorem measurable_certificateTimeRegLrENorm_internal
    {M E : Type*} [mM : MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    {T a : ℝ} (hT : 0 < T) (ha₁ : -1 ≤ a) (ha : a < 0)
    {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ⊤)
    (F : M → ℝ → Torus2 → E)
    (hF : Measurable[_, borel E] (fun p : M × ℝ × Torus2 => F p.1 p.2.1 p.2.2)) :
    Measurable[mM, borel ℝ≥0∞] (fun b => timeRegLrENorm T a r (F b)) := by
  classical
  borelize E
  let Q (p : (M × Torus2) × ℝ) := F p.1.1 p.2 p.1.2
  have hQ : Measurable[_, borel E] Q :=
    hF.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  let Bad : Set (M × Torus2) := {p | ¬ IntegrableOn (fun t => F p.1 t p.2) (Ioc 0 T)}
  have hBad : MeasurableSet[MeasurableSpace.prod mM inferInstance] Bad :=
    (measurableSet_integrable (μ := (volume : Measure ℝ).restrict (Ioc 0 T))
      hQ.stronglyMeasurable).compl
  let Good := {b : M | ∀ᵐ x ∂(volume : Measure Torus2),
    IntegrableOn (fun t => F b t x) (Ioc 0 T)}
  have hGood : MeasurableSet[mM] Good := by
    have hEq : Good = {b | (volume : Measure Torus2) ((Prod.mk b) ⁻¹' Bad) = 0} :=
      Set.ext fun _ => ae_iff
    rw [hEq]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hBad) measurable_const
  let p (t : ℝ) (z : M × Torus2) := ∫ s in 0..t, F z.1 s z.2
  have hp (t : ℝ) : Measurable[_, borel E] (p t) := by
    rcases le_total (0 : ℝ) t with ht | ht
    · simp only [p, intervalIntegral.integral_of_le ht]
      exact hQ.stronglyMeasurable.integral_prod_right'.measurable
    · simp only [p, intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht]
      exact hQ.stronglyMeasurable.integral_prod_right'.measurable.neg
  have hLp {J : M × Torus2 → E} (hJ : Measurable[_, borel E] J) :
      Measurable[mM, borel ℝ≥0∞] (fun b => eLpNorm (fun x => J (b, x)) r volume) := by
    have hm (b : M) : AEStronglyMeasurable (fun x : Torus2 => J (b, x)) volume :=
      (hJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ hr (hm _)]
    exact ((hJ.enorm.pow_const _).lintegral_prod_right').pow_const _
  let D := Icc (0 : ℝ) T ∩ range Rat.cast
  have hDcard : D.Countable := (countable_range Rat.cast).mono inter_subset_right
  let : Countable D := hDcard.to_subtype
  have hI : (Icc (0 : ℝ) T).Nontrivial := ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
  have hDense : closure D = Icc 0 T :=
    (closure_ordConnected_inter_rat ordConnected_Icc hI).trans isClosed_Icc.closure_eq
  let L (b : M) := (⨆ t : D, eLpNorm (fun x => p t (b, x)) r volume) +
    ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
      eLpNorm (fun x => p t (b, x) - p s (b, x)) r volume /
        ENNReal.ofReal ((t.1 - s.1) ^ (1 + a)) else 0
  have hLm : Measurable[mM, borel ℝ≥0∞] L := by
    apply Measurable.add (Measurable.iSup fun t : D => hLp (hp t))
    refine Measurable.iSup fun s : D => Measurable.iSup fun t : D => ?_
    split_ifs with h
    · exact (hLp ((hp t).sub (hp s))).div_const _
    · exact measurable_const
  have hFormula (b : M) : timeRegLrENorm T a r (F b) = if b ∈ Good then L b else ⊤ := by
    have hFb : Measurable[_, borel E] (Function.uncurry (F b)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    by_cases hb : b ∈ Good
    · rw [ite_eq_left hb, timeRegLrENorm, ite_eq_left ha,
        ite_eq_left ⟨hFb.aestronglyMeasurable, hb⟩]
      apply certificate_timeHolderLrENorm_eq_of_dense_time hDense (by linarith)
      · exact fun t => (hp t).comp (measurable_const.prodMk measurable_id)
      · change ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => p t (b, x)) (Icc 0 T)
        filter_upwards [show ∀ᵐ x ∂(volume : Measure Torus2),
          IntegrableOn (fun t => F b t x) (Ioc 0 T) from hb] with x hx
        have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hx
        simpa only [p, uIcc_of_le hT.le] using
          (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    · rw [ite_eq_right hb, timeRegLrENorm, ite_eq_left ha,
        ite_eq_right (fun h => hb h.2)]
  simp_rw [hFormula]
  exact hLm.ite hGood measurable_const

end TemporalNorm

section RegularityParameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; H13 concrete). Multiplication by a continuously varying positive
finite weight is continuous for each fixed extended nonnegative value. -/
private theorem continuous_positiveWeight_mul_const {Y : Type*} [TopologicalSpace Y]
    {W : Y → ℝ≥0∞} (hW : Continuous W) (hW₀ : ∀ y, W y ≠ 0) (c : ℝ≥0∞) :
    Continuous (fun y => W y * c) :=
  continuous_iff_continuousAt.mpr fun y =>
    (ENNReal.continuousAt_mul_const (Or.inr (hW₀ y))).comp hW.continuousAt

/-- Internal (#100; H13 concrete). Throughout the negative branch the integrability guard
is independent of the exponent, and the weighted primitive norm is lower semicontinuous. -/
private theorem lowerSemicontinuous_weightedTimeReg {Y : Type*} [TopologicalSpace Y]
    {W : Y → ℝ≥0∞} (hW : Continuous W) (hW₀ : ∀ y, W y ≠ 0)
    {a : Y → ℝ} (ha : Continuous a) (ha₀ : ∀ y, a y < 0)
    (T : ℝ) (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    LowerSemicontinuous (fun y => W y * timeRegLrENorm T (a y) r f) := by
  let p (t : ℝ) (x : Torus2) := ∫ s in 0..t, f s x
  by_cases hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · simp_rw [timeRegLrENorm, ite_eq_left (ha₀ _), ite_eq_left hf, timeHolderLrENorm,
      mul_add, ENNReal.mul_iSup]
    refine LowerSemicontinuous.add
      (lowerSemicontinuous_biSup fun _ _ =>
        (continuous_positiveWeight_mul_const hW hW₀ _).lowerSemicontinuous)
      (lowerSemicontinuous_biSup fun s _hs => lowerSemicontinuous_biSup fun t ht => ?_)
    let den (y : Y) := ENNReal.ofReal ((t - s) ^ (1 + a y))
    have hd : Continuous den := ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow (sub_pos.mpr ht.1).ne').comp (continuous_const.add ha))
    have hdtop (y : Y) : den y ≠ ⊤ := ENNReal.ofReal_ne_top
    have hh : Continuous (fun y => W y / den y) :=
      continuous_iff_continuousAt.mpr fun y =>
        ENNReal.Tendsto.div hW.continuousAt.tendsto (Or.inl (hW₀ y))
          hd.continuousAt.tendsto (Or.inl (hdtop y))
    have hh₀ (y : Y) : W y / den y ≠ 0 := by
      simp only [div_eq_mul_inv, ne_eq, mul_eq_zero, ENNReal.inv_eq_zero, hW₀ y, hdtop y,
        or_self, not_false_eq_true]
    have he (y : Y) : W y * (eLpNorm (p t - p s) r volume / den y) =
        (W y / den y) * eLpNorm (p t - p s) r volume := by
      simp only [div_eq_mul_inv]; ac_rfl
    simpa only [← he] using (continuous_positiveWeight_mul_const hh hh₀
      (eLpNorm (p t - p s) r volume)).lowerSemicontinuous
  · simp_rw [timeRegLrENorm, ite_eq_left (ha₀ _), ite_eq_right hf, ENNReal.mul_top (hW₀ _)]
    exact continuous_const.lowerSemicontinuous

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; H13 concrete). The real regularity supremum in the modified solution
norm is exactly its rational restriction across the entire negative exponent interval. -/
theorem modSolBlockNorm_eq_rational_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → Conn) (ϰ T : ℝ) {α M : ℝ} (hα₁ : -1 < α) (hα : α < 0)
    (hM : 0 < M) (f : ℝ → Torus2 → E) :
    modSolBlockNorm act B ϰ T α M f =
      solBlockNorm act B T α 0 M f +
        ⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ Icc (-1 : ℝ) α), ⨆ m : Fin 11,
          ENNReal.ofReal (M ^ (-(a : ℝ) + α - (m : ℕ))) *
            ((spaceTimeWords m).map fun w =>
              timeRegLrENorm T ((a : ℝ) / 2) (ENNReal.ofReal (rOf ϰ))
                (spaceTimeDerivativeWord act B T f w)).sum := by
  let I := Icc (-1 : ℝ) α
  let F (a : ℝ) (m : Fin 11) := ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) *
    ((spaceTimeWords m).map fun w => timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
      (spaceTimeDerivativeWord act B T f w)).sum
  have hL (m : Fin 11) : LowerSemicontinuous (fun a : I => F a m) := by
    let W (a : I) := ENNReal.ofReal (M ^ (-(a : ℝ) + α - (m : ℕ)))
    have hW : Continuous W := ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow hM.ne').comp
        ((continuous_subtype_val.neg.add continuous_const).sub continuous_const))
    have hW₀ (a : I) : W a ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne'
    let term (a : I) (w : List (Option (Fin 2))) :=
      timeRegLrENorm T ((a : ℝ) / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B T f w)
    have hh (l : List (List (Option (Fin 2)))) :
        LowerSemicontinuous (fun a => W a * (l.map (term a)).sum) := by
      induction l with
      | nil => simpa only [List.map_nil, List.sum_nil, mul_zero] using
          (continuous_const (y := (0 : ℝ≥0∞))).lowerSemicontinuous
      | cons w l ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          exact (lowerSemicontinuous_weightedTimeReg hW hW₀
            (continuous_subtype_val.div_const 2)
            (fun a => div_neg_of_neg_of_pos (a.2.2.trans_lt hα) (by norm_num)) T _ _).add ih
    exact hh _
  unfold modSolBlockNorm
  apply congrArg _
  change (⨆ a ∈ I, ⨆ m, F a m) = ⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ I), ⨆ m, F a m
  let C := ⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ I), ⨆ m, F a m
  apply le_antisymm
  · refine iSup₂_le fun a ha => iSup_le fun m => ?_
    let L := {b : I | F b m ≤ C}
    have hClosed : IsClosed L := (hL m).isClosed_preimage C
    have hSub : {b : I | ∃ q : ℚ, (q : ℝ) = b} ⊆ L := by
      rintro b ⟨q, hq⟩
      change F b m ≤ C
      rw [← hq]
      exact le_iSup_of_le q (le_iSup_of_le (hq ▸ b.2) (le_iSup _ m))
    exact closure_minimal hSub hClosed (dense_rat_Icc hα₁ ⟨a, ha⟩)
  · exact iSup₂_le fun a ha => le_iSup₂_of_le (a : ℝ) ha le_rfl

end RegularityParameter

section SolutionNorm

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; H13 concrete). Measurable space-time word observations recover the
solution-block norm wherever the words are the actual derivatives and the guard holds. -/
theorem exists_measurable_certificateSolBlockNorm_internal
    {M E : Type*} [mM : MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : M → ℝ → Torus2 → Conn) (T α η N : ℝ)
    (F : M → ℝ → Torus2 → E) (J : List (Option (Fin 2)) → M → ℝ → Torus2 → E)
    (hJ : ∀ w t x, Measurable[mM, borel E] (fun b => J w b t x)) :
    ∃ U : M → ℝ≥0∞, Measurable[mM, borel ℝ≥0∞] U ∧
      ∀ b, IsParabolicC10On act (B b) T (F b) →
        (∀ w, parabolicOrder w ≤ 10 → ∀ t ∈ Ioc 0 T, ∀ x,
          J w b t x = spaceTimeDerivativeWord act (B b) T (F b) w t x) →
        U b = solBlockNorm act (B b) T α η N (F b) := by
  borelize E
  let O (w : List (Option (Fin 2))) (b : M) := rationalSlabSup T 1
    (fun t _ x => ENNReal.ofReal (t ^ (-η / 2)) * ‖J w b t x‖ₑ)
  have hO (w : List (Option (Fin 2))) : Measurable[mM, borel ℝ≥0∞] (O w) :=
    measurable_rationalSlabSup T measurable_const fun t _ x =>
      measurable_const.mul (hJ w t x).enorm
  have hList (l : List (List (Option (Fin 2)))) :
      Measurable[mM, borel ℝ≥0∞] (fun b => (l.map fun w => O w b).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w l ih => exact (hO w).add ih
  refine ⟨fun b => ⨆ m : Fin 11, ENNReal.ofReal (N ^ (α - (m : ℕ))) *
    ((spaceTimeWords m).map fun w => O w b).sum, ?_, ?_⟩
  · exact Measurable.iSup fun m => measurable_const.mul (hList (spaceTimeWords m))
  · intro b hReg hEq
    rw [solBlockNorm, ite_eq_left hReg]
    have he (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
        O w b = weightedWordSup act (B b) T η (F b) w := by
      let g (t : ℝ) (x : Torus2) :=
        ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act (B b) T (F b) w t x‖ₑ
      have hCont {a R : ℝ} (ha : 0 < a) :
          Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 => g p.1.1 p.2) := by
        have ht : Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 => (p.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hWeight := ENNReal.continuous_ofReal.comp (ht.rpow_const (p := -η / 2)
          (fun p => Or.inl (ha.trans_le p.1.1.2.1).ne'))
        have hWord := ((hReg w hw).1.comp_continuous (ht.prodMk continuous_snd)
          (fun p => ⟨⟨ha.trans_le p.1.1.2.1, p.1.1.2.2⟩, mem_univ _⟩)).enorm
        exact hWeight.ennreal_mul hWord (fun _ => Or.inr enorm_ne_top)
          (fun _ => Or.inr ENNReal.ofReal_ne_top)
      calc
        _ = rationalSlabSup T 1 (fun t _ x => g t x) :=
          rationalSlabSup_congr fun t ht _ _ x => by rw [hEq w hw t ht x]
        _ = ⨆ t ∈ Ioc 0 T, ⨆ s ∈ Ioc (0 : ℝ) 1, ⨆ x, g t x :=
          rationalSlabSup_eq (fun {_ _} ha _ _ _ => hCont ha)
        _ = _ := by simp only [biSup_const (nonempty_Ioc.mpr zero_lt_one), weightedWordSup, g]
    apply iSup_congr
    intro m
    unfold weightedSpaceTimeSup
    congr 2
    apply List.map_congr_left
    intro w hw
    exact he w (((mem_spaceTimeWords_iff m w).mp hw).le.trans (Nat.le_of_lt_succ m.isLt))

end SolutionNorm

section Checkpoints

variable {X : Type*} [mX : MeasurableSpace X]

local notation "XP" => (X × TestedWienerPath Noise)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

/-- Internal (#100; H13 concrete). The observed size and outgoing tests give the rational
certificate sections on the full-measure cap convergence event. -/
theorem exists_rationalCertificate_of_observations_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (cap : X → ℝ≥0)
    (hcap : Measurable[mX, NNReal.measurableSpace] cap) (hShort : ∀ b, (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (Bext : X → ℝ → Torus2 → Conn) (N NA NH : ℝ≥0 → XP → ℝ≥0∞)
    (hMeas : ∀ T, Measurable[mXP, borel ℝ≥0∞] (N T) ∧
      Measurable[mXP, borel ℝ≥0∞] (NA T) ∧ Measurable[mXP, borel ℝ≥0∞] (NH T))
    (hCausal : ∀ b x x' (T : ℝ≥0),
      (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
      N T (b, x) = N T (b, x') ∧ NA T (b, x) = NA T (b, x') ∧ NH T (b, x) = NH T (b, x')) :
    ∃ G : ℚ → Set XP, (∀ q, MeasurableSet[mXP] (G q)) ∧
      (∀ b x x' (r : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
        ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q)) ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b,
          (∀ᵐ sample ∂P, sizeAt S ϰ (cap b) χ ρ (d b) (W sample) < ⊤ →
            ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
              N (Real.toNNReal q) (b, testedWienerPath W sample) =
                sizeAt S ϰ (Real.toNNReal q) χ ρ (d b) (W sample)) →
          (∀ᵐ sample ∂P, ∀ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z →
            ∀ T : ℝ≥0, 0 < T → T ≤ cap b →
              NA T (b, testedWienerPath W sample) = linearConnTest S ϰ (cap b) T (Bext b) U ∧
              NH T (b, testedWienerPath W sample) = linearHiggsTest S ϰ (cap b) T (Bext b) Z) →
          (∀ᵐ sample ∂P, sizeAt S ϰ (cap b) χ ρ (d b) (W sample) < ⊤ ∧
            ∃ U Z, IsLinearLimit ϰ (cap b) χ ρ (d b).q (d b).p (W sample) U Z ∧
              Tendsto (distanceAt S ϰ (cap b) χ ρ (d b) (W sample)) atTop (𝓝 0)) →
          ∀ᵐ sample ∂P, ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
            ((b, testedWienerPath W sample) ∈ G q ↔
              certifiedAt S ϰ (cap b) (Real.toNNReal q) χ ρ (d b) (Bext b) (W sample)) := by
  let T (q : ℚ) := Real.toNNReal (q : ℝ)
  let bound (q : ℚ) := ((T q : ℝ) ^ (-lambda1Of ϰ))
  let G (q : ℚ) : Set XP := {p | 0 < T q ∧ T q ≤ cap p.1 ∧
    N (T q) p ≤ ENNReal.ofReal (bound q) ∧
    max (NA (T q) p) (NH (T q) p) ≤ ENNReal.ofReal (bound q / 2)}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro q
    exact (MeasurableSet.const _).inter
      ((measurableSet_le measurable_const (hcap.comp measurable_fst)).inter
        ((measurableSet_le (hMeas _).1 measurable_const).inter
          (measurableSet_le ((hMeas _).2.1.max (hMeas _).2.2) measurable_const)))
  · intro b x x' r hx q _ hqr
    obtain ⟨he, ha, hh⟩ := hCausal b x x' (T q)
      (fun i hi => hx i (hi.trans (Real.toNNReal_le_iff_le_coe.mpr hqr)))
    change (0 < T q ∧ T q ≤ cap b ∧ _ ∧ _) ↔ (0 < T q ∧ T q ≤ cap b ∧ _ ∧ _)
    rw [he, ha, hh]
  · intro Ω mΩ P hP 𝓕 W _hW b hSize hLinear hEvent
    filter_upwards [hSize, hLinear, hEvent] with sample hSize' hLinear' hEvent'
    intro q hq hqc
    have ht : 0 < T q := Real.toNNReal_pos.mpr (by exact_mod_cast hq)
    have htc : T q ≤ cap b := Real.toNNReal_le_iff_le_coe.mpr hqc
    obtain ⟨hFinite, U, Z, hL, hd⟩ := hEvent'
    obtain ⟨hA, hH⟩ := hLinear' U Z hL (T q) ht htc
    change (0 < T q ∧ T q ≤ cap b ∧ _ ∧ _) ↔
      certifiedAt S ϰ (cap b) (T q) χ ρ (d b) (Bext b) (W sample)
    rw [certifiedAt_iff_thresholds_of_capLimit_internal S (Bext b)
      ht htc (hShort b) hχ (hPrep b) hL hd, hSize' hFinite q hq hqc, hA, hH]
    simp only [ht, htc, true_and, bound, T]

end Checkpoints

end YangMillsGlobal

end
