/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments
public import YangMillsGlobal.Stochastic.RefinedFluctuations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.MehlerModel
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

/-! # Terminal-gradient kernel bounds for the fluctuations, no jump

Internal helpers for issue #107 and `Yang-Mills_Global.tex` §10.3,
`le:curl_square_fluctuations` (L13227–13261), and the derivative bound at L12435–12441. -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The spatial supremum of the curvature gradient norm is continuous and nonnegative. -/
private theorem fluctuation_gradient_sup_slab (S : YMHSetting n 𝔤 V) {a t : ℝ} (hat : a < t)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a t ×ˢ univ)) :
    let F (r : ℝ) (x : Torus2) :=
      covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x
    ContinuousOn (fun r => ⨆ z : Torus2, ‖F r z‖) (Icc a t) ∧
      ∀ r ∈ Icc a t, 0 ≤ ⨆ z : Torus2, ‖F r z‖ := by
  intro F
  let R (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  have hR := contDiffOn_curvature_component_on_slab S hat (m := 1)
    (by simpa only [one_add_one_eq_two] using hB) 0 1
  have hj (j : Fin 2) :
      Continuous (fun z : Icc a t × Torus2 => covD S.bracket (B z.1) j (R z.1) z.2) := by
    apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (R r))
    have hp := contDiffOn_torusPartial_lift (f := R) hat (m := 0)
      (by simpa only [zero_add] using hR) j
    have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn
      hB.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hb).clm_apply hR.continuousOn)
  have hc : Continuous (fun p : Icc a t × Torus2 => F p.1 p.2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp (continuous_pi hj)
  obtain ⟨hc, hle⟩ := continuousOn_iSup_norm_torus_slab hc
  exact ⟨hc, fun r hr => (norm_nonneg _).trans (hle r hr 0)⟩

private abbrev FluctuationCover := Fin 2 → ℝ

private noncomputable abbrev fluctuationPairLift {E : Type*} (f : Torus2 → Torus2 → E)
    (p : FluctuationCover × FluctuationCover) : E :=
  f (torusProj p.1) (torusProj p.2)

section TerminalComposition

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Swapping the lifted spatial variables preserves differentiability. -/
private theorem fluctuation_contDiff_pair_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ m (fluctuationPairLift f)) :
    ContDiff ℝ m (fluctuationPairLift (fun x z => f z x)) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

/-- Continuity descends through the product of the torus quotient maps. -/
private theorem fluctuation_continuous_pair_of_lift {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (fluctuationPairLift f)) :
    Continuous (fun p : Torus2 × Torus2 => f p.1 p.2) :=
  (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp hf

/-- A continuous lifted pair has continuous slices on the torus. -/
private theorem fluctuation_continuous_first_slice_of_pair {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (fluctuationPairLift f)) (x : Torus2) :
    Continuous (f x) :=
  (fluctuation_continuous_pair_of_lift hf).comp (continuous_const.prodMk continuous_id)

/-- The first spatial derivative of a lifted pair computes its torus derivative. -/
private theorem fluctuation_torusPartial_first_lift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (fluctuationPairLift f)) (j : Fin 2)
    (x z : FluctuationCover) :
    torusPartial j (fun y => f y (torusProj z)) (torusProj x) =
      fderiv ℝ (fluctuationPairLift f) (x, z) (Pi.single j 1, 0) := by
  let g (v : FluctuationCover) := (v, z)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ FluctuationCover).prod
      (0 : FluctuationCover →L[ℝ] FluctuationCover)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  have h := (hf.differentiable (by simp) (g x)).hasFDerivAt.comp x hg
  change HasFDerivAt ((fun y => f y (torusProj z)) ∘ torusProj) _ x at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- Taking a torus partial derivative costs one derivative of the lifted pair. -/
private theorem fluctuation_contDiff_torusPartial_first_of_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} {m : ℕ∞ω}
    (hf : ContDiff ℝ (m + 1) (fluctuationPairLift f)) (j : Fin 2) :
    ContDiff ℝ m (fluctuationPairLift (fun x z => torusPartial j (fun y => f y z) x)) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : FluctuationCover))).contDiff.comp
    (hf.fderiv_right (m := m) le_rfl)
  rw [show fluctuationPairLift (fun x z => torusPartial j (fun y => f y z) x) =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : FluctuationCover))) ∘
        fderiv ℝ (fluctuationPairLift f) from
    funext (fun p => fluctuation_torusPartial_first_lift (hf.of_le (by simp)) j p.1 p.2)]
  exact h

/-- The covering map sends coordinate-line shifts to torus translations. -/
private theorem fluctuation_torusProj_translate_first (x : FluctuationCover) (j : Fin 2) (r : ℝ) :
    torusProj (x + r • Pi.single j 1) =
      torusProj x + Pi.single j (r : AddCircle (2 * Real.pi)) := by
  ext k
  by_cases hj : k = j
  · subst k
    simp [torusProj]
  · simp [torusProj, hj]

/-- A jointly smooth torus partial derivative passes under the spatial integral. -/
private theorem fluctuation_torusPartial_integral_of_joint_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (fluctuationPairLift f)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ∫ z, f y z) x =
      ∫ z, torusPartial j (fun y => f y z) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let x (r : ℝ) := torusProj (ξ + r • Pi.single j 1)
  let F (r : ℝ) (z : Torus2) := f (x r) z
  let D (r : ℝ) (z : Torus2) := torusPartial j (fun y => f y z) (x r)
  have hX : Continuous x := torusProj_isOpenQuotientMap.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hF : Continuous (fun p : ℝ × Torus2 => F p.1 p.2) :=
    (fluctuation_continuous_pair_of_lift hf.continuous).comp
      ((hX.comp continuous_fst).prodMk continuous_snd)
  have hD : Continuous (fun p : ℝ × Torus2 => D p.1 p.2) := (fluctuation_continuous_pair_of_lift
      (fluctuation_contDiff_torusPartial_first_of_pair (m := 0)
        (by simpa using hf) j).continuous).comp
        ((hX.comp continuous_fst).prodMk continuous_snd)
  have hDer (z : Torus2) (r : ℝ) : HasDerivAt (fun v => F v z) (D r z) r := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    have hR : HasDerivAt (fun v : ℝ => ξ + v • Pi.single j 1) (Pi.single j 1) r := by
      simpa only [id, one_smul] using
        ((hasDerivAt_id r).smul_const (Pi.single j (1 : ℝ))).const_add ξ
    have hLine : HasDerivAt (fun v : ℝ => (ξ + v • Pi.single j 1, η)) (Pi.single j 1, 0) r :=
      hR.prodMk (hasDerivAt_const r η)
    have h := (hf.differentiable (by simp) (ξ + r • Pi.single j 1, η)).hasFDerivAt
      |>.comp_hasDerivAt r hLine
    simpa only [F, D, x, Function.comp_def, fluctuation_torusPartial_first_lift hf] using h
  let S : Set ℝ := Icc (-1) 1
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ : IsCompact (univ : Set Torus2))).exists_bound_of_continuousOn
      hD.continuousOn
  have hFs (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hDs (r : ℝ) : Continuous (D r) := hD.comp (continuous_const.prodMk continuous_id)
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Torus2)) (s := S) (x₀ := (0 : ℝ))
    (F := F) (F' := D) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall (fun r => (hFs r).aestronglyMeasurable))
    ((hFs 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hDs 0).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun z r hr => hM (r, z) ⟨hr, mem_univ _⟩))
    (integrable_const _)
    (Filter.Eventually.of_forall (fun z r _ => hDer z r))
  have hd := h'.2.deriv
  simp only [F, D, x, zero_smul, add_zero] at hd
  simpa only [torusPartial, fluctuation_torusProj_translate_first] using hd

/-- Fixing the times of a fundamental solution leaves a smooth lifted spatial pair. -/
private theorem fluctuation_fundamental_contDiff_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn L T K) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ContDiff ℝ (⊤ : ℕ∞) (fluctuationPairLift (fun y x => K s y t x)) :=
  hK.1.comp_contDiff
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun _ => ⟨hs, hst, ht⟩)

/-- A continuous linear map commutes with the torus partial derivative. -/
private theorem fluctuation_torusPartial_clm_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {u : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (A ∘ u) x = A (torusPartial j u x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hu' := (hu.differentiable (by simp) ξ).hasFDerivAt
  have h := A.hasFDerivAt.comp ξ hu'
  change HasFDerivAt ((A ∘ u) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hu'.differentiableAt,
    h.fderiv]
  rfl

/-- A smooth lifted spatial pair has smooth spatial slices. -/
private theorem fluctuation_contDiff_pair_first_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ∞ω} {f : Torus2 → Torus2 → E}
    (hf : ContDiff ℝ m (fluctuationPairLift f)) (x : Torus2) :
    ContDiff ℝ m (f x ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  exact hf.comp (contDiff_const.prodMk contDiff_id)

variable [CompleteSpace W]

/-- The terminal covariant derivative acts on the outgoing factor of a kernel composition. -/
private theorem fluctuation_covDTerminalKernel_comp_integral
    {A : Torus2 → Torus2 → W →L[ℝ] W} (hA : ContDiff ℝ 1 (fluctuationPairLift A))
    {B : Torus2 → W →L[ℝ] W} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (C : Torus2 → W →L[ℝ] W) (j : Fin 2) (x : Torus2) :
    covDTerminalKernel C j (fun x => ∫ z, (A z x).comp (B z)) x =
      ∫ z, (covDTerminalKernel C j (A z) x).comp (B z) := by
  let c := ContinuousLinearMap.compL ℝ W W W
  let F (x z : Torus2) := (A z x).comp (B z)
  let P (z : Torus2) := torusPartial j (fun x => F x z) x
  have hF : ContDiff ℝ 1 (fluctuationPairLift F) := by
    change ContDiff ℝ 1 (fun p : FluctuationCover × FluctuationCover =>
      c (A (torusProj p.2) (torusProj p.1)) (B (torusProj p.2)))
    exact (c.contDiff.comp (fluctuation_contDiff_pair_swap hA)).clm_apply (hB.comp contDiff_snd)
  have hFx := fluctuation_continuous_first_slice_of_pair hF.continuous x
  have hP : Continuous P := fluctuation_continuous_first_slice_of_pair
    (fluctuation_contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hF) j).continuous x
  have hPz (z : Torus2) : P z = (torusPartial j (A z) x).comp (B z) := by
    exact fluctuation_torusPartial_clm_comp (c.flip (B z))
      (fluctuation_contDiff_pair_first_slice hA z) j x
  change torusPartial j (fun x => ∫ z, F x z) x + c (C x) (∫ z, F x z) = _
  rw [fluctuation_torusPartial_integral_of_joint_contDiff hF]
  rw [← (c (C x)).integral_comp_comm (hFx.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ z, P z) + (∫ z, ((c (C x)) ∘ F x) z) = _
  rw [← integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((c (C x)).continuous.comp hFx).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with z
  change P z + (C x).comp (F x z) = _
  rw [hPz, covDTerminalKernel, ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_assoc]

end TerminalComposition

/-- The curvature potential norm is bounded by the bracket norm times twice the curvature norm. -/
private theorem fluctuation_norm_curvatureHeatPotential_bracket_le (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖Proofs.curvatureHeatPotential S S.bracket A x‖ ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let F := curvature S A x 0 1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Proofs.curvatureHeatPotential_apply, norm_smul, Real.norm_ofNat, curvAct_eq_rotBlock]
  change 2 * ‖rotBlock (S.bracket F) v‖ ≤ 2 * C * ‖F‖ * ‖v‖
  rw [mul_assoc 2, mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [C]; positivity)).1
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one, norm_neg]
  calc
    _ ≤ (C * ‖F‖ * ‖v 1‖) ^ 2 + (C * ‖F‖ * ‖v 0‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _)
        (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 1)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 0)) 2)
    _ = _ := by
      rw [mul_pow _ ‖v‖, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring_nf

/-- The integrated potential supremum is bounded by the integrated curvature supremum. -/
private theorem fluctuation_integral_potential_le (S : YMHSetting n 𝔤 V) {r t : ℝ}
    (hrt : r < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc r t ×ˢ univ)) :
    (∫ u in r..t, ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B u) z‖) ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ u in r..t, ⨆ z : Torus2, ‖curvature S (B u) z 0 1‖) := by
  have hc := continuous_curvature_on_torus_slab S hrt hB
  obtain ⟨hF, hFle⟩ := continuousOn_iSup_norm_torus_slab (F := fun u z => curvature S (B u) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hc))
  have hp : Continuous (fun z : Icc r t × Torus2 =>
      Proofs.curvatureHeatPotential S S.bracket (B z.1) z.2) := by
    unfold Proofs.curvatureHeatPotential
    exact ((Proofs.curvatureHeatAction S.bracket).continuous.comp hc).const_smul (2 : ℝ)
  have hp' := (continuousOn_iSup_norm_torus_slab (F := fun u => Proofs.curvatureHeatPotential
    S S.bracket (B u)) hp).1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hrt.le (hp'.intervalIntegrable_of_Icc hrt.le)
    ((hF.const_mul _).intervalIntegrable_of_Icc hrt.le) ?_
  intro u hu
  exact ciSup_le fun z => (fluctuation_norm_curvatureHeatPotential_bracket_le S (B u) z).trans
    (mul_le_mul_of_nonneg_left (hFle u hu z) (by positivity))

/-- Internal (L12435–12441, `e:jump_heat_kernel_bound_derivatives` with `k = 1`, no jump: the
semigroup property at an intermediate time `r`). For `0 < s < r < t ≤ T` with `t − r ≤ 1`,
`|∇^k_{B(t)} 𝔮_B(s, y; t, x)| ≤ C Gr_{[s,t]}² (1 + 𝓕_{[r,t],1}) (t − r)^{−1/2}
  p(8(t − r) + (r − s), x − y)`:
`∇^k 𝔮_B(s, y; t, x) = ∫_z ∇^k 𝔮_B(r, z; t, x) 𝔮_B(s, y; r, z) dz`
(`isCovHeatKernelCurv_bracket_comp`, differentiated under the integral), the first-gradient
Gaussian bound `exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_le_gaussian` on
`[r, t]` turned into `32π(t − r) p(8(t − r), ·)` by `exp_neg_norm_sq_le_torusHeatKernel`,
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` on `[s, r]`, and the flat semigroup. The
gradient bound's exponent `2∫_r^t sup|curvatureHeatPotential|` is at most `4‖[·,·]‖∫_r^t sup|F_B|`
(pointwise `‖curvatureHeatPotential‖ ≤ 2‖[·,·]‖|F_B|`), and
`exp(4‖[·,·]‖∫_r^t) exp(2‖[·,·]‖∫_s^r) ≤ exp(4‖[·,·]‖∫_s^t)`. Private helpers to copy under
distinct names: `covDTerminalKernel_comp_integral` with `torusPartial_integral_of_joint_contDiff`
and their `pairLift` helpers (`Heat/MixedFirstKernelGradients`),
`norm_curvatureTerminalGradientKernel_apply_le` (`Stochastic/DerivativeCurvatureBandMoments`),
`norm_curvatureHeatPotential_bracket_le` and the slab continuity of the curvature suprema
(`Heat/CurvatureKernelBounds`). -/
theorem exists_norm_curvatureTerminalGradientKernel_le_comp :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
      ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → t - r ≤ 1 →
      ∀ (k : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S B q k s y t x‖ ≤
          C * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ ρ in s..t, ⨆ z : Torus2, ‖curvature S (B ρ) z 0 1‖) *
            (1 + weightedCurvatureGradient01L1 S S.bracket B r t) / Real.sqrt (t - r) *
            torusHeatKernel (8 * (t - r) + (r - s)) (x - y) := by
  obtain ⟨C₀, hC₀, hgrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hflat⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let C := Real.sqrt (C₀ * D)
  refine ⟨C * (32 * Real.pi), by dsimp [C]; positivity, ?_⟩
  intro S T B hB q hq s r t hs hsr hrt ht hdmax k y x
  let d := t - r
  let J (u v : ℝ) := ∫ η in u..v, ⨆ z : Torus2, ‖curvature S (B η) z 0 1‖
  let P := ∫ u in r..t, ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B u) z‖
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let F := 1 + weightedCurvatureGradient01L1 S S.bracket B r t
  have hd : 0 < d := sub_pos.mpr hrt
  have hr := hs.trans hsr
  have h₈ : 0 < 8 * d := by positivity
  have hF₀ : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B r t := by
    have h := (fluctuation_gradient_sup_slab S hrt ((hB.1.of_le (by simp)).mono (prod_mono
        (fun _ hu => ⟨hr.trans_le hu.1, hu.2.trans ht⟩) Subset.rfl))).2
    exact intervalIntegral.integral_nonneg hrt.le fun u hu =>
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (h u hu))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hBst : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (prod_mono (fun _ hz => ⟨hs.trans_le hz.1, hz.2.trans ht⟩) Subset.rfl)
  have hP : P ≤ 2 * K * J r t := fluctuation_integral_potential_le S hrt
      (hBst.mono (prod_mono (Icc_subset_Icc_left hsr.le) Subset.rfl))
  have hK (z : Torus2) : ‖curvatureTerminalGradientKernel S B q k r z t x‖ ≤
      C * (32 * Real.pi) * Real.exp (2 * P) * F / Real.sqrt d *
        torusHeatKernel (8 * d) (x - z) := by
    let G := Real.exp (-‖x - z‖ ^ 2 / (16 * d))
    have hG : 0 ≤ G := Real.exp_nonneg _
    have hLag := hflat hd hdmax (x - z)
    have hG₂ : Real.exp (-‖x - z‖ ^ 2 / (8 * d)) = G ^ 2 := by
      dsimp only [G]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring_nf
    rw [hG₂] at hLag
    have hraw : ‖curvatureTerminalGradientKernel S B q k r z t x‖ ≤
        Real.exp (2 * P) * (C * F * G / (d * Real.sqrt d)) := by
      have h₀ : 0 ≤ Real.exp (2 * P) * (C * F * G / (d * Real.sqrt d)) := by
        dsimp only [C]
        positivity
      apply (sq_le_sq₀ (norm_nonneg (curvatureTerminalGradientKernel S B q k r z t x)) h₀).1
      refine (hgrad S hB hq hr hrt ht hdmax k z x).trans ?_
      have hF₂ : 1 + weightedCurvatureGradient01L1 S S.bracket B r t ^ 2 ≤ F ^ 2 := by
        dsimp only [F]
        nlinarith
      calc
        _ ≤ Real.exp (4 * P) * (C₀ * F ^ 2 * (D * G ^ 2 / d) / d ^ 2) := by
          have hp := (torusHeatKernel_pos hd (x - z)).le
          gcongr
        _ = _ := by
          dsimp only [C]
          simp only [mul_pow, div_pow, ← Real.exp_nat_mul,
            Real.sq_sqrt (mul_nonneg hC₀.le hD.le), Real.sq_sqrt hd.le]
          push_cast
          rw [show (2 : ℝ) * (2 * P) = 4 * P by ring_nf]
          field_simp [hd.ne']
    refine hraw.trans ?_
    have hg := exp_neg_norm_sq_le_torusHeatKernel hd (x - z)
    change G ≤ _ at hg
    calc
      _ ≤ Real.exp (2 * P) * (C * F * (32 * Real.pi * d * torusHeatKernel (8 * d) (x - z)) /
            (d * Real.sqrt d)) := by dsimp only [C]; gcongr
      _ = _ := by field_simp [hd.ne', (Real.sqrt_pos.2 hd).ne']
  have hA := fluctuation_fundamental_contDiff_pair hq hr hrt ht
  have hQ := fluctuation_fundamental_contDiff_pair hq hs hsr (hrt.le.trans ht)
  have hcomp : curvatureTerminalGradientKernel S B q k s y t x =
      ∫ z, (curvatureTerminalGradientKernel S B q k r z t x).comp (q s y r z) := by
    unfold curvatureTerminalGradientKernel
    rw [show q s y t = (fun x => ∫ z, (q r z t x).comp (q s y r z)) from
      funext (Proofs.isCovHeatKernelCurv_bracket_comp S hB hq hs hsr hrt ht y)]
    exact fluctuation_covDTerminalKernel_comp_integral (hA.of_le (by simp))
      (fluctuation_contDiff_pair_first_slice (hQ.of_le (by simp)) y) _ k x
  let A := C * (32 * Real.pi) * Real.exp (2 * P) * F / Real.sqrt d * Real.exp (2 * K * J s r)
  have hmajor : Integrable (fun z : Torus2 =>
      A * (torusHeatKernel (8 * d) (x - z) * torusHeatKernel (r - s) (z - y))) :=
    ((((continuous_torusHeatKernel h₈).comp (continuous_const.sub continuous_id)).mul
      ((continuous_torusHeatKernel (sub_pos.mpr hsr)).comp
        (continuous_id.sub continuous_const))).const_mul A).integrable_of_hasCompactSupport
          (.of_compactSpace _)
  rw [hcomp]
  calc
    _ ≤ ∫ z, A * (torusHeatKernel (8 * d) (x - z) * torusHeatKernel (r - s) (z - y)) := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [] with z
      refine ((curvatureTerminalGradientKernel S B q k r z t x).opNorm_comp_le _).trans ?_
      have hflat := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs hsr
        (hrt.le.trans ht) y z
      dsimp only [A]
      rw [show (C * (32 * Real.pi) * Real.exp (2 * P) * F / Real.sqrt d *
          Real.exp (2 * K * J s r)) *
          (torusHeatKernel (8 * d) (x - z) * torusHeatKernel (r - s) (z - y)) =
        (C * (32 * Real.pi) * Real.exp (2 * P) * F / Real.sqrt d *
          torusHeatKernel (8 * d) (x - z)) *
            (Real.exp (2 * K * J s r) * torusHeatKernel (r - s) (z - y)) by ring]
      exact mul_le_mul (hK z) hflat (norm_nonneg _)
        ((norm_nonneg (curvatureTerminalGradientKernel S B q k r z t x)).trans (hK z))
    _ = A * torusHeatKernel (8 * d + (r - s)) (x - y) := by
      rw [integral_const_mul]
      congr 1
      refine (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)).trans
        (integral_torusHeatKernel_mul_sub_sub h₈ (sub_pos.mpr hsr) x y)
      rw [← neg_sub z x, torusHeatKernel_neg h₈]
    _ ≤ _ := by
      dsimp only [A]
      have hExp : Real.exp (2 * P) * Real.exp (2 * K * J s r) ≤
          Real.exp (4 * K * J s t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        obtain ⟨hJ, hJle⟩ := continuousOn_iSup_norm_torus_slab
          (F := fun u z => curvature S (B u) z 0 1)
          ((continuous_apply 1).comp ((continuous_apply 0).comp
            (continuous_curvature_on_torus_slab S (hsr.trans hrt) hBst)))
        have hJsr : 0 ≤ J s r := intervalIntegral.integral_nonneg hsr.le fun u hu =>
          (norm_nonneg _).trans (hJle u (Icc_subset_Icc_right hrt.le hu) 0)
        have hJadd : J s r + J r t = J s t := intervalIntegral.integral_add_adjacent_intervals
            ((hJ.mono (Icc_subset_Icc_right hrt.le)).intervalIntegrable_of_Icc hsr.le)
            ((hJ.mono (Icc_subset_Icc_left hsr.le)).intervalIntegrable_of_Icc hrt.le)
        rw [← hJadd]
        nlinarith only [hP, mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap) hJsr]
      rw [show C * (32 * Real.pi) * Real.exp (2 * P) * F / Real.sqrt d *
          Real.exp (2 * K * J s r) =
        C * (32 * Real.pi) * (Real.exp (2 * P) * Real.exp (2 * K * J s r)) * F /
          Real.sqrt d by ring]
      have hpos := torusHeatKernel_pos (add_pos h₈ (sub_pos.mpr hsr)) (x - y)
      gcongr

/-- Internal (L13231–13261). Joint continuity of the terminal derivative at positive gaps. -/
theorem fluctuation_continuous_terminalGradient (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (ht : t ≤ T)
    (hB : Continuous (B t))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (k : Fin 2) :
    Continuous (fun z : Ioo (0 : ℝ) t × (Torus2 × Torus2) =>
      curvatureTerminalGradientKernel S B q k z.1 z.2.1 t z.2.2) := by
  let Q (z : ℝ × (FluctuationCover × FluctuationCover)) :=
    q z.1 (torusProj z.2.1) t (torusProj z.2.2)
  let U := Ioo (0 : ℝ) t ×ˢ (univ : Set (FluctuationCover × FluctuationCover))
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hQ : ContDiffOn ℝ 1 Q U := (hq.1.of_le (by simp)).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))).contDiffOn
      (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hD := (hQ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    (continuousOn_const (c := (0, 0, Pi.single k 1)))
  have hpartial : Continuous (fun z : Ioo (0 : ℝ) t × (Torus2 × Torus2) =>
      torusPartial k (q z.1 z.2.1 t) z.2.2) := by
    apply (IsOpenQuotientMap.id.prodMap
      (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
    refine (hD.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)).congr ?_
    rintro ⟨⟨s, hs⟩, y, x⟩
    have hline : HasFDerivAt (fun v : FluctuationCover => (s, y, v))
        ((0 : FluctuationCover →L[ℝ] ℝ).prod ((0 : FluctuationCover →L[ℝ] FluctuationCover).prod
          (ContinuousLinearMap.id ℝ _))) x :=
      (hasFDerivAt_const (c := s) x).prodMk
        ((hasFDerivAt_const (c := y) x).prodMk (hasFDerivAt_id x))
    have h := ((hQ.differentiableOn (by simp) (s, y, x) ⟨hs, mem_univ _⟩).differentiableAt
      (hU.mem_nhds ⟨hs, mem_univ _⟩)).hasFDerivAt.comp x hline
    change HasFDerivAt (q s (torusProj y) t ∘ torusProj) _ x at h
    change fderiv ℝ Q (s, y, x) (0, 0, Pi.single k 1) =
      torusPartial k (q s (torusProj y) t) (torusProj x)
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl
  have hconn : Continuous (oneFormKernelConnection S.bracket (B t) k) :=
    (Proofs.curvatureHeatAction S.bracket).continuous.comp
      (continuous_pi fun i => continuous_pi fun l => by
        by_cases h : l = i
        · simp only [h, ite_true]
          exact (PiLp.proj 2 _ k : OneFormVal 𝔤 →L[ℝ] 𝔤).continuous.comp hB
        · simp only [h, ite_false]
          exact continuous_const)
  have hq' := continuous_fundamentalSol_terminal_slice (show IsFundamentalSolOn _ _ _ from hq) ht
  exact hpartial.add ((hconn.comp (continuous_snd.comp continuous_snd)).clm_comp hq')

/-- Internal (L13227–13261, the second-chaos kernel bound of `le:curl_square_fluctuations`,
general linear read-out of the terminal gradient, noise window `(a, σ]`). For a YM flow on
`[0, T]`, `0 ≤ a ≤ σ < t ≤ T`, `t − a ≤ 2` and a continuous linear
`Λ : 𝔤² × 𝔤² → W` applied to `(∇⁰ 𝔮_B, ∇¹ 𝔮_B)`, the kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨Λ(∇𝔮_B(s₁, y₁; t, x) v), Λ(∇𝔮_B(s₂, y₂; t, x) w)⟩ dx`
satisfies `‖𝒦‖²_{L²(((a,σ] × 𝕋²)²; HS)} ≤ C |ι|² ‖Λ‖⁴ Gr_{[a,t]}⁸ (1 + 𝓕_{[σ,t],1})⁴ (σ − a)
(t − σ)^{−2}`. `Λ = fst`/`snd` is the printed `∇^k` form (next lemma); `Λ(u, u') = u 1 − u' 0`
is the covariant curl `covariantCurl S (B t)` of the field (components of
`curvatureTerminalGradientKernel` are `covD`), which is what the consumers L15188 and L15288
use; `Λ(u, u') = u 0 + u' 1` is the divergence. Proof: `‖Λ(K₀ v, K₁ v)‖ ≤ ‖Λ‖ max_k ‖K_k v‖`,
`exists_norm_curvatureTerminalGradientKernel_le_comp` at `r = (σ + t)/2` (so
`d = t − r = (t − σ)/2 ≤ 1`, `σ < r`, and `𝓕_{[r,t],1} ≤ 𝓕_{[σ,t],1}`), the flat semigroup in `x`,
and `exists_setIntegral_torusHeatKernel_sq_two_time_le` with `κ = 14 d`. -/
theorem exists_setIntegral_sum_sq_integral_inner_clm_curvatureTerminalGradientKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (Λ : OneFormVal 𝔤 × OneFormVal 𝔤 →L[ℝ] W)
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      0 ≤ a → a ≤ σ → σ < t → t ≤ T → t - a ≤ 2 →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ
            (Λ (curvatureTerminalGradientKernel S B q 0 z.1.1 z.1.2 t x (e i),
              curvatureTerminalGradientKernel S B q 1 z.1.1 z.1.2 t x (e i)))
            (Λ (curvatureTerminalGradientKernel S B q 0 z.2.1 z.2.2 t x (e j),
              curvatureTerminalGradientKernel S B q 1 z.2.1 z.2.2 t x (e j)))) ^ 2)
          ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ
            (Λ (curvatureTerminalGradientKernel S B q 0 z.1.1 z.1.2 t x (e i),
              curvatureTerminalGradientKernel S B q 1 z.1.1 z.1.2 t x (e i)))
            (Λ (curvatureTerminalGradientKernel S B q 0 z.2.1 z.2.2 t x (e j),
              curvatureTerminalGradientKernel S B q 1 z.2.1 z.2.2 t x (e j)))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 * ‖Λ‖ ^ 4 *
            Real.exp (16 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 4 * (σ - a) /
            (t - σ) ^ 2 := by
  obtain ⟨C, hC, hheat⟩ := exists_setIntegral_torusHeatKernel_sq_two_time_le
  obtain ⟨L, hL, hgrad⟩ := exists_norm_curvatureTerminalGradientKernel_le_comp
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨4 * C * L ^ 4, by positivity, ?_⟩
  intro S T a σ t B q W _ _ Λ ι _ e hB hq ha haσ hσt ht hd
  let r := (σ + t) / 2
  let d := t - r
  have hσr : σ < r := by dsimp [r]; linarith
  have hrt : r < t := by dsimp [r]; linarith
  have hd₀ : 0 < d := sub_pos.mpr hrt
  have hd₁ : d ≤ 1 := by dsimp [d, r]; linarith
  let H (s : ℝ) := weightedCurvatureGradient01L1 S S.bracket B s t
  let J (s : ℝ) := ∫ u in s..t, ⨆ z : Torus2, ‖curvature S (B u) z 0 1‖
  let K := ‖S.bracket.toContinuousBilinearMap‖
  have hK : 0 ≤ K := norm_nonneg S.bracket.toContinuousBilinearMap
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
        (Icc a t ×ˢ univ) :=
    hB.1.mono (prod_mono (Icc_subset_Icc ha ht) Subset.rfl)
  obtain ⟨hc, hc₀⟩ := fluctuation_gradient_sup_slab S hσt
    ((hBs.of_le (by simp)).mono (prod_mono (Icc_subset_Icc_left haσ) Subset.rfl))
  let U (u : ℝ) := 2 * K * (⨆ z : Torus2, ‖covariantGradient S.bracket (B u)
    (fun y => curvature S (B u) y 0 1) z‖)
  have hU (u : ℝ) (hu : u ∈ Icc σ t) : 0 ≤ U u := mul_nonneg (by positivity) (hc₀ u hu)
  have hHi (s : ℝ) : ContinuousOn (fun u => Real.sqrt (u - s) * U u) (Icc σ t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hc.const_mul _)
  have hH₀ : 0 ≤ H σ := intervalIntegral.integral_nonneg hσt.le fun u hu =>
    mul_nonneg (Real.sqrt_nonneg _) (hU u hu)
  have hHr : 0 ≤ H r := intervalIntegral.integral_nonneg hrt.le fun u hu =>
    mul_nonneg (Real.sqrt_nonneg _) (hU u (Icc_subset_Icc_left hσr.le hu))
  have hH : H r ≤ H σ := by
    refine (intervalIntegral.integral_mono_on hrt.le
      ((hHi r).mono (Icc_subset_Icc_left hσr.le) |>.intervalIntegrable_of_Icc hrt.le)
      ((hHi σ).mono (Icc_subset_Icc_left hσr.le) |>.intervalIntegrable_of_Icc hrt.le) ?_).trans
      (intervalIntegral.integral_mono_interval hσr.le hrt.le le_rfl ?_
        ((hHi σ).intervalIntegrable_of_Icc hσt.le))
    · intro u hu
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_left hσr.le _))
        (hU u (Icc_subset_Icc_left hσr.le hu))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (Real.sqrt_nonneg _) (hU u (Ioc_subset_Icc_self hu))
  let A := L * Real.exp (4 * K * J a) * (1 + H σ) / Real.sqrt d
  let Q (s : ℝ) (y x : Torus2) (v : OneFormVal 𝔤) :=
    Λ (curvatureTerminalGradientKernel S B q 0 s y t x v,
      curvatureTerminalGradientKernel S B q 1 s y t x v)
  let P (s : ℝ) (y x : Torus2) := torusHeatKernel (8 * d + (r - s)) (x - y)
  have hP {s : ℝ} (hs : s ∈ Ioc a σ) : 0 < 8 * d + (r - s) := by linarith [hs.2]
  have hQ {s : ℝ} (hs : s ∈ Ioc a σ) (y x : Torus2) (i : ι) :
      ‖Q s y x (e i)‖ ≤ ‖Λ‖ * A * P s y x := by
    have hb (k : Fin 2) : ‖curvatureTerminalGradientKernel S B q k s y t x‖ ≤ A * P s y x := by
      refine (hgrad S (isYMFlowOn_Ioc_of_Icc S hB) hq (ha.trans_lt hs.1)
        (hs.2.trans_lt hσr) hrt ht hd₁ k y x).trans ?_
      have hJ := intervalIntegral_iSup_curvature_norm_mono_left S hs.1.le (hs.2.trans_lt hσt)
        (hBs.of_le (by simp))
      have hp := torusHeatKernel_pos (hP hs) (x - y)
      change L * Real.exp (4 * K * J s) * (1 + H r) / Real.sqrt d * P s y x ≤ A * P s y x
      dsimp only [A]
      gcongr
    refine (Λ.le_opNorm _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left (norm_prod_le_iff.mpr ⟨?_, ?_⟩) (norm_nonneg _)
    all_goals
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa only [e.norm_eq_one, mul_one]
        using (hb _))
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  let f (i j : ι) (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    ∫ x, inner ℝ (Q z.1.1 z.1.2 x (e i)) (Q z.2.1 z.2.2 x (e j))
  let g (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    torusHeatKernel (2 * t - z.1.1 - z.2.1 + 14 * d) (z.1.2 - z.2.2)
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBs (show t ∈ Icc a t from ⟨haσ.trans hσt.le, le_rfl⟩)).continuous
  have hQc (i : ι) : Continuous (fun z : Ioo (0 : ℝ) t × (Torus2 × Torus2) =>
      Q z.1 z.2.1 z.2.2 (e i)) :=
    Λ.continuous.comp (((fluctuation_continuous_terminalGradient S ht hBt hq 0).clm_apply
      continuous_const).prodMk ((fluctuation_continuous_terminalGradient S ht hBt hq 1).clm_apply
      continuous_const))
  have hf (i j : ι) : AEStronglyMeasurable (f i j) (volume.restrict (D ×ˢ D)) := by
    refine AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))
      (f := fun z : ((ℝ × Torus2) × (ℝ × Torus2)) × Torus2 =>
        inner ℝ (Q z.1.1.1 z.1.1.2 z.2 (e i)) (Q z.1.2.1 z.1.2.2 z.2 (e j))) ?_
    apply aestronglyMeasurable_on_fluctuation_pair_window_prod
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_kernel_on_fluctuation_pair_window (σ := σ) (k := fun s y x => Q s y x (e i))
      (hQc i) ha hσt).1.inner (continuous_kernel_on_fluctuation_pair_window (σ := σ)
        (k := fun s y x => Q s y x (e j)) (hQc j) ha hσt).2
  obtain ⟨hg, hgle⟩ := hheat (κ := 14 * d) haσ hσt hd (by positivity) (by linarith)
  have hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ D), ∀ i j, |f i j z| ≤ (‖Λ‖ * A) ^ 2 * g z := by
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.preimage measurable_fst).prod
      (measurableSet_Ioc.preimage measurable_fst) : MeasurableSet (D ×ˢ D))] with z hz i j
    have hc (s : ℝ) (hs : s ∈ Ioc a σ) (y : Torus2) : Continuous (P s y) :=
      (continuous_torusHeatKernel (hP hs)).comp (continuous_id.sub continuous_const)
    let m (x : Torus2) := (‖Λ‖ * A) ^ 2 * (P z.1.1 z.1.2 x * P z.2.1 z.2.2 x)
    have hm : Integrable m :=
      (((hc _ hz.1 _).mul (hc _ hz.2 _)).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    calc
      _ ≤ ∫ x, m x := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => abs_nonneg _) hm
          (Filter.Eventually.of_forall fun x => (abs_real_inner_le_norm _ _).trans ?_))
        dsimp only [m]
        rw [show (‖Λ‖ * A) ^ 2 * (P z.1.1 z.1.2 x * P z.2.1 z.2.2 x) =
          (‖Λ‖ * A * P z.1.1 z.1.2 x) * (‖Λ‖ * A * P z.2.1 z.2.2 x) by ring]
        exact mul_le_mul (hQ hz.1 _ _ _) (hQ hz.2 _ _ _) (norm_nonneg _)
          ((norm_nonneg (Q z.1.1 z.1.2 x (e i))).trans (hQ hz.1 _ _ _))
      _ = _ := by
        dsimp only [m, P, g]
        rw [integral_const_mul, integral_torusHeatKernel_mul_sub_sub (hP hz.1) (hP hz.2)]
        congr 2
        dsimp [d]
        ring
  obtain ⟨hi, hle⟩ := integrable_and_integral_sum_sq_le_of_abs_le hf hg hbound
  refine ⟨hi, hle.trans ((mul_le_mul_of_nonneg_left hgle (by positivity)).trans_eq ?_)⟩
  have hexp : Real.exp (4 * K * J a) ^ 4 = Real.exp (16 * K * J a) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsqrt : (Real.sqrt d) ^ 4 = d ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hd₀.le]
  simp only [A, ← pow_mul, Nat.reduceMul, mul_pow, div_pow, hexp, hsqrt]
  have hdeq : d = (t - σ) / 2 := by dsimp [d, r]; ring
  rw [hdeq]
  field_simp [ne_of_gt (sub_pos.mpr hσt)]
  ring

/-- Internal (L13227–13261, the second-chaos kernel bound of `le:curl_square_fluctuations` as
printed, direction `k`, noise window `(a, σ]`). The kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨∇^k 𝔮_B(s₁, y₁; t, x) v, ∇^k 𝔮_B(s₂, y₂; t, x) w⟩ dx`
satisfies `‖𝒦‖²_{L²(((a,σ] × 𝕋²)²; HS)} ≤ C |ι|² Gr_{[a,t]}⁸ (1 + 𝓕_{[σ,t],1})⁴ (σ − a)
(t − σ)^{−2}`: `exists_setIntegral_sum_sq_integral_inner_clm_curvatureTerminalGradientKernel_le`
with `Λ = ContinuousLinearMap.fst` (`k = 0`) or `snd` (`k = 1`), `‖Λ‖ ≤ 1`. -/
theorem exists_setIntegral_sum_sq_integral_inner_curvatureTerminalGradientKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (k : Fin 2)
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      0 ≤ a → a ≤ σ → σ < t → t ≤ T → t - a ≤ 2 →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ (curvatureTerminalGradientKernel S B q k z.1.1 z.1.2 t x (e i))
            (curvatureTerminalGradientKernel S B q k z.2.1 z.2.2 t x (e j))) ^ 2)
          ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ (curvatureTerminalGradientKernel S B q k z.1.1 z.1.2 t x (e i))
            (curvatureTerminalGradientKernel S B q k z.2.1 z.2.2 t x (e j))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 *
            Real.exp (16 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (1 + weightedCurvatureGradient01L1 S S.bracket B σ t) ^ 4 * (σ - a) /
            (t - σ) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_setIntegral_sum_sq_integral_inner_clm_curvatureTerminalGradientKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S T a σ t B q k ι _ e hB hq ha haσ hσt ht hd
  let E := OneFormVal 𝔤
  let Λ : E × E →L[ℝ] E := if k = 0 then ContinuousLinearMap.fst ℝ E E
    else ContinuousLinearMap.snd ℝ E E
  have hn : ‖Λ‖ ≤ 1 := by
    fin_cases k
    · exact ContinuousLinearMap.norm_fst_le ℝ E E
    · exact ContinuousLinearMap.norm_snd_le ℝ E E
  obtain ⟨hi, hb⟩ := h S Λ e hB hq ha haσ hσt ht hd
  have he (s : ℝ) (y x : Torus2) (v : E) : Λ (curvatureTerminalGradientKernel S B q 0 s y t x v,
        curvatureTerminalGradientKernel S B q 1 s y t x v) =
        curvatureTerminalGradientKernel S B q k s y t x v := by
    fin_cases k <;> rfl
  simp only [he] at hi hb
  refine ⟨hi, hb.trans ?_⟩
  nth_rw 2 [← mul_one (C * (Fintype.card ι : ℝ) ^ 2)]
  gcongr
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Λ) hn 4

end YangMillsGlobal
