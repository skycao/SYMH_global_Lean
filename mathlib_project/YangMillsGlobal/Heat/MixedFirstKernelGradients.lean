/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.CurvatureBackwardRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # First mixed covariant derivatives of the heat kernels -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The terminal covariant derivative differentiates in the output variable
and applies the connection on the left. -/
@[expose] noncomputable def covDTerminalKernel (C : Torus2 → W →L[ℝ] W) (j : Fin 2)
    (K : Torus2 → W →L[ℝ] W) (x : Torus2) : W →L[ℝ] W :=
  torusPartial j K x + (C x).comp (K x)

/-- The source derivative has a negative ordinary derivative and applies
the source connection on the right. -/
@[expose] noncomputable def covDSourceKernel (C : Torus2 → W →L[ℝ] W) (j : Fin 2)
    (K : Torus2 → W →L[ℝ] W) (y : Torus2) : W →L[ℝ] W :=
  -torusPartial j K y + (K y).comp (C y)

section Connection

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The connection on the representation space, as an operator-valued
coefficient for a single direction. -/
@[expose] noncomputable def kernelConnection (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (j : Fin 2) (x : Torus2) : E →L[ℝ] E :=
  (act (A x j)).toContinuousLinearMap

/-- The connection acts diagonally on the one-form carrier. -/
@[expose] noncomputable def oneFormKernelConnection (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (j : Fin 2) (x : Torus2) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  Proofs.curvatureHeatAction act (fun i l => if l = i then A x j else 0)

end Connection

namespace Proofs

private abbrev Cover2 := Fin 2 → ℝ

private noncomputable abbrev pairLift {E : Type*} (f : Torus2 → Torus2 → E)
    (p : Cover2 × Cover2) : E :=
  f (torusProj p.1) (torusProj p.2)

private theorem contDiff_pair_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ m (pairLift f)) :
    ContDiff ℝ m (pairLift (fun x z => f z x)) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

private theorem continuous_pair_of_lift {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (pairLift f)) :
    Continuous (fun p : Torus2 × Torus2 => f p.1 p.2) :=
  (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp hf

private theorem continuous_first_slice_of_pair {E : Type*} [TopologicalSpace E]
    {f : Torus2 → Torus2 → E} (hf : Continuous (pairLift f)) (x : Torus2) :
    Continuous (f x) :=
  (continuous_pair_of_lift hf).comp (continuous_const.prodMk continuous_id)

private theorem torusPartial_first_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (pairLift f)) (j : Fin 2)
    (x z : Cover2) :
    torusPartial j (fun y => f y (torusProj z)) (torusProj x) =
      fderiv ℝ (pairLift f) (x, z) (Pi.single j 1, 0) := by
  let g (v : Cover2) := (v, z)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ Cover2).prod
      (0 : Cover2 →L[ℝ] Cover2)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  have h := (hf.differentiable (by simp) (g x)).hasFDerivAt.comp x hg
  change HasFDerivAt ((fun y => f y (torusProj z)) ∘ torusProj) _ x at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem contDiff_torusPartial_first_of_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} {m : ℕ∞ω}
    (hf : ContDiff ℝ (m + 1) (pairLift f)) (j : Fin 2) :
    ContDiff ℝ m (pairLift (fun x z => torusPartial j (fun y => f y z) x)) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : Cover2))).contDiff.comp
    (hf.fderiv_right (m := m) le_rfl)
  rw [show pairLift (fun x z => torusPartial j (fun y => f y z) x) =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1, (0 : Cover2))) ∘
        fderiv ℝ (pairLift f) from
    funext (fun p => torusPartial_first_lift (hf.of_le (by simp)) j p.1 p.2)]
  exact h

private theorem torusProj_translate_first (x : Cover2) (j : Fin 2) (r : ℝ) :
    torusProj (x + r • Pi.single j 1) =
      torusProj x + Pi.single j (r : AddCircle (2 * Real.pi)) := by
  ext k
  by_cases hj : k = j
  · subst k
    simp [torusProj]
  · simp [torusProj, hj]

private theorem torusPartial_integral_of_joint_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → Torus2 → E} (hf : ContDiff ℝ 1 (pairLift f)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ∫ z, f y z) x =
      ∫ z, torusPartial j (fun y => f y z) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let x (r : ℝ) := torusProj (ξ + r • Pi.single j 1)
  let F (r : ℝ) (z : Torus2) := f (x r) z
  let D (r : ℝ) (z : Torus2) := torusPartial j (fun y => f y z) (x r)
  have hX : Continuous x := torusProj_isOpenQuotientMap.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hF : Continuous (fun p : ℝ × Torus2 => F p.1 p.2) :=
    (continuous_pair_of_lift hf.continuous).comp ((hX.comp continuous_fst).prodMk continuous_snd)
  have hD : Continuous (fun p : ℝ × Torus2 => D p.1 p.2) :=
    (continuous_pair_of_lift
      (contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hf) j).continuous).comp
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
    simpa only [F, D, x, Function.comp_def, torusPartial_first_lift hf] using h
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
    (Eventually.of_forall (fun r => (hFs r).aestronglyMeasurable))
    ((hFs 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hDs 0).aestronglyMeasurable)
    (Eventually.of_forall (fun z r hr => hM (r, z) ⟨hr, mem_univ _⟩))
    (integrable_const _)
    (Eventually.of_forall (fun z r _ => hDer z r))
  have hd := h'.2.deriv
  simp only [F, D, x, zero_smul, add_zero] at hd
  simpa only [torusPartial, torusProj_translate_first] using hd

private theorem fundamental_contDiff_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn L T K) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ContDiff ℝ (⊤ : ℕ∞) (pairLift (fun y x => K s y t x)) :=
  hK.1.comp_contDiff
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun _ => ⟨hs, hst, ht⟩)

private theorem torusPartial_clm_comp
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

private theorem contDiff_pair_first_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ∞ω} {f : Torus2 → Torus2 → E}
    (hf : ContDiff ℝ m (pairLift f)) (x : Torus2) :
    ContDiff ℝ m (f x ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  exact hf.comp (contDiff_const.prodMk contDiff_id)

private theorem contDiff_pair_second_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ∞ω} {f : Torus2 → Torus2 → E}
    (hf : ContDiff ℝ m (pairLift f)) (z : Torus2) :
    ContDiff ℝ m ((fun x => f x z) ∘ torusProj) :=
  contDiff_pair_first_slice (contDiff_pair_swap hf) z

variable [CompleteSpace W]

private theorem covDTerminalKernel_comp_integral
    {A : Torus2 → Torus2 → W →L[ℝ] W} (hA : ContDiff ℝ 1 (pairLift A))
    {B : Torus2 → W →L[ℝ] W} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (C : Torus2 → W →L[ℝ] W) (j : Fin 2) (x : Torus2) :
    covDTerminalKernel C j (fun x => ∫ z, (A z x).comp (B z)) x =
      ∫ z, (covDTerminalKernel C j (A z) x).comp (B z) := by
  let c := ContinuousLinearMap.compL ℝ W W W
  let F (x z : Torus2) := (A z x).comp (B z)
  let P (z : Torus2) := torusPartial j (fun x => F x z) x
  have hF : ContDiff ℝ 1 (pairLift F) :=
    (c.contDiff.comp (contDiff_pair_swap hA)).clm_apply (hB.comp contDiff_snd)
  have hFx := continuous_first_slice_of_pair hF.continuous x
  have hP : Continuous P := continuous_first_slice_of_pair
    (contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hF) j).continuous x
  have hPz (z : Torus2) : P z = (torusPartial j (A z) x).comp (B z) := by
    exact torusPartial_clm_comp (c.flip (B z)) (contDiff_pair_first_slice hA z) j x
  change torusPartial j (fun x => ∫ z, F x z) x + c (C x) (∫ z, F x z) = _
  rw [torusPartial_integral_of_joint_contDiff hF]
  rw [← (c (C x)).integral_comp_comm
    (hFx.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ z, P z) + (∫ z, ((c (C x)) ∘ F x) z) = _
  rw [← integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((c (C x)).continuous.comp hFx).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with z
  change P z + (C x).comp (F x z) = _
  rw [hPz, covDTerminalKernel, ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_assoc]

private theorem covDSourceKernel_comp_integral
    {A : Torus2 → W →L[ℝ] W} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {B : Torus2 → Torus2 → W →L[ℝ] W} (hB : ContDiff ℝ 1 (pairLift B))
    (C : Torus2 → W →L[ℝ] W) (j : Fin 2) (y : Torus2) :
    covDSourceKernel C j (fun y => ∫ z, (A z).comp (B y z)) y =
      ∫ z, (A z).comp (covDSourceKernel C j (fun y => B y z) y) := by
  let c := ContinuousLinearMap.compL ℝ W W W
  let F (y z : Torus2) := (A z).comp (B y z)
  let P (z : Torus2) := torusPartial j (fun y => F y z) y
  let M := c.flip (C y)
  have hF : ContDiff ℝ 1 (pairLift F) :=
    (c.contDiff.comp (hA.comp contDiff_snd)).clm_apply hB
  have hFy := continuous_first_slice_of_pair hF.continuous y
  have hP : Continuous P := continuous_first_slice_of_pair
    (contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hF) j).continuous y
  have hPz (z : Torus2) : P z = (A z).comp (torusPartial j (fun y => B y z) y) :=
    torusPartial_clm_comp (c (A z)) (contDiff_pair_second_slice hB z) j y
  change -torusPartial j (fun y => ∫ z, F y z) y + M (∫ z, F y z) = _
  rw [torusPartial_integral_of_joint_contDiff hF, ← integral_neg]
  rw [← M.integral_comp_comm (hFy.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ z, (-P) z) + (∫ z, (M ∘ F y) z) = _
  rw [← integral_add ((hP.neg).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((M.continuous.comp hFy).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with z
  change -P z + (F y z).comp (C y) = _
  rw [hPz, covDSourceKernel, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_assoc]

omit [CompleteSpace W] in
private theorem contDiff_covDTerminalKernel_source
    {A : Torus2 → Torus2 → W →L[ℝ] W} (hA : ContDiff ℝ 2 (pairLift A))
    (C : Torus2 → W →L[ℝ] W) (j : Fin 2) (x : Torus2) :
    ContDiff ℝ 1 ((fun z => covDTerminalKernel C j (A z) x) ∘ torusProj) := by
  have hD := contDiff_torusPartial_first_of_pair (m := 1) (contDiff_pair_swap hA) j
  exact (contDiff_pair_first_slice hD x).add
    ((ContinuousLinearMap.compL ℝ W W W (C x)).contDiff.comp
      (contDiff_pair_second_slice (hA.of_le one_le_two) x))

private theorem covDSource_covDTerminal_comp_integral
    {K H A : Torus2 → Torus2 → W →L[ℝ] W}
    (hH : ContDiff ℝ 1 (pairLift H)) (hA : ContDiff ℝ 2 (pairLift A))
    (h : ∀ y x, K y x = ∫ z, (A z x).comp (H y z))
    (Cₛ Cₜ : Torus2 → W →L[ℝ] W) (i j : Fin 2) (y x : Torus2) :
    covDSourceKernel Cₛ i (fun z => covDTerminalKernel Cₜ j (K z) x) y =
      ∫ z, (covDTerminalKernel Cₜ j (A z) x).comp
        (covDSourceKernel Cₛ i (fun y => H y z) y) := by
  have hTerm (z : Torus2) : covDTerminalKernel Cₜ j (K z) x =
      ∫ w, (covDTerminalKernel Cₜ j (A w) x).comp (H z w) := by
    rw [show K z = (fun x => ∫ w, (A w x).comp (H z w)) from funext (h z)]
    exact covDTerminalKernel_comp_integral (hA.of_le one_le_two)
      (contDiff_pair_first_slice hH z) Cₜ j x
  rw [funext hTerm]
  exact covDSourceKernel_comp_integral (contDiff_covDTerminalKernel_source hA Cₜ j x) hH Cₛ i y

section YangMills

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Mixed endpoint differentiation of the actual scalar kernel composition. -/
theorem covDSource_covDTerminal_isCovHeatKernel_comp
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s r t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (i j : Fin 2) (y x : Torus2) :
    covDSourceKernel (kernelConnection act (B s) i) i
        (fun z => covDTerminalKernel (kernelConnection act (B t) j) j (p s z t) x) y =
      ∫ z, (covDTerminalKernel (kernelConnection act (B t) j) j (p r z t) x).comp
        (covDSourceKernel (kernelConnection act (B s) i) i (fun y => p s y r z) y) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : ℝ × Cover2 => B u.1 (torusProj u.2)) (Icc r T ×ˢ univ) :=
    hB.1.mono (fun _ hu => ⟨⟨(hs.trans hsr).trans_le hu.1.1, hu.1.2⟩, hu.2⟩)
  have h := (show IsFundamentalSolOn (fun r => covLap act (B r)) T p from hp)
  exact covDSource_covDTerminal_comp_integral
    ((fundamental_contDiff_pair h hs hsr (hrt.le.trans ht)).of_le (by simp))
    ((fundamental_contDiff_pair h (hs.trans hsr) hrt ht).of_le (by simp))
    (isCovHeatKernel_comp act hskew hp hs hsr hrt ht hBs) _ _ i j y x

/-- Mixed endpoint differentiation of the actual one-form curvature kernel
composition. Both derivatives act through the diagonal connection. -/
theorem covDSource_covDTerminal_isCovHeatKernelCurv_comp
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s r t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s)
    (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (i j : Fin 2) (y x : Torus2) :
    covDSourceKernel (oneFormKernelConnection act (B s) i) i
        (fun z => covDTerminalKernel (oneFormKernelConnection act (B t) j) j (q s z t) x) y =
      ∫ z, (covDTerminalKernel (oneFormKernelConnection act (B t) j) j (q r z t) x).comp
        (covDSourceKernel (oneFormKernelConnection act (B s) i) i (fun y => q s y r z) y) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : ℝ × Cover2 => B u.1 (torusProj u.2)) (Icc r T ×ˢ univ) :=
    hB.1.mono (fun _ hu => ⟨⟨(hs.trans hsr).trans_le hu.1.1, hu.1.2⟩, hu.2⟩)
  have h := (show IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q from hq)
  exact covDSource_covDTerminal_comp_integral
    ((fundamental_contDiff_pair h hs hsr (hrt.le.trans ht)).of_le (by simp))
    ((fundamental_contDiff_pair h (hs.trans hsr) hrt ht).of_le (by simp))
    (isCovHeatKernelCurv_comp S act hskew hq hs hsr hrt ht hBs) _ _ i j y x

private theorem oneFormKernelConnection_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (j : Fin 2) (x : Torus2) (u : OneFormVal E) (i : Fin 2) :
    oneFormKernelConnection act A j x u i = act (A x j) (u i) := by
  classical
  change ∑ l : Fin 2, act (if l = i then A x j else 0) (u l) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [hli]
  · simp

private theorem oneFormKernelConnection_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (A : Torus2 → OneFormVal 𝔨) (j : Fin 2) (x : Torus2)
    (u v : OneFormVal E) :
    inner ℝ (oneFormKernelConnection act A j x u) v =
      -inner ℝ u (oneFormKernelConnection act A j x v) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, oneFormKernelConnection_apply,
    hskew (A x j) (u 0) (v 0), hskew (A x j) (u 1) (v 1)]
  ring

end YangMills

omit [CompleteSpace W] in
/-- Internal. Pointwise form of the terminal covariant derivative of a kernel: for `K` with a
`C¹` lift, `(covDTerminalKernel C j K)(x) w = ∂_j (K · w)(x) + C(x) (K(x) w)`. -/
theorem covDTerminalKernel_apply
    (C : Torus2 → W →L[ℝ] W) {K : Torus2 → W →L[ℝ] W}
    (hK : ContDiff ℝ 1 (K ∘ torusProj)) (j : Fin 2) (x : Torus2) (w : W) :
    covDTerminalKernel C j K x w =
      torusPartial j (fun z => K z w) x + C x (K x w) := by
  rw [covDTerminalKernel, add_apply, ContinuousLinearMap.comp_apply]
  exact congrArg (· + C x (K x w))
    (torusPartial_clm_comp (ContinuousLinearMap.apply ℝ W w) hK j x).symm

private theorem adjoint_eq_neg_of_inner_skew (L : W →L[ℝ] W)
    (hL : ∀ u v, inner ℝ (L u) v = -inner ℝ u (L v)) : L.adjoint = -L := by
  ext v
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply,
    inner_neg_left, hL v u, neg_neg]

private theorem covDSourceKernel_adjoint_apply
    (C : Torus2 → W →L[ℝ] W) {K : Torus2 → W →L[ℝ] W}
    (hK : ContDiff ℝ 1 (K ∘ torusProj)) (j : Fin 2) (y : Torus2) (w : W)
    (hC : ∀ u v, inner ℝ (C y u) v = -inner ℝ u (C y v)) :
    (covDSourceKernel C j K y).adjoint w =
      -(torusPartial j (fun z => (K z).adjoint w) y + C y ((K y).adjoint w)) := by
  let Ad : (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  let A := (ContinuousLinearMap.apply ℝ W w).comp Ad
  have hP := torusPartial_clm_comp A hK j y
  change torusPartial j (fun z => (K z).adjoint w) y =
    (torusPartial j K y).adjoint w at hP
  rw [hP, covDSourceKernel, map_add, map_neg, add_apply,
    neg_apply, ContinuousLinearMap.adjoint_comp,
    adjoint_eq_neg_of_inner_skew (C y) hC, ContinuousLinearMap.comp_apply,
    neg_apply, neg_add]

private theorem norm_oneForm_component_derivative_le
    {𝔨 E : Type*} [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    ‖torusPartial j u x + oneFormKernelConnection act A j x (u x)‖ ≤
      ‖covariantGradientOneForm act A u x‖ := by
  let U := torusPartial j u x + oneFormKernelConnection act A j x (u x)
  let G := covariantGradientOneForm act A u x
  have hEq (i : Fin 2) : U i = G i j := by
    have h := torusPartial_clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i) hu j x
    change torusPartial j (fun y => u y i) x = (torusPartial j u x) i at h
    change (torusPartial j u x) i + oneFormKernelConnection act A j x (u x) i =
      torusPartial j (fun y => u y i) x + act (A x j) (u x i)
    rw [h, oneFormKernelConnection_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖U‖ ^ 2 ≤ ‖G‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2 _ U, PiLp.norm_sq_eq_of_L2 _ G]
  exact Finset.sum_le_sum fun i _ => by
    rw [hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (G i) j) 2

private theorem circle_heat_le_double_time_weighted {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d z ≤ Real.sqrt 2 * Real.exp (-‖z‖ ^ 2 / (8 * d)) *
      circleHeatKernel (2 * d) z := by
  induction z using QuotientAddGroup.induction_on with
  | H ξ =>
    let z := (ξ : AddCircle (2 * Real.pi))
    let X (k : ℤ) := ξ + (k : ℝ) * (2 * Real.pi)
    let f (k : ℤ) := Real.exp (-(X k) ^ 2 / (4 * d))
    let g (k : ℤ) := Real.exp (-(X k) ^ 2 / (4 * (2 * d)))
    let A := Real.exp (-‖z‖ ^ 2 / (8 * d))
    have hd₂ : 0 < 2 * d := by positivity
    have hg : Summable g := by
      by_contra h
      have hpos := circleHeatKernel_pos (2 * d) hd₂ z
      rw [circleHeatKernel_coe (2 * d) ξ hd₂] at hpos
      change 0 < (Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' k, g k at hpos
      rw [tsum_eq_zero_of_not_summable h, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    have hle (k : ℤ) : f k ≤ A * g k := by
      have hcast : (X k : AddCircle (2 * Real.pi)) = z := by
        dsimp only [X, z]
        rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, add_zero]
      have hnorm : ‖z‖ ≤ ‖X k‖ := by
        rw [← hcast]
        exact QuotientAddGroup.norm_mk_le_norm
      have hsq : ‖z‖ ^ 2 ≤ (X k) ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg z) hnorm 2
      have hdiv : -(X k) ^ 2 / (8 * d) ≤ -‖z‖ ^ 2 / (8 * d) := by
        simpa only [neg_div] using
          neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * d))
      dsimp only [f, g, A]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show 4 * (2 * d) = 8 * d by ring,
        show -(X k) ^ 2 / (4 * d) = -(X k) ^ 2 / (8 * d) + -(X k) ^ 2 / (8 * d) by
          field_simp [ne_of_gt hd]
          ring]
      exact add_le_add hdiv le_rfl
    have hf : Summable f := (hg.mul_left A).of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle
    have hSum := hf.tsum_le_tsum hle (hg.mul_left A)
    rw [tsum_mul_left] at hSum
    have hPre : (Real.sqrt (4 * Real.pi * d))⁻¹ =
        Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ := by
      rw [show 4 * Real.pi * (2 * d) = 2 * (4 * Real.pi * d) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [show Real.sqrt (4 * Real.pi * d) ≠ 0 by positivity,
        show Real.sqrt (2 : ℝ) ≠ 0 by positivity]
    change circleHeatKernel d z ≤ Real.sqrt 2 * A * circleHeatKernel (2 * d) z
    rw [circleHeatKernel_coe d ξ hd, circleHeatKernel_coe (2 * d) ξ hd₂]
    change (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' k, f k) ≤
      Real.sqrt 2 * A * ((Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' k, g k)
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * d))⁻¹ * (A * ∑' k, g k) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by rw [hPre]; ring

private theorem torus_heat_le_double_time_weighted {d : ℝ} (hd : 0 < d) (z : Torus2) :
    torusHeatKernel d z ≤ 2 * Real.exp (-‖z‖ ^ 2 / (8 * d)) * torusHeatKernel (2 * d) z := by
  let S := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2
  have hn : ‖z‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr
    intro j
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mp
    rw [Real.sq_sqrt (show 0 ≤ S by dsimp only [S]; positivity)]
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hs : ‖z‖ ^ 2 ≤ S := by
    simpa only [Real.sq_sqrt (show 0 ≤ S by dsimp only [S]; positivity)] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hExp : Real.exp (-S / (8 * d)) ≤ Real.exp (-‖z‖ ^ 2 / (8 * d)) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using
      neg_le_neg (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 8 * d))
  have hd₂ : 0 < 2 * d := by positivity
  calc
    _ = circleHeatKernel d (z 0) * circleHeatKernel d (z 1) := by
      rw [torusHeatKernel, Fin.prod_univ_two]
    _ ≤ (Real.sqrt 2 * Real.exp (-‖z 0‖ ^ 2 / (8 * d)) * circleHeatKernel (2 * d) (z 0)) *
        (Real.sqrt 2 * Real.exp (-‖z 1‖ ^ 2 / (8 * d)) * circleHeatKernel (2 * d) (z 1)) :=
      mul_le_mul (circle_heat_le_double_time_weighted hd _)
        (circle_heat_le_double_time_weighted hd _)
        (circleHeatKernel_pos d hd _).le
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
          (circleHeatKernel_pos (2 * d) hd₂ (z 0)).le)
    _ = 2 * Real.exp (-S / (8 * d)) * torusHeatKernel (2 * d) z := by
      rw [torusHeatKernel, Fin.prod_univ_two]
      calc
        _ = (Real.sqrt 2) ^ 2 *
            (Real.exp (-‖z 0‖ ^ 2 / (8 * d)) * Real.exp (-‖z 1‖ ^ 2 / (8 * d))) *
            (circleHeatKernel (2 * d) (z 0) * circleHeatKernel (2 * d) (z 1)) := by ring
        _ = _ := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_add]
          have hsum : -‖z 0‖ ^ 2 / (8 * d) + -‖z 1‖ ^ 2 / (8 * d) = -S / (8 * d) := by
            dsimp only [S]
            ring
          rw [hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (by norm_num)) (torusHeatKernel_pos hd₂ _).le

private theorem sqrt_torus_heat_le_double_time {d : ℝ} (hd : 0 < d) (z : Torus2) :
    Real.sqrt (torusHeatKernel d z) ≤
      Real.sqrt 2 * Real.exp (-‖z‖ ^ 2 / (16 * d)) * Real.sqrt (torusHeatKernel (2 * d) z) := by
  have h : (Real.exp (-‖z‖ ^ 2 / (16 * d))) ^ 2 = Real.exp (-‖z‖ ^ 2 / (8 * d)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (torusHeatKernel_pos hd _).le,
    Real.sq_sqrt (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le, h]
  exact torus_heat_le_double_time_weighted hd z

/-- The overlap of two square-root heat profiles at the same lag keeps
Gaussian decay at the full lag and has a constant spatial integral. -/
theorem integral_sqrt_torusHeatKernel_mul_sqrt_le_gaussian {d : ℝ} (hd : 0 < d)
    (x y : Torus2) :
    (∫ z, Real.sqrt (torusHeatKernel d (x - z)) * Real.sqrt (torusHeatKernel d (z - y))) ≤
      2 * Real.exp (-(dist x y) ^ 2 / (32 * d)) := by
  let f (z : Torus2) := Real.sqrt (torusHeatKernel d (x - z)) *
    Real.sqrt (torusHeatKernel d (z - y))
  let Kx (z : Torus2) := torusHeatKernel (2 * d) (x - z)
  let Ky (z : Torus2) := torusHeatKernel (2 * d) (z - y)
  let Q := Real.exp (-(dist x y) ^ 2 / (32 * d))
  have h₂d : 0 < 2 * d := by positivity
  have hfx : Continuous (fun z : Torus2 => torusHeatKernel d (x - z)) :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hfy : Continuous (fun z : Torus2 => torusHeatKernel d (z - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  have hf : Continuous f :=
    (Real.continuous_sqrt.comp hfx).mul (Real.continuous_sqrt.comp hfy)
  have hx : Continuous Kx :=
    (continuous_torusHeatKernel h₂d).comp (continuous_const.sub continuous_id)
  have hy : Continuous Ky :=
    (continuous_torusHeatKernel h₂d).comp (continuous_id.sub continuous_const)
  have hxi : Integrable Kx volume := hx.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hyi : Integrable Ky volume := hy.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPoint (z : Torus2) : f z ≤ Q * (Kx z + Ky z) := by
    let A := ‖x - z‖
    let B := ‖z - y‖
    let p := Real.sqrt (Kx z)
    let q := Real.sqrt (Ky z)
    have hTriangle : dist x y ≤ A + B := by
      simpa only [A, B, dist_eq_norm] using dist_triangle x z y
    have hsq : (dist x y) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := calc
      _ ≤ (A + B) ^ 2 := pow_le_pow_left₀ dist_nonneg hTriangle 2
      _ ≤ _ := by nlinarith [sq_nonneg (A - B)]
    have hE : Real.exp (-A ^ 2 / (16 * d)) * Real.exp (-B ^ 2 / (16 * d)) ≤ Q := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show -A ^ 2 / (16 * d) + -B ^ 2 / (16 * d) =
        -(2 * (A ^ 2 + B ^ 2)) / (32 * d) by field_simp [ne_of_gt hd]; ring]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have hp : 0 ≤ p := Real.sqrt_nonneg _
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hY : 2 * (p * q) ≤ Kx z + Ky z := by
      have hx' : p ^ 2 = Kx z := Real.sq_sqrt (torusHeatKernel_pos h₂d _).le
      have hy' : q ^ 2 = Ky z := Real.sq_sqrt (torusHeatKernel_pos h₂d _).le
      nlinarith only [hx', hy', sq_nonneg (p - q)]
    calc
      _ ≤ (Real.sqrt 2 * Real.exp (-A ^ 2 / (16 * d)) * p) *
          (Real.sqrt 2 * Real.exp (-B ^ 2 / (16 * d)) * q) :=
        mul_le_mul (sqrt_torus_heat_le_double_time hd _) (sqrt_torus_heat_le_double_time hd _)
          (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (Real.exp (-A ^ 2 / (16 * d)) * Real.exp (-B ^ 2 / (16 * d))) * (p * q) := by
        calc
          _ = (Real.sqrt 2) ^ 2 *
              (Real.exp (-A ^ 2 / (16 * d)) * Real.exp (-B ^ 2 / (16 * d))) * (p * q) :=
            by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * Q * (p * q) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (by norm_num)) (mul_nonneg hp hq)
      _ ≤ _ := by
        rw [show 2 * Q * (p * q) = Q * (2 * (p * q)) by ring]
        exact mul_le_mul_of_nonneg_left hY (Real.exp_nonneg _)
  change (∫ z, f z) ≤ 2 * Q
  calc
    _ ≤ ∫ z, Q * (Kx z + Ky z) := integral_mono
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) ((hxi.add hyi).const_mul _) hPoint
    _ = Q * ((∫ z, Kx z) + ∫ z, Ky z) := by
      rw [integral_const_mul, integral_add hxi hyi]
    _ = _ := by
      dsimp only [Kx, Ky]
      rw [integral_sub_left_eq_self (torusHeatKernel (2 * d)) volume x,
        integral_sub_right_eq_self (torusHeatKernel (2 * d)) y,
        integral_torusHeatKernel h₂d]
      ring

omit [CompleteSpace W] in
private theorem continuous_covDSourceKernel_terminal
    {H : Torus2 → Torus2 → W →L[ℝ] W} (hH : ContDiff ℝ 1 (pairLift H))
    (C : Torus2 → W →L[ℝ] W) (i : Fin 2) (y : Torus2) :
    Continuous (fun z => covDSourceKernel C i (fun u => H u z) y) := by
  have hD := contDiff_torusPartial_first_of_pair (m := 0) (by simpa using hH) i
  exact (continuous_first_slice_of_pair hD.continuous y).neg.add
    ((continuous_first_slice_of_pair hH.continuous y).clm_comp_const (C y))

omit [CompleteSpace W] in
private theorem opNorm_le_sqrt_ratio_mul_sqrt_of_sq
    (A : W →L[ℝ] W) {C d K : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hK : 0 ≤ K)
    (h : ∀ w, ‖A w‖ ^ 2 ≤ C * ‖w‖ ^ 2 * K / d) :
    ‖A‖ ≤ (Real.sqrt C / Real.sqrt d) * Real.sqrt K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt hC, Real.sq_sqrt hd.le, Real.sq_sqrt hK]
  calc
    _ ≤ C * ‖w‖ ^ 2 * K / d := h w
    _ = _ := by ring

omit [CompleteSpace W] in
private theorem norm_integral_comp_le_gaussian {d A B : ℝ} (hd : 0 < d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Torus2)
    {L H : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hH : Continuous H)
    (hLt : ∀ z, ‖L z‖ ≤ A * Real.sqrt (torusHeatKernel d (x - z)))
    (hHs : ∀ z, ‖H z‖ ≤ B * Real.sqrt (torusHeatKernel d (z - y))) :
    ‖∫ z, (L z).comp (H z)‖ ≤ 2 * A * B * Real.exp (-(dist x y) ^ 2 / (32 * d)) := by
  let f (z : Torus2) := Real.sqrt (torusHeatKernel d (x - z)) *
    Real.sqrt (torusHeatKernel d (z - y))
  have hf : Continuous f := (Real.continuous_sqrt.comp ((continuous_torusHeatKernel hd).comp
    (continuous_const.sub continuous_id))).mul
    (Real.continuous_sqrt.comp ((continuous_torusHeatKernel hd).comp
      (continuous_id.sub continuous_const)))
  calc
    _ ≤ ∫ z, ‖(L z).comp (H z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (A * B) * f z := by
      refine integral_mono ((hL.clm_comp hH).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((hf.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (fun z => ?_)
      calc
        _ ≤ ‖L z‖ * ‖H z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (A * Real.sqrt (torusHeatKernel d (x - z))) *
          (B * Real.sqrt (torusHeatKernel d (z - y))) :=
          mul_le_mul (hLt z) (hHs z) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [f]; ring
    _ = (A * B) * ∫ z, f z := integral_const_mul _ _
    _ ≤ (A * B) * (2 * Real.exp (-(dist x y) ^ 2 / (32 * d))) :=
      mul_le_mul_of_nonneg_left (integral_sqrt_torusHeatKernel_mul_sqrt_le_gaussian hd x y)
        (mul_nonneg hA hB)
    _ = _ := by ring

private theorem reduce_midpoint_denominator {s t A B : ℝ} (hs : 0 < s) (hst : s < t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Torus2) :
    let d := (t - s) / 2
    2 * (A / d) * (B / Real.sqrt (min s d * d)) * Real.exp (-(dist x y) ^ 2 / (32 * d)) ≤
      8 * A * B * Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
        ((t - s) * Real.sqrt (min s (t - s) * (t - s))) := by
  let τ := t - s
  let d := τ / 2
  let m := min s τ
  let m' := min s d
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * τ))
  have hτ : 0 < τ := sub_pos.mpr hst
  have hd : 0 < d := by dsimp only [d]; positivity
  have hm : 0 < m := lt_min hs hτ
  have hm' : 0 < m' := lt_min hs hd
  have hh : m / 2 ≤ m' := by
    apply le_min
    · exact (div_le_self hm.le (by norm_num)).trans (min_le_left _ _)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hroot : Real.sqrt (m * τ) / 2 ≤ Real.sqrt (m' * d) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt (mul_nonneg hm.le hτ.le), Real.sq_sqrt (mul_nonneg hm'.le hd.le)]
    calc
      _ = (m / 2) * d := by dsimp only [d]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hd.le
  have hden : (τ * Real.sqrt (m * τ)) / 4 ≤ d * Real.sqrt (m' * d) := calc
    _ = d * (Real.sqrt (m * τ) / 2) := by dsimp only [d]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot hd.le
  have hq : Real.exp (-(dist x y) ^ 2 / (32 * d)) = Q := by
    dsimp only [Q, d]
    congr 2
    ring
  change 2 * (A / d) * (B / Real.sqrt (m' * d)) *
    Real.exp (-(dist x y) ^ 2 / (32 * d)) ≤ 8 * A * B * Q / (τ * Real.sqrt (m * τ))
  rw [hq]
  calc
    _ = (2 * A * B * Q) / (d * Real.sqrt (m' * d)) := by
      field_simp [ne_of_gt hd, show Real.sqrt (m' * d) ≠ 0 by positivity]
    _ ≤ (2 * A * B * Q) / ((τ * Real.sqrt (m * τ)) / 4) :=
      div_le_div_of_nonneg_left (by dsimp only [Q]; positivity) (by positivity) hden
    _ = _ := by
      field_simp [show τ * Real.sqrt (m * τ) ≠ 0 by positivity]
      ring

private theorem norm_integral_comp_le_gaussian_of_endpoint_squares
    {s t C D : ℝ} (hs : 0 < s) (hst : s < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (x y : Torus2) {L H : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hH : Continuous H)
    (hLt : ∀ z w, ‖L z w‖ ^ 2 ≤ C * ‖w‖ ^ 2 *
      torusHeatKernel ((t - s) / 2) (x - z) / ((t - s) / 2) ^ 2)
    (hHs : ∀ z w, ‖(H z).adjoint w‖ ^ 2 ≤ D * ‖w‖ ^ 2 *
      torusHeatKernel ((t - s) / 2) (z - y) / (min s ((t - s) / 2) * ((t - s) / 2))) :
    ‖∫ z, (L z).comp (H z)‖ ≤
      8 * Real.sqrt C * Real.sqrt D * Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
        ((t - s) * Real.sqrt (min s (t - s) * (t - s))) := by
  let d := (t - s) / 2
  have hd : 0 < d := div_pos (sub_pos.mpr hst) (by norm_num)
  have hm : 0 < min s d := lt_min hs hd
  have hLt' (z : Torus2) : ‖L z‖ ≤ (Real.sqrt C / d) * Real.sqrt (torusHeatKernel d (x - z)) := by
    have h := opNorm_le_sqrt_ratio_mul_sqrt_of_sq (L z) hC (pow_pos hd 2)
      (torusHeatKernel_pos hd (x - z)).le (hLt z)
    simpa only [Real.sqrt_sq hd.le] using h
  have hHs' (z : Torus2) : ‖H z‖ ≤
      (Real.sqrt D / Real.sqrt (min s d * d)) * Real.sqrt (torusHeatKernel d (z - y)) := by
    rw [← (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (H z)]
    exact opNorm_le_sqrt_ratio_mul_sqrt_of_sq (H z).adjoint hD (mul_pos hm hd)
      (torusHeatKernel_pos hd (z - y)).le (hHs z)
  exact (norm_integral_comp_le_gaussian hd (by positivity) (by positivity)
    x y hL hH hLt' hHs').trans (reduce_midpoint_denominator hs hst
      (Real.sqrt_nonneg C) (Real.sqrt_nonneg D) x y)

section YangMills

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem source_control_nonneg
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    0 ≤ sourceCovariantGradientControlSq S act B s r :=
  add_nonneg (intervalIntegral.integral_nonneg hsr (fun _ hv =>
    mul_nonneg (hs.trans hv.1) (sq_nonneg _))) (sq_nonneg _)

/-- The first mixed scalar derivative in operator norm. The terminal curvature
control is measured on the terminal half of the interval, and the reverse
curvature control is measured on the source half. -/
theorem exists_norm_covDSource_covDTerminal_isCovHeatKernel_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (i j : Fin 2) (y x : Torus2),
      let r := (s + t) / 2
      ‖covDSourceKernel (kernelConnection act (B s) i) i
        (fun z => covDTerminalKernel (kernelConnection act (B t) j) j (p s z t) x) y‖ ≤
        C * Real.sqrt (1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 *
            weightedCurvature01L2Sq S B r t) *
          Real.sqrt (1 + sourceCovariantGradientControlSq S act B s r) *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
            ((t - s) * Real.sqrt (min s (t - s) * (t - s))) := by
  obtain ⟨C, hC, hTerm⟩ :=
    exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq
      (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  obtain ⟨D, hD, hSource⟩ := exists_norm_covariantGradient_adjoint_sq_le_sourceControl
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨8 * Real.sqrt C * Real.sqrt D, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone i j y x
  let r := (s + t) / 2
  let d := (t - s) / 2
  let Cₛ := kernelConnection act (B s) i
  let Cₜ := kernelConnection act (B t) j
  let L (z : Torus2) := covDTerminalKernel Cₜ j (p r z t) x
  let H (z : Torus2) := covDSourceKernel Cₛ i (fun y => p s y r z) y
  let A := 1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B r t
  let G := 1 + sourceCovariantGradientControlSq S act B s r
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hdₛ : r - s = d := by dsimp only [r, d]; ring
  have hdₜ : t - r = d := by dsimp only [r, d]; ring
  have hA' : 0 ≤ weightedCurvature01L2Sq S B r t :=
    intervalIntegral.integral_nonneg hrt.le
      (fun _ h => mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg _))
  have hA : 0 ≤ A := add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hA')
  have hG : 0 ≤ G := add_nonneg zero_le_one (source_control_nonneg S act B hs.le hsr.le)
  have hp' := (show IsFundamentalSolOn (fun r => covLap act (B r)) T p from hp)
  have hLt := fundamental_contDiff_pair hp' (hs.trans hsr) hrt ht
  have hHt := fundamental_contDiff_pair hp' hs hsr (hrt.le.trans ht)
  have hL : Continuous L := continuous_of_continuous_comp_torusProj
    (contDiff_covDTerminalKernel_source (hLt.of_le (by simp)) Cₜ j x).continuous
  have hH : Continuous H :=
    continuous_covDSourceKernel_terminal (hHt.of_le (by simp)) Cₛ i y
  have hT (z : Torus2) (w : E) :
      ‖L z w‖ ^ 2 ≤ (C * A) * ‖w‖ ^ 2 * torusHeatKernel d (x - z) / d ^ 2 := by
    have h := hTerm S act hact hskew hB hp (hs.trans hsr) hrt ht (by linarith) z x w
    rw [hdₜ] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans h
    dsimp only [L]
    rw [covDTerminalKernel_apply Cₜ (contDiff_pair_first_slice (hLt.of_le (by simp)) z)]
    exact PiLp.norm_apply_le (covariantGradient act (B t) (fun z' => p r z t z' w) x) j
  have hS (z : Torus2) (w : E) : ‖(H z).adjoint w‖ ^ 2 ≤
      (D * G) * ‖w‖ ^ 2 * torusHeatKernel d (z - y) / (min s d * d) := by
    have h := hSource S act hact hskew hB hp hs hsr (hrt.le.trans ht) (by linarith) y z w
    rw [hdₛ] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans h
    dsimp only [H]
    rw [covDSourceKernel_adjoint_apply Cₛ
      (contDiff_pair_second_slice (hHt.of_le (by simp)) z) i y w (hskew (B s y i)), norm_neg]
    exact PiLp.norm_apply_le
      (covariantGradient act (B s) (fun z' => (p s z' r z).adjoint w) y) i
  dsimp only
  rw [covDSource_covDTerminal_isCovHeatKernel_comp S act hskew hB hp hs hsr hrt ht]
  calc
    _ ≤ 8 * Real.sqrt (C * A) * Real.sqrt (D * G) *
        Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
          ((t - s) * Real.sqrt (min s (t - s) * (t - s))) :=
      norm_integral_comp_le_gaussian_of_endpoint_squares hs hst
        (mul_nonneg hC.le hA) (mul_nonneg hD.le hG) x y hL hH hT hS
    _ = _ := by
      rw [Real.sqrt_mul hC.le, Real.sqrt_mul hD.le]
      change _ = (8 * Real.sqrt C * Real.sqrt D) * Real.sqrt A * Real.sqrt G * _ / _
      ring

private theorem sqrt_exp_two_mul (v : ℝ) : Real.sqrt (Real.exp (2 * v)) = Real.exp v := by
  rw [two_mul, Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_nonneg _)]

/-- The first mixed derivative of the curved kernel in operator norm,
with the integrated curvature potential on both time intervals. -/
theorem exists_norm_covDSource_covDTerminal_isCovHeatKernelCurv_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (i j : Fin 2) (y x : Torus2),
      let r := (s + t) / 2
      let κ := fun u => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B u) z‖
      ‖covDSourceKernel (oneFormKernelConnection act (B s) i) i
        (fun z => covDTerminalKernel (oneFormKernelConnection act (B t) j) j (q s z t) x) y‖ ≤
        C * Real.exp (2 * (∫ u in r..t, κ u) + ∫ u in s..r, κ u) *
          Real.sqrt (1 + (weightedCurvatureGradient01L1 S act B r t) ^ 2) *
          Real.sqrt (1 + sourceCovariantGradientControlSq S act B s r) *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
            ((t - s) * Real.sqrt (min s (t - s) * (t - s))) := by
  obtain ⟨C, hC, hTerm⟩ := exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_sq_le
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  obtain ⟨D, hD, hSource⟩ := exists_norm_covariantGradientOneForm_curv_adjoint_sq_le_sourceControl
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨8 * Real.sqrt C * Real.sqrt D, by positivity, ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone i j y x
  let r := (s + t) / 2
  let d := (t - s) / 2
  let Cₛ := oneFormKernelConnection act (B s) i
  let Cₜ := oneFormKernelConnection act (B t) j
  let L (z : Torus2) := covDTerminalKernel Cₜ j (q r z t) x
  let H (z : Torus2) := covDSourceKernel Cₛ i (fun y => q s y r z) y
  let κ (u : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B u) z‖
  let Iₜ := ∫ u in r..t, κ u
  let Iₛ := ∫ u in s..r, κ u
  let A := 1 + (weightedCurvatureGradient01L1 S act B r t) ^ 2
  let G := 1 + sourceCovariantGradientControlSq S act B s r
  let Ct := Real.exp (4 * Iₜ) * (C * A)
  let Cs := Real.exp (2 * Iₛ) * (D * G)
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hdₛ : r - s = d := by dsimp only [r, d]; ring
  have hdₜ : t - r = d := by dsimp only [r, d]; ring
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := add_nonneg zero_le_one (source_control_nonneg S act B hs.le hsr.le)
  have hCt : 0 ≤ Ct := mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC.le hA)
  have hCs : 0 ≤ Cs := mul_nonneg (Real.exp_nonneg _) (mul_nonneg hD.le hG)
  have hq' := (show IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q from hq)
  have hLt := fundamental_contDiff_pair hq' (hs.trans hsr) hrt ht
  have hHt := fundamental_contDiff_pair hq' hs hsr (hrt.le.trans ht)
  have hL : Continuous L := continuous_of_continuous_comp_torusProj
    (contDiff_covDTerminalKernel_source (hLt.of_le (by simp)) Cₜ j x).continuous
  have hH : Continuous H :=
    continuous_covDSourceKernel_terminal (hHt.of_le (by simp)) Cₛ i y
  have hT (z : Torus2) (w : OneFormVal E) :
      ‖L z w‖ ^ 2 ≤ Ct * ‖w‖ ^ 2 * torusHeatKernel d (x - z) / d ^ 2 := by
    have h := hTerm S act hact hskew hB hq (hs.trans hsr) hrt ht (by linarith) z x w
    rw [hdₜ] at h
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (h.trans_eq ?_)
    · dsimp only [L]
      have hK : ContDiff ℝ 1 (q r z t ∘ torusProj) :=
        contDiff_pair_first_slice (hLt.of_le (by simp)) z
      rw [covDTerminalKernel_apply Cₜ hK]
      exact norm_oneForm_component_derivative_le act (B t)
        ((ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp hK) j x
    · dsimp only [Ct, κ, Iₜ, A]
      ring
  have hS (z : Torus2) (w : OneFormVal E) : ‖(H z).adjoint w‖ ^ 2 ≤
      Cs * ‖w‖ ^ 2 * torusHeatKernel d (z - y) / (min s d * d) := by
    have h := hSource S act hact hskew hB hq hs hsr (hrt.le.trans ht) (by linarith) y z w
    rw [hdₛ] at h
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (h.trans_eq ?_)
    · dsimp only [H]
      have hK : ContDiff ℝ 1 ((fun u => q s u r z) ∘ torusProj) :=
        contDiff_pair_second_slice (hHt.of_le (by simp)) z
      rw [covDSourceKernel_adjoint_apply Cₛ hK i y w
        (oneFormKernelConnection_skew act hskew (B s) i y), norm_neg]
      let Ad : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      exact norm_oneForm_component_derivative_le act (B s)
        ((ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp (Ad.contDiff.comp hK)) i y
    · dsimp only [Cs, κ, Iₛ, G]
      ring
  have hCt' : Real.sqrt Ct = Real.exp (2 * Iₜ) * Real.sqrt C * Real.sqrt A := by
    dsimp only [Ct]
    rw [Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_mul hC.le,
      show (4 : ℝ) * Iₜ = 2 * (2 * Iₜ) by ring, sqrt_exp_two_mul]
    ring
  have hCs' : Real.sqrt Cs = Real.exp Iₛ * Real.sqrt D * Real.sqrt G := by
    dsimp only [Cs]
    rw [Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_mul hD.le, sqrt_exp_two_mul]
    ring
  dsimp only
  rw [covDSource_covDTerminal_isCovHeatKernelCurv_comp S act hskew hB hq hs hsr hrt ht]
  calc
    _ ≤ 8 * Real.sqrt Ct * Real.sqrt Cs * Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
        ((t - s) * Real.sqrt (min s (t - s) * (t - s))) :=
      norm_integral_comp_le_gaussian_of_endpoint_squares hs hst hCt hCs x y hL hH hT hS
    _ = _ := by
      rw [hCt', hCs']
      change _ = _ * Real.exp (2 * Iₜ + Iₛ) * Real.sqrt A * Real.sqrt G * _ / _
      rw [Real.exp_add]
      ring

end YangMills

end Proofs
end YangMillsGlobal
