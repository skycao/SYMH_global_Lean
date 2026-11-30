/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelContinuousModification
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Positive-gap windows of the covariant cylindrical kernels

The joint smoothness of the frozen fundamental solution gives compact
operator bounds for the actual rescaled noise integrand. Derivatives
within the frozen domain retain its closed terminal face.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev SpaceLift := Fin 2 → ℝ
private abbrev KernelLift := ℝ × SpaceLift × ℝ × SpaceLift

private noncomputable def sourceTime : KernelLift →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private noncomputable def terminalTime : KernelLift →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ SpaceLift).comp
    ((ContinuousLinearMap.snd ℝ SpaceLift _).comp (ContinuousLinearMap.snd ℝ ℝ _))

private noncomputable def kernelLag : KernelLift →L[ℝ] ℝ := terminalTime - sourceTime

private theorem sourceTime_apply (z : KernelLift) : sourceTime z = z.1 := rfl
private theorem terminalTime_apply (z : KernelLift) : terminalTime z = z.2.2.1 := rfl
private theorem kernelLag_apply (z : KernelLift) : kernelLag z = z.2.2.1 - z.1 := rfl

private noncomputable def kernelDomain (T : ℝ) : Set KernelLift :=
  sourceTime ⁻¹' Ioi 0 ∩ (kernelLag ⁻¹' Ioi 0 ∩ terminalTime ⁻¹' Iic T)

private theorem mem_kernelDomain {T : ℝ} {z : KernelLift} :
    z ∈ kernelDomain T ↔ 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T := by
  simp only [kernelDomain, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iic,
    sourceTime_apply, terminalTime_apply, kernelLag_apply, sub_pos]

private theorem uniqueDiffOn_kernelDomain {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (kernelDomain T) := by
  have hconv : Convex ℝ (kernelDomain T) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage sourceTime.toLinearMap).inter
      (((convex_Ioi (0 : ℝ)).linear_preimage kernelLag.toLinearMap).inter
        ((convex_Iic T).linear_preimage terminalTime.toLinearMap))
  let U : Set KernelLift := sourceTime ⁻¹' Ioi 0 ∩ (kernelLag ⁻¹' Ioi 0 ∩ terminalTime ⁻¹' Iio T)
  have hU : IsOpen U := (isOpen_Ioi.preimage sourceTime.continuous).inter
    ((isOpen_Ioi.preimage kernelLag.continuous).inter (isOpen_Iio.preimage terminalTime.continuous))
  have hsub : U ⊆ kernelDomain T := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩
  have hmem : (T / 3, 0, 2 * T / 3, 0) ∈ U := by
    simp only [U, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, sourceTime_apply,
      terminalTime_apply, kernelLag_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact uniqueDiffOn_convex hconv ⟨_, (hU.subset_interior_iff.2 hsub) hmem⟩

private noncomputable def torusCell : Set SpaceLift := Icc 0 (fun _ => 2 * Real.pi)

private noncomputable def kernelSlab (r₀ δ T : ℝ) : Set KernelLift :=
  (Icc r₀ T ×ˢ (torusCell ×ˢ (Icc r₀ T ×ˢ torusCell))) ∩ kernelLag ⁻¹' Ici δ

private theorem isCompact_kernelSlab (r₀ δ T : ℝ) : IsCompact (kernelSlab r₀ δ T) :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
    (isClosed_Ici.preimage kernelLag.continuous)

private theorem convex_kernelSlab (r₀ δ T : ℝ) : Convex ℝ (kernelSlab r₀ δ T) :=
  ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))).inter
    ((convex_Ici δ).linear_preimage kernelLag.toLinearMap)

private theorem kernelSlab_subset_domain {r₀ δ T : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    kernelSlab r₀ δ T ⊆ kernelDomain T := by
  intro z hz
  refine mem_kernelDomain.2 ⟨hr₀.trans_le hz.1.1.1, ?_, hz.1.2.2.1.2⟩
  exact sub_pos.1 (hδ.trans_le hz.2)

private theorem exists_kernelSlab_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : KernelLift → E} {r₀ δ T : ℝ} (hT : 0 < T) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (kernelDomain T)) :
    ∃ B D : ℝ≥0, (∀ z ∈ kernelSlab r₀ δ T, ‖F z‖ ≤ (B : ℝ)) ∧
      ∀ z ∈ kernelSlab r₀ δ T, ∀ w ∈ kernelSlab r₀ δ T,
        ‖F z - F w‖ ≤ (D : ℝ) * dist z w := by
  let A := kernelSlab r₀ δ T
  have hsub : A ⊆ kernelDomain T := kernelSlab_subset_domain hr₀ hδ
  have hc : IsCompact A := isCompact_kernelSlab r₀ δ T
  have hf := hF.continuousOn_fderivWithin (uniqueDiffOn_kernelDomain hT) (by simp)
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  obtain ⟨d, hd⟩ := hc.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨b.toNNReal, d.toNNReal, fun z hz => (hb z hz).trans (Real.le_coe_toNNReal _),
    fun z hz w hw => ?_⟩
  have hDiff (x : KernelLift) (hx : x ∈ A) :
      HasFDerivWithinAt F (fderivWithin ℝ F (kernelDomain T) x) A x :=
    ((hF.differentiableOn (by simp) x (hsub hx)).hasFDerivWithinAt).mono hsub
  have hD (x : KernelLift) (hx : x ∈ A) :
      ‖fderivWithin ℝ F (kernelDomain T) x‖ ≤ (d.toNNReal : ℝ) :=
    (hd x hx).trans (Real.le_coe_toNNReal _)
  rw [dist_eq_norm]
  exact (convex_kernelSlab _ _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hDiff hD hw hz

private noncomputable def covariantCellLift (y : Torus2) : SpaceLift :=
  fun j => AddCircle.equivIco (2 * Real.pi) 0 (y j)

private theorem covariantCellLift_mem (y : Torus2) : covariantCellLift y ∈ torusCell := by
  constructor
  · intro j
    exact (AddCircle.equivIco (2 * Real.pi) 0 (y j)).2.1
  · intro j
    have hh : covariantCellLift y j < (0 : ℝ) + 2 * Real.pi :=
      (AddCircle.equivIco (2 * Real.pi) 0 (y j)).2.2
    rw [zero_add] at hh
    exact hh.le

private theorem torusProj_covariantCellLift (y : Torus2) :
    torusProj (covariantCellLift y) = y := by
  funext j
  exact AddCircle.coe_equivIco

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The regularized operator uses source time and input point first, and
terminal time and output point second, as in the frozen noise formula. -/
@[expose] noncomputable def regularizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) (ε b : ℝ) (x : Torus2)
    (r : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  deriv (rhoEps ρ ε) (b - r) • K r y b x

private theorem contDiff_deriv_rhoEps {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (rhoEps ρ ε)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_infty_iff_deriv.1 h).2

private theorem contDiffOn_regularizedCovariantHeatKernel_joint
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : KernelLift => regularizedCovariantHeatKernel K ρ ε z.2.2.1
        (torusProj z.2.2.2) z.1 (torusProj z.2.1)) (kernelDomain T) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : KernelLift => deriv (rhoEps ρ ε) (kernelLag z)) :=
    (contDiff_deriv_rhoEps hρ ε).comp kernelLag.contDiff
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : KernelLift => K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      (kernelDomain T) := hK.1.mono (fun _ hz => mem_kernelDomain.1 hz)
  have h : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : KernelLift => deriv (rhoEps ρ ε) (kernelLag z) •
        K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)) (kernelDomain T) :=
    hw.contDiffOn.smul hcont
  simpa only [regularizedCovariantHeatKernel, kernelLag_apply] using h

/-- The actual regularized kernel is jointly smooth in source and terminal
time and lifted source space, including the closed terminal face. -/
theorem contDiffOn_regularizedCovariantHeatKernel_sourceTerminal
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) (x : Fin 2 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ) × (Fin 2 → ℝ) =>
        regularizedCovariantHeatKernel K ρ ε z.1.2 (torusProj x) z.1.1 (torusProj z.2))
      {z | 0 < z.1.1 ∧ z.1.1 < z.1.2 ∧ z.1.2 ≤ T} := by
  let g (z : (ℝ × ℝ) × SpaceLift) : KernelLift := (z.1.1, z.2, z.1.2, x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.fst.prodMk (contDiff_snd.prodMk (contDiff_fst.snd.prodMk contDiff_const))
  exact (contDiffOn_regularizedCovariantHeatKernel_joint hK hρ ε).comp hg.contDiffOn
    (fun _ hz => mem_kernelDomain.2 hz)

/-- For a fixed terminal point, the regularized kernel is smooth in the
source variables on the whole open positive-time window. The terminal
time may be the closed endpoint of the fundamental solution domain. -/
theorem contDiffOn_regularizedCovariantHeatKernel_source
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) {b : ℝ} (hb : b ≤ T)
    (x : Fin 2 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) =>
        regularizedCovariantHeatKernel K ρ ε b (torusProj x) z.1 (torusProj z.2))
      (Ioo (0 : ℝ) b ×ˢ univ) := by
  let g (z : ℝ × SpaceLift) : KernelLift := (z.1, z.2, b, x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hm : MapsTo g (Ioo (0 : ℝ) b ×ˢ univ) (kernelDomain T) :=
    fun _ hz => mem_kernelDomain.2 ⟨hz.1.1, hz.1.2, hb⟩
  exact (contDiffOn_regularizedCovariantHeatKernel_joint hK hρ ε).comp hg.contDiffOn hm

/-- Compact positive source-time and lag bounds for the actual regularized
kernel. Its variation on the overlap is Lipschitz in terminal time and
the lifted evaluation point. -/
theorem exists_regularizedCovariantHeatKernel_bounds
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    {X : Type*} [PseudoMetricSpace X]
    (u b : X → Icc r₀ T) (x : X → Fin 2 → ℝ)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x) :
    ∃ C D : ℝ≥0,
      (∀ a r, r ∈ Ioc r₀ (u a : ℝ) → ∀ y,
        ‖regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)) r y‖ ≤ (C : ℝ)) ∧
      ∀ a a' r, r ∈ Ioc r₀ (min (u a : ℝ) (u a' : ℝ)) → ∀ y,
        ‖regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)) r y -
          regularizedCovariantHeatKernel K ρ ε (b a') (torusProj (x a')) r y‖ ≤
          (D : ℝ) * dist a a' := by
  let F (z : KernelLift) := regularizedCovariantHeatKernel K ρ ε z.2.2.1
    (torusProj z.2.2.2) z.1 (torusProj z.2.1)
  obtain ⟨C, D, hC, hD⟩ := exists_kernelSlab_bounds (F := F) (hr₀.trans_le hrT) hr₀ hδ
    (contDiffOn_regularizedCovariantHeatKernel_joint hK hρ ε)
  let z (a : X) (r : ℝ) (y : Torus2) : KernelLift := (r, covariantCellLift y, b a, x a)
  have hmem (a : X) (r : ℝ) (hr : r ∈ Ioc r₀ (u a : ℝ)) (y : Torus2) :
      z a r y ∈ kernelSlab r₀ δ T := by
    have hc : x a ∈ torusCell := ⟨fun j => (hcell a j).1, fun j => (hcell a j).2⟩
    refine ⟨⟨⟨hr.1.le, hr.2.trans (u a).2.2⟩, covariantCellLift_mem y, (b a).2, hc⟩, ?_⟩
    change δ ≤ (b a : ℝ) - r
    linarith only [hgap a, hr.2]
  have hrepr (a : X) (r : ℝ) (y : Torus2) :
      F (z a r y) = regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)) r y := by
    simp only [F, z, torusProj_covariantCellLift]
  refine ⟨C, D * (A + B), ?_, ?_⟩
  · intro a r hr y
    rw [← hrepr]
    exact hC _ (hmem a r hr y)
  · intro a a' r hr y
    have hrr : r ∈ Ioc r₀ (u a : ℝ) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have hrr' : r ∈ Ioc r₀ (u a' : ℝ) := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have hdist : dist (z a r y) (z a' r y) ≤ ((A : ℝ) + B) * dist a a' := by
      simp only [z, Prod.dist_eq, dist_self, max_le_iff]
      have hnonneg : 0 ≤ ((A : ℝ) + B) * dist a a' := by positivity
      have hba := hb.dist_le_mul a a'
      rw [Subtype.dist_eq] at hba
      exact ⟨hnonneg, hnonneg,
        hba.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.coe_nonneg) dist_nonneg),
        (hx.dist_le_mul a a').trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A.coe_nonneg) dist_nonneg)⟩
    rw [← hrepr, ← hrepr]
    calc
      _ ≤ (D : ℝ) * dist (z a r y) (z a' r y) := hD _ (hmem _ _ hrr _) _ (hmem _ _ hrr' _)
      _ ≤ _ := by
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist D.coe_nonneg

/-- The actual derivative of the time regulator at the given length scale. -/
theorem deriv_rhoEps_eq_sq_inv_mul_deriv {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (ε t : ℝ) :
    deriv (rhoEps ρ ε) t = (ε ^ 2)⁻¹ * deriv ρ ((ε ^ 2)⁻¹ * t) := by
  let a := (ε ^ 2)⁻¹
  have hInner : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have hOuter : HasDerivAt ρ (deriv ρ (a * t)) (a * t) :=
    (hρ.1.differentiable (by simp) (a * t)).hasDerivAt
  have h := hOuter.comp t hInner
  have hf : (ρ ∘ fun s : ℝ => a * s) = rhoEps ρ ε := by
    funext s
    simp only [Function.comp_apply, rhoEps, a, zpow_neg]
    rfl
  rw [hf] at h
  exact h.deriv.trans (mul_comm _ _)

/-- Smoothness of the regulator derivative in both its positive cutoff scale and
the time variable. -/
theorem contDiffOn_deriv_rhoEps_joint {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (rhoEps ρ p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  let A := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let a (p : ℝ × ℝ) : ℝ := (p.1 ^ 2)⁻¹
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) a A :=
    (contDiff_fst.pow 2).contDiffOn.inv fun p hp => pow_ne_zero 2 (ne_of_gt hp.1)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ.1).2
  refine (ha.mul (hd.comp_contDiffOn (ha.mul contDiff_snd.contDiffOn))).congr ?_
  intro p _
  exact deriv_rhoEps_eq_sq_inv_mul_deriv hρ p.1 p.2

/-- The actual scalar regulator derivative is jointly Lipschitz on each
compact parameter rectangle with a positive lower cutoff scale. -/
theorem exists_lipschitzOnWith_deriv_rhoEps_joint {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε₀ ε₁ a b : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : ℝ × ℝ => deriv (rhoEps ρ p.1) p.2)
      (Icc ε₀ ε₁ ×ˢ Icc a b) := by
  have hsub : Icc ε₀ ε₁ ×ˢ Icc a b ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨hε₀.trans_le hp.1.1, mem_univ _⟩
  exact ((contDiffOn_deriv_rhoEps_joint hρ).mono hsub).exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)

/-- Varying the cutoff scale on a compact positive interval gives a uniform
operator-norm Lipschitz estimate on each compact positive-gap kernel slab. -/
theorem exists_regularizedCovariantHeatKernel_scale_lipschitz
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ ε₀ ε₁ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hr₀ : 0 < r₀) (_hrT : r₀ ≤ T) (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁,
      ∀ b ∈ Icc r₀ T, ∀ r ∈ Icc r₀ T, δ ≤ b - r →
      ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Icc 0 (2 * Real.pi)) → ∀ y : Torus2,
        ‖regularizedCovariantHeatKernel K ρ ε b (torusProj x) r y -
          regularizedCovariantHeatKernel K ρ ε' b (torusProj x) r y‖ ≤
          (C : ℝ) * |ε - ε'| := by
  obtain ⟨A, hA⟩ :=
    exists_lipschitzOnWith_deriv_rhoEps_joint (ε₁ := ε₁) (a := δ) (b := T) hρ hε₀
  let F (z : KernelLift) : Y →L[ℝ] Y :=
    K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (kernelDomain T) :=
    hK.1.mono (fun _ hz => mem_kernelDomain.1 hz)
  obtain ⟨B, hB⟩ := (isCompact_kernelSlab r₀ δ T).exists_bound_of_continuousOn
    (hF.continuousOn.mono (kernelSlab_subset_domain hr₀ hδ))
  refine ⟨A * B.toNNReal, fun ε hε ε' hε' b hb r hr hgap x hx y => ?_⟩
  have hcell : x ∈ torusCell := ⟨fun j => (hx j).1, fun j => (hx j).2⟩
  have hmem : ((r, covariantCellLift y, b, x) : KernelLift) ∈ kernelSlab r₀ δ T :=
    ⟨⟨hr, covariantCellLift_mem y, hb, hcell⟩, hgap⟩
  have hnorm : ‖K r y b (torusProj x)‖ ≤ (B.toNNReal : ℝ) := by
    simpa only [F, torusProj_covariantCellLift] using
      (hB _ hmem).trans (Real.le_coe_toNNReal B)
  have hlag : b - r ∈ Icc δ T := ⟨hgap, by linarith [hb.2, hr.1]⟩
  have hscale : |deriv (rhoEps ρ ε) (b - r) - deriv (rhoEps ρ ε') (b - r)| ≤
      (A : ℝ) * |ε - ε'| := by
    have h := hA.dist_le_mul (ε, b - r) ⟨hε, hlag⟩ (ε', b - r) ⟨hε', hlag⟩
    have hmax : max |ε - ε'| 0 = |ε - ε'| := max_eq_left (abs_nonneg (ε - ε'))
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, hmax] using h
  rw [regularizedCovariantHeatKernel, regularizedCovariantHeatKernel, ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ((A : ℝ) * |ε - ε'|) * (B.toNNReal : ℝ) :=
      mul_le_mul hscale hnorm (norm_nonneg _) (mul_nonneg A.coe_nonneg (abs_nonneg _))
    _ = _ := by push_cast; ring

/-- The deterministic (L^2) row pairs noise with the adjoint of the
actual regularized operator applied to the output basis vector. -/
theorem cylindricalKernelRow_regularizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) (ε b : ℝ) (x : Torus2)
    (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j z =
      deriv (rhoEps ρ ε) (b - z.1) •
        (K z.1 z.2 b x).adjoint (stdOrthonormalBasis ℝ Y j) := by
  rw [cylindricalKernelRow_eq_adjoint, regularizedCovariantHeatKernel]
  simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, smul_apply]


/-- The actual time-space rows have one half-Hölder bound, with the
moving upper endpoint contributing the square root of the strip length. -/
theorem exists_holderWith_regularizedCovariantHeatKernel_rows
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    {X : Type*} [PseudoMetricSpace X]
    (u b : X → Icc r₀ T) (x : X → Fin 2 → ℝ)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A₁ A₂ A₃ R : ℝ≥0) (hu : LipschitzWith A₁ u) (hb : LipschitzWith A₂ b)
    (hx : LipschitzWith A₃ x) (hR : ∀ a a' : X, edist a a' ≤ (R : ℝ≥0∞))
    (F : X → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ a j, (F a j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)))
        j r₀ (u a)) :
    ∃ C : ℝ≥0, ∀ j, HolderWith C (1 / 2) (fun a => F a j) := by
  obtain ⟨B, D, hB, hD⟩ :=
    exists_regularizedCovariantHeatKernel_bounds hK hρ ε hr₀ hrT hδ u b x hgap hcell A₂ A₃ hb hx
  let l : X → Icc (0 : ℝ) T := fun _ => ⟨r₀, hr₀.le, hrT⟩
  let u' (a : X) : Icc (0 : ℝ) T := ⟨u a, hr₀.le.trans (u a).2.1, (u a).2.2⟩
  let J (a : X) := regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))
  have hu' : LipschitzWith A₁ u' := LipschitzWith.of_dist_le_mul fun a a' => by
    simpa only [Subtype.dist_eq, u'] using hu.dist_le_mul a a'
  have hlu (a : X) : (l a : ℝ) ≤ u' a := (u a).2.1
  have h := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l u' hlu J F 0 A₁ B D R (LipschitzWith.const _) hu' hR
    (γ := 0) le_rfl (by norm_num) hF
    (by simpa only [J, l, u', neg_zero, Real.rpow_zero, mul_one] using hB)
    (by simpa only [J, l, u', max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
  have he : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := NNReal.eq (by
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num)
  simpa only [sub_zero, he] using h

private theorem edist_covariant_unitBox_le_one {d : ℕ} (a b : Fin d → unitInterval) :
    edist a b ≤ (1 : ℝ≥0∞) := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply (dist_pi_le_iff zero_le_one).2
  intro j
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [(a j).2.1, (b j).2.2], by linarith [(a j).2.2, (b j).2.1]⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- The positive-window regularized convolution of a given fundamental
solution has a jointly continuous modification and square-root moment
growth for its supremum relative to any point in the box. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_regularizedFundamentalNoise
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 μ W) (d : ℕ)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    (u b : (Fin d → unitInterval) → Icc r₀ T) (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A₁ A₂ A₃ : ℝ≥0) (hu : LipschitzWith A₁ u) (hb : LipschitzWith A₂ b)
    (hx : LipschitzWith A₃ x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[μ] fun ω =>
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)))
          r₀ (u a)) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  let X := Fin d → unitInterval
  let rNonneg : ℝ≥0 := ⟨r₀, hr₀.le⟩
  let uNonneg (a : X) : ℝ≥0 := ⟨u a, hr₀.le.trans (u a).2.1⟩
  let J (a : X) := regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))
  have hRows (a : X) :
      ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J a) j r₀ (u a)) ∧
        (fun ω => noisePathIntegral (W ω) (J a) r₀ (u a)) =ᵐ[μ] hW.cylindricalVectorIntegral F := by
    have hlt : (u a : ℝ) < b a := by linarith only [hgap a, hδ]
    have hI : Icc (rNonneg : ℝ) (uNonneg a : ℝ) ⊆ Ioo (0 : ℝ) (b a : ℝ) :=
      fun _ hr => ⟨hr₀.trans_le hr.1, hr.2.trans_lt hlt⟩
    exact hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral (K := J a)
      (r := rNonneg) (t := uNonneg a) isOpen_Ioo (NNReal.coe_le_coe.1 (u a).2.1) hI
      (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε (b a).2.2 (x a))
  choose F hF hEq using hRows
  obtain ⟨B, D, hB, hD⟩ :=
    exists_regularizedCovariantHeatKernel_bounds hK hρ ε hr₀ hrT hδ u b x hgap hcell A₂ A₃ hb hx
  let l : X → Icc (0 : ℝ) T := fun _ => ⟨r₀, hr₀.le, hrT⟩
  let u' (a : X) : Icc (0 : ℝ) T := ⟨u a, hr₀.le.trans (u a).2.1, (u a).2.2⟩
  have hu' : LipschitzWith A₁ u' := LipschitzWith.of_dist_le_mul fun a a' => by
    simpa only [Subtype.dist_eq, u'] using hu.dist_le_mul a a'
  have hlu (a : X) : (l a : ℝ) ≤ u' a := (u a).2.1
  obtain ⟨C, hC, _⟩ := hW.exists_eLpNorm_sub_cylindricalVectorIntegral_varyingWindows_le
    l u' hlu J F 0 A₁ B D 1 (LipschitzWith.const _) hu' edist_covariant_unitBox_le_one
    (γ := 0) le_rfl (by norm_num) hF
    (by simpa only [J, l, u', neg_zero, Real.rpow_zero, mul_one] using hB)
    (by simpa only [J, l, u', max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
  simp only [sub_zero] at hC
  obtain ⟨V, hV, hv, he⟩ :=
    hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
      (by norm_num) C.coe_nonneg hC
  refine ⟨V, hV, hv, fun a => (he a).trans (hEq a).symm, fun a => ?_⟩
  obtain ⟨A, hA⟩ := hW.exists_eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le_sqrt d F a
    (fun a ω => V (a, ω)) (ae_of_all _ hv) he hp₀ hpdim C.coe_nonneg hC
  refine ⟨C * A, fun p hp => ?_⟩
  rw [NNReal.coe_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  exact hA p hp


section CovariantKernels

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive-window regularized noise for the ordinary covariant heat
kernel, on the frozen kernel's vector carrier. -/
theorem IsCovHeatKernel.exists_continuous_unitBox_regularizedNoise
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P w) (d : ℕ)
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {T r₀ δ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsCovHeatKernel act T B p)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    (u b : (Fin d → unitInterval) → Icc r₀ T) (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A₁ A₂ A₃ : ℝ≥0) (hu : LipschitzWith A₁ u) (hb : LipschitzWith A₂ b)
    (hx : LipschitzWith A₃ x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → E, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[P] fun ω =>
        noisePathIntegral (w ω) (regularizedCovariantHeatKernel p ρ ε (b a) (torusProj (x a)))
          r₀ (u a)) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) :=
  hW.exists_continuous_unitBox_regularizedFundamentalNoise d hK hρ ε hr₀ hrT hδ
    u b x hgap hcell A₁ A₂ A₃ hu hb hx hp₀ hpdim

variable [FiniteDimensional ℝ 𝔤]

/-- Positive-window regularized noise for the curvature-modified heat
kernel, on the frozen Euclidean one-form carrier. -/
theorem IsCovHeatKernelCurv.exists_continuous_unitBox_regularizedNoise
    [MeasurableSpace (OneFormVal E)] [BorelSpace (OneFormVal E)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → ℝ → TestDual (OneFormVal E)} (hW : IsCylindricalWiener 𝓕 P w) (d : ℕ)
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {T r₀ δ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : IsCovHeatKernelCurv S act T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    (u b : (Fin d → unitInterval) → Icc r₀ T) (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A₁ A₂ A₃ : ℝ≥0) (hu : LipschitzWith A₁ u) (hb : LipschitzWith A₂ b)
    (hx : LipschitzWith A₃ x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → OneFormVal E, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[P] fun ω =>
        noisePathIntegral (w ω) (regularizedCovariantHeatKernel q ρ ε (b a) (torusProj (x a)))
          r₀ (u a)) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) :=
  hW.exists_continuous_unitBox_regularizedFundamentalNoise d hK hρ ε hr₀ hrT hδ
    u b x hgap hcell A₁ A₂ A₃ hu hb hx hp₀ hpdim

end CovariantKernels


end YangMillsGlobal
