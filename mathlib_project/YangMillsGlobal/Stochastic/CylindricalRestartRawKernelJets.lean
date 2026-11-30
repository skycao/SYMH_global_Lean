/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartJointWindow
public import YangMillsGlobal.Stochastic.CylindricalSmoothKernel

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Joint regularity of the actual restart kernel on positive source slabs -/

public section

open Filter Set
open scoped Pointwise Topology

namespace YangMillsGlobal

private abbrev SpaceLift := Fin 2 → ℝ
private abbrev RestartKernelLift := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)

section SpatialJets

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each spatial section of a jointly smooth lifted torus kernel is smooth. -/
theorem contDiff_torusSlice_of_contDiffOn {f : H → Torus2 → E} {D : Set H}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (D ×ˢ univ)) {u : H} (hu : u ∈ D) : ContDiff ℝ (⊤ : ℕ∞) (f u ∘ torusProj) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hu, mem_univ _⟩)

/-- Spatial derivatives of a jointly smooth lifted kernel vary continuously
up to the boundary of any uniquely differentiable parameter domain. -/
theorem continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn {f : H → Torus2 → E}
    {D : Set H} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (D ×ˢ univ)) (j : ℕ) :
    ContinuousOn (fun p : H × (Fin 2 → ℝ) => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2)
      (D ×ˢ univ) := by
  let S := D ×ˢ (univ : Set SpaceLift)
  let F (p : H × SpaceLift) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ H SpaceLift
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j) (F := E) (fun _ => L)
  have hS : UniqueDiffOn ℝ S := hD.prod uniqueDiffOn_univ
  refine (R.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by simp) hS)).congr ?_
  intro p hp
  let a : H × SpaceLift := (p.1, 0)
  let G (z : H × SpaceLift) := F (z + a)
  let A := (fun z : H × SpaceLift => z + a) ⁻¹' S
  have hAeq : A = (fun z : H × SpaceLift => z + -a) '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨z + a, hz, add_neg_cancel_right z a⟩
    · rintro ⟨y, hy, rfl⟩
      change y + -a + a ∈ S
      simpa only [neg_add_cancel_right] using hy
  have hA : UniqueDiffOn ℝ A := by
    rw [hAeq]
    exact hS.image (f' := fun _ => ContinuousLinearMap.id ℝ _)
      (fun z _ => ((hasFDerivAt_id z).add_const (-a)).hasFDerivWithinAt)
      (fun _ _ => denseRange_id)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G A :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz => hz)
  have hp₁ : p.1 ∈ D := hp.1
  have hPre : L ⁻¹' A = univ := by
    ext z
    simp [A, S, L, a, hp₁]
  have hL : L p.2 ∈ A := by
    change p.2 ∈ L ⁻¹' A
    rw [hPre]
    exact mem_univ _
  have hU : UniqueDiffOn ℝ (L ⁻¹' A) := by rw [hPre]; exact uniqueDiffOn_univ
  have h := L.iteratedFDerivWithin_comp_right hG hA hU hL (i := j) (by simp)
  rw [hPre, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDerivWithin ℝ j G A (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hGL : G ∘ L = f p.1 ∘ torusProj := by funext z; simp [G, F, L, a]
  have hAdd : L p.2 + a = p := by simp [L, a]
  have hAS : a +ᵥ A = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + a ∈ S at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - a, ?_, by simp [vadd_eq_add]⟩
      change z - a + a ∈ S
      simpa only [sub_add_cancel] using hz
  have hWithin : iteratedFDerivWithin ℝ j G A (L p.2) =
      iteratedFDerivWithin ℝ j F S p := by
    change iteratedFDerivWithin ℝ j (fun z => F (z + a)) A (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hAS, hAdd]
  rw [hGL, hWithin] at h
  exact h

end SpatialJets

section CompactParameterTests

private theorem restart_iteratedFDeriv_torusLift_congr (f : Torus2 → ℝ) (j : ℕ)
    {x y : SpaceLift} (hxy : torusProj x = torusProj y) :
    iteratedFDeriv ℝ j (f ∘ torusProj) x = iteratedFDeriv ℝ j (f ∘ torusProj) y := by
  have ht (z : SpaceLift) : torusProj (z + (y - x)) = torusProj z := by
    funext i
    have hi : (x i : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := congrFun hxy i
    simp [torusProj, hi]
  have hf : (fun z => (f ∘ torusProj) (z + (y - x))) = f ∘ torusProj := by
    funext z
    simp only [Function.comp_apply, ht]
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f ∘ torusProj) j (y - x) x
  rw [hf, show x + (y - x) = y by abel] at hd
  exact hd

private theorem exists_restart_periodCube_rep (y : SpaceLift) :
    ∃ y' ∈ Icc (0 : SpaceLift) (fun _ => 2 * Real.pi), torusProj y = torusProj y' := by
  have h (i : Fin 2) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      (t : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := by
    have hi : (y i : AddCircle (2 * Real.pi)) ∈
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, Set.mem_image] using hi
  choose y' hy hy' using h
  exact ⟨y', ⟨fun i => (hy i).1, fun i => (hy i).2⟩, funext fun i => (hy' i).symm⟩

/-- On a compact parameter set, the spatial test seminorms have a uniform
modulus, including when the parameter set meets a closed terminal face. -/
theorem exists_cNorm_sub_le_of_contDiffOn_compact {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → Torus2 → ℝ} {D S : Set H}
    (hD : UniqueDiffOn ℝ D) (hS : IsCompact S) (hSD : S ⊆ D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (D ×ˢ univ)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ S, ∀ v ∈ S, dist u v < δ → cNorm k (f u - f v) ≤ ε := by
  let C := Icc (0 : SpaceLift) (fun _ => 2 * Real.pi)
  have hC : IsCompact (S ×ˢ C) := hS.prod isCompact_Icc
  have hCD : S ×ˢ C ⊆ D ×ˢ (univ : Set SpaceLift) :=
    fun _ p => ⟨hSD p.1, mem_univ _⟩
  let η := ε / (k + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hmod (j : Fin (k + 1)) : ∃ δ > 0, ∀ u ∈ S, ∀ v ∈ S, dist u v < δ →
      ∀ y : SpaceLift, ‖iteratedFDeriv ℝ j.val ((f u - f v) ∘ torusProj) y‖ ≤ η := by
    have hj := (continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn hD hf j.val).mono hCD
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hj) η hη
    refine ⟨δ, hδ, fun u hu v hv huv y => ?_⟩
    obtain ⟨y', hy', hyy'⟩ := exists_restart_periodCube_rep y
    change ‖iteratedFDeriv ℝ j.val (f u ∘ torusProj - f v ∘ torusProj) y‖ ≤ η
    rw [iteratedFDeriv_sub ((contDiff_torusSlice_of_contDiffOn hf (hSD hu)).of_le (by simp))
      ((contDiff_torusSlice_of_contDiffOn hf (hSD hv)).of_le (by simp)), Pi.sub_apply,
      restart_iteratedFDeriv_torusLift_congr (f u) j.val hyy',
      restart_iteratedFDeriv_torusLift_congr (f v) j.val hyy']
    have hp : dist (u, y') (v, y') < δ := by rwa [dist_prod_same_right]
    simpa only [dist_eq_norm] using (h (u, y') ⟨hu, hy'⟩ (v, y') ⟨hv, hy'⟩ hp).le
  choose d hd hclose using hmod
  let U := Finset.univ.image d
  have hne : U.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let δ := U.min' hne
  have hδ : 0 < δ := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (U.min'_mem hne)
    rw [show δ = d j from hj.symm]
    exact hd j
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  unfold cNorm
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), η := by
      apply Finset.sum_le_sum
      intro j hj
      let i : Fin (k + 1) := ⟨j, Finset.mem_range.mp hj⟩
      have hi : δ ≤ d i := U.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ciSup_le (hclose i u hu v hv (huv.trans_le hi))
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)

end CompactParameterTests

section SourceTerminal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} {ε T : ℝ}

/-- The zero extension vanishes on an open neighborhood of the moving
terminal face, with width given by the regulator's lower plateau. -/
theorem restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) {s b : ℝ} (h : b - s < ε ^ 2) (x y : Torus2) :
    restartZeroExtendedRegularizedKernel K ρ ε b x s y = 0 := by
  by_cases hsb : s < b
  · rw [restartZeroExtendedRegularizedKernel, ite_eq_left hsb, regularizedCovariantHeatKernel,
      deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 hsb.le, h.le⟩, zero_smul]
  · exact ite_eq_right hsb

/-- The actual source-time derivative also vanishes near the terminal face. -/
theorem torusTimeDeriv_restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) {s b : ℝ} (h : b - s < ε ^ 2) (x y : Torus2) :
    torusTimeDeriv (restartZeroExtendedRegularizedKernel K ρ ε b x) s y = 0 := by
  have hn : ∀ᶠ u in 𝓝 s, b - u < ε ^ 2 :=
    (isOpen_lt (continuous_const.sub continuous_id) continuous_const).mem_nhds h
  have he : (fun u => restartZeroExtendedRegularizedKernel K ρ ε b x u y) =ᶠ[𝓝 s] fun _ => 0 :=
    hn.mono fun _ hu => restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε hu x y
  change deriv (fun u => restartZeroExtendedRegularizedKernel K ρ ε b x u y) s = 0
  rw [he.deriv_eq, deriv_const]

variable [FiniteDimensional ℝ Y]

/-- The actual extended kernel is jointly smooth at positive source times
up to the closed terminal horizon. The regulator removes the moving diagonal. -/
theorem contDiffOn_restartZeroExtendedRegularizedKernel
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} (hK : IsFundamentalSolOn L T K)
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      restartZeroExtendedRegularizedKernel K ρ ε p.1.2 x p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let D := (Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ (univ : Set SpaceLift)
  let A := {p : (ℝ × ℝ) × SpaceLift | p.1.1 < p.1.2}
  let B := {p : (ℝ × ℝ) × SpaceLift | p.1.2 - p.1.1 < ε ^ 2}
  let G (p : (ℝ × ℝ) × SpaceLift) :=
    restartZeroExtendedRegularizedKernel K ρ ε p.1.2 (torusProj ξ) p.1.1 (torusProj p.2)
  have hAopen : IsOpen A := isOpen_lt continuous_fst.fst continuous_fst.snd
  have hBopen : IsOpen B :=
    isOpen_lt (continuous_fst.snd.sub continuous_fst.fst) continuous_const
  have hsub : D ∩ A ⊆ {p : (ℝ × ℝ) × SpaceLift | 0 < p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ T} :=
    fun _ hp => ⟨hp.1.1.1, hp.2, hp.1.1.2⟩
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) G (D ∩ A) := by
    refine ((contDiffOn_regularizedCovariantHeatKernel_sourceTerminal hK hρ ε ξ).mono hsub).congr ?_
    intro p hp
    exact ite_eq_left hp.2
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) G B :=
    (contDiffOn_const (c := (0 : Y →L[ℝ] Y))).congr fun p hp =>
      restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε hp (torusProj ξ) (torusProj p.2)
  intro p hp
  by_cases hsb : p ∈ A
  · exact (hA p ⟨hp, hsb⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hAopen.mem_nhds hsb)))
  · have hlag : p ∈ B := by
      change p.1.2 - p.1.1 < ε ^ 2
      exact (sub_nonpos.2 (le_of_not_gt hsb)).trans_lt (sq_pos_of_pos hε)
    exact (hB p hlag).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hBopen.mem_nhds hlag))

/-- The zero-extended kernel is jointly smooth in positive source time,
closed terminal time, terminal space, and lifted input space. -/
theorem contDiffOn_restartZeroExtendedRegularizedKernel_spatial
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} (hK : IsFundamentalSolOn L T K)
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (ℝ × (Fin 2 → ℝ))) × (Fin 2 → ℝ) =>
        restartZeroExtendedRegularizedKernel K ρ ε p.1.2.1 (torusProj p.1.2.2)
          p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set (Fin 2 → ℝ)))) ×ˢ univ) := by
  let D := (Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set SpaceLift))) ×ˢ
    (univ : Set SpaceLift)
  let A := {p : (ℝ × (ℝ × SpaceLift)) × SpaceLift | p.1.1 < p.1.2.1}
  let B := {p : (ℝ × (ℝ × SpaceLift)) × SpaceLift |
    p.1.2.1 - p.1.1 < ε ^ 2}
  let G (p : (ℝ × (ℝ × SpaceLift)) × SpaceLift) :=
    restartZeroExtendedRegularizedKernel K ρ ε p.1.2.1 (torusProj p.1.2.2)
      p.1.1 (torusProj p.2)
  have hRho : ContDiff ℝ (⊤ : ℕ∞) (deriv (rhoEps ρ ε)) := by
    have h : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
      hρ.1.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_infty_iff_deriv.1 h).2
  let lag (p : RestartKernelLift) := p.2.2.1 - p.1
  have hlag : ContDiff ℝ (⊤ : ℕ∞) lag := by fun_prop
  have hscale : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : RestartKernelLift => deriv (rhoEps ρ ε) (lag p)) :=
    hRho.comp hlag
  have hbase : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : RestartKernelLift =>
        regularizedCovariantHeatKernel K ρ ε p.2.2.1 (torusProj p.2.2.2)
          p.1 (torusProj p.2.1))
      {p : RestartKernelLift | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : RestartKernelLift =>
        deriv (rhoEps ρ ε) (p.2.2.1 - p.1) •
          K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) _
    exact hscale.contDiffOn.smul hK.1
  let kernelLift (p : (ℝ × (ℝ × SpaceLift)) × SpaceLift) : RestartKernelLift :=
    (p.1.1, p.2, p.1.2.1, p.1.2.2)
  have hkernelLift : ContDiff ℝ (⊤ : ℕ∞) kernelLift := by fun_prop
  have hreg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (ℝ × SpaceLift)) × SpaceLift =>
        regularizedCovariantHeatKernel K ρ ε p.1.2.1 (torusProj p.1.2.2)
          p.1.1 (torusProj p.2))
      {p | 0 < p.1.1 ∧ p.1.1 < p.1.2.1 ∧ p.1.2.1 ≤ T} :=
    hbase.comp hkernelLift.contDiffOn fun p hp => ⟨hp.1, hp.2.1, hp.2.2⟩
  have hAopen : IsOpen A := isOpen_lt continuous_fst.fst continuous_fst.snd.fst
  have hBopen : IsOpen B :=
    isOpen_lt (continuous_fst.snd.fst.sub continuous_fst.fst) continuous_const
  have hsub : D ∩ A ⊆
      {p : (ℝ × (ℝ × SpaceLift)) × SpaceLift |
        0 < p.1.1 ∧ p.1.1 < p.1.2.1 ∧ p.1.2.1 ≤ T} :=
    fun _ hp => ⟨hp.1.1.1, hp.2, hp.1.1.2.1⟩
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) G (D ∩ A) := by
    refine (hreg.mono hsub).congr ?_
    intro p hp
    exact ite_eq_left hp.2
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) G B :=
    (contDiffOn_const (c := (0 : Y →L[ℝ] Y))).congr fun p hp =>
      restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε hp
        (torusProj p.1.2.2) (torusProj p.2)
  intro p hp
  by_cases hsb : p ∈ A
  · exact (hA p ⟨hp, hsb⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hAopen.mem_nhds hsb)))
  · have hlag : p ∈ B := by
      change p.1.2.1 - p.1.1 < ε ^ 2
      exact (sub_nonpos.2 (le_of_not_gt hsb)).trans_lt (sq_pos_of_pos hε)
    exact (hB p hlag).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hBopen.mem_nhds hlag))

private theorem contDiffOn_torusTimeDeriv_sourceTerminal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × SpaceLift => f p.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × SpaceLift =>
      torusTimeDeriv (fun s => f (s, p.1.2)) p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ univ) := by
  let D := (Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ (univ : Set SpaceLift)
  let F (p : (ℝ × ℝ) × SpaceLift) := f p.1 (torusProj p.2)
  let v : (ℝ × ℝ) × SpaceLift := ((1, 0), 0)
  have hD : UniqueDiffOn ℝ D :=
    (isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Iic T)).prod uniqueDiffOn_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F D) D := hf.fderivWithin hD (by simp)
  refine ((ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn hd).congr ?_
  intro p hp
  have hline : HasDerivAt (fun s : ℝ => ((s, p.1.2), p.2)) v p.1.1 :=
    ((hasDerivAt_id p.1.1).prodMk (hasDerivAt_const p.1.1 p.1.2)).prodMk
      (hasDerivAt_const p.1.1 p.2)
  have hn : ∀ᶠ s in 𝓝 p.1.1, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hp.1.1
  have hmaps : ∀ᶠ s in 𝓝 p.1.1, ((s, p.1.2), p.2) ∈ D :=
    hn.mono fun _ hs => ⟨⟨hs, hp.1.2⟩, mem_univ _⟩
  exact (((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp_hasDerivAt p.1.1
    hline hmaps).deriv

private theorem contDiffOn_torusTimeDeriv_sourceParam {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set P}
    {f : ℝ × P → Torus2 → E} (hS : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × P) × SpaceLift => f p.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ S) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × P) × SpaceLift =>
        torusTimeDeriv (fun s => f (s, p.1.2)) p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ S) ×ˢ univ) := by
  let D := (Ioi (0 : ℝ) ×ˢ S) ×ˢ (univ : Set SpaceLift)
  let F (p : (ℝ × P) × SpaceLift) := f p.1 (torusProj p.2)
  let v : (ℝ × P) × SpaceLift := ((1, 0), 0)
  have hD : UniqueDiffOn ℝ D := (isOpen_Ioi.uniqueDiffOn.prod hS).prod uniqueDiffOn_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F D) D :=
    hf.fderivWithin hD (by simp)
  refine ((ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn hd).congr ?_
  intro p hp
  have hline : HasDerivAt (fun s : ℝ => ((s, p.1.2), p.2)) v p.1.1 :=
    ((hasDerivAt_id p.1.1).prodMk (hasDerivAt_const p.1.1 p.1.2)).prodMk
      (hasDerivAt_const p.1.1 p.2)
  have hn : ∀ᶠ s in 𝓝 p.1.1, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hp.1.1
  have hmaps : ∀ᶠ s in 𝓝 p.1.1, ((s, p.1.2), p.2) ∈ D :=
    hn.mono fun _ hs => ⟨⟨hs, hp.1.2⟩, mem_univ _⟩
  exact (((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp_hasDerivAt p.1.1
    hline hmaps).deriv

/-- The source-time derivative used by integration by parts is jointly
smooth on the same domain, including at the moving terminal face. -/
theorem contDiffOn_torusTimeDeriv_restartZeroExtendedRegularizedKernel
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} (hK : IsFundamentalSolOn L T K)
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      torusTimeDeriv (restartZeroExtendedRegularizedKernel K ρ ε p.1.2 x) p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ univ) :=
  contDiffOn_torusTimeDeriv_sourceTerminal
    (f := fun sb => restartZeroExtendedRegularizedKernel K ρ ε sb.2 x sb.1)
    (contDiffOn_restartZeroExtendedRegularizedKernel hK hρ hε x)

/-- The source-time derivative remains jointly smooth when the terminal
spatial point is a parameter. -/
theorem contDiffOn_torusTimeDeriv_restartZeroExtendedRegularizedKernel_spatial
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} (hK : IsFundamentalSolOn L T K)
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (ℝ × (Fin 2 → ℝ))) × (Fin 2 → ℝ) =>
        torusTimeDeriv
          (restartZeroExtendedRegularizedKernel K ρ ε p.1.2.1 (torusProj p.1.2.2))
          p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set (Fin 2 → ℝ)))) ×ˢ univ) := by
  exact contDiffOn_torusTimeDeriv_sourceParam
    (S := Iic T ×ˢ (univ : Set SpaceLift))
    ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)
    (f := fun st =>
      restartZeroExtendedRegularizedKernel K ρ ε st.2.1 (torusProj st.2.2) st.1)
    (contDiffOn_restartZeroExtendedRegularizedKernel_spatial hK hρ hε)

/-- Spatial jets of the two restart integrands are jointly continuous on
closed slabs bounded away from the source initial face. -/
theorem continuousOn_restartZeroExtendedRegularizedKernel_spatialJets
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} (hK : IsFundamentalSolOn L T K)
    (hρ : ρ ∈ mollifierClass) (hε : 0 < ε) (x : Torus2) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ContinuousOn (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      iteratedFDeriv ℝ j (restartZeroExtendedRegularizedKernel K ρ ε p.1.2 x p.1.1 ∘ torusProj) p.2)
        ((Icc a T ×ˢ Icc (0 : ℝ) T) ×ˢ univ) ∧
    ContinuousOn (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      iteratedFDeriv ℝ j (torusTimeDeriv (restartZeroExtendedRegularizedKernel K ρ ε p.1.2 x)
        p.1.1 ∘ torusProj) p.2) ((Icc a T ×ˢ Icc (0 : ℝ) T) ×ˢ univ) := by
  have hD : UniqueDiffOn ℝ (Ioi (0 : ℝ) ×ˢ Iic T) :=
    isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Iic T)
  have hsub : (Icc a T ×ˢ Icc (0 : ℝ) T) ×ˢ (univ : Set SpaceLift) ⊆
      (Ioi (0 : ℝ) ×ˢ Iic T) ×ˢ univ := fun _ hp =>
    ⟨⟨ha.trans_le hp.1.1.1, hp.1.2.2⟩, hp.2⟩
  exact ⟨(continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn
      (f := fun p : ℝ × ℝ => restartZeroExtendedRegularizedKernel K ρ ε p.2 x p.1) hD
      (contDiffOn_restartZeroExtendedRegularizedKernel hK hρ hε x) j).mono hsub,
    (continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn
      (f := fun p : ℝ × ℝ => torusTimeDeriv (restartZeroExtendedRegularizedKernel K ρ ε p.2 x) p.1)
      hD
      (contDiffOn_torusTimeDeriv_restartZeroExtendedRegularizedKernel hK hρ hε x) j).mono hsub⟩

end SourceTerminal

end YangMillsGlobal

end
