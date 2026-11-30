/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Positive-time restart of rough-start scalar propagation

From any positive time `s`, the given propagation is the actual covariant heat kernel applied
to its smooth slice `v s`. Every ordered terminal covariant derivative word commutes with that
kernel integral, so the all-order terminal Gaussian bound gives
`√(t-s)^|w| ‖D^w v(t)‖ ≲ (1 + N^|w|) sup ‖v(s)‖`. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A terminal covariant derivative preserves joint smoothness of the lifted kernel. -/
private theorem contDiff_covD_terminalLift {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {A : Torus2 → OneFormVal 𝔤}
    {m : ℕ∞ω} {F : P → Torus2 → V}
    (hA : ContDiff ℝ m (A ∘ torusProj))
    (hF : ContDiff ℝ (m + 1) (fun q : P × (Fin 2 → ℝ) => F q.1 (torusProj q.2)))
    (j : Fin 2) :
    ContDiff ℝ m (fun q : P × (Fin 2 → ℝ) => covD act A j (F q.1) (torusProj q.2)) := by
  let direction : P × (Fin 2 → ℝ) := (0, Pi.single j 1)
  let L := ContinuousLinearMap.apply ℝ V direction
  have hPartial : ContDiff ℝ m
      (fun q : P × (Fin 2 → ℝ) => torusPartial j (F q.1) (torusProj q.2)) := by
    have hEq : (fun q : P × (Fin 2 → ℝ) => torusPartial j (F q.1) (torusProj q.2)) =
        L ∘ fderiv ℝ (fun q : P × (Fin 2 → ℝ) => F q.1 (torusProj q.2)) := by
      funext q
      have hJoint := (hF.differentiable (by simp) q).hasFDerivAt
      have hSlice := hJoint.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      change HasFDerivAt (F q.1 ∘ torusProj) _ q.2 at hSlice
      rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
      rfl
    rw [hEq]
    exact L.contDiff.comp (hF.fderiv_right le_rfl)
  have hAj : ContDiff ℝ m (fun q : P × (Fin 2 → ℝ) => A (torusProj q.2) j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).comp contDiff_snd
  exact hPartial.add
    ((act.toContinuousBilinearMap.contDiff.comp hAj).clm_apply (hF.of_le (by simp)))

/-- Copy of the private `covD_integral_of_continuous_terminal_pair` (RestartEstimates L470). -/
private theorem covD_integral_of_continuous_torusPair
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) (A : Torus2 → OneFormVal 𝔤) (hA : Continuous A)
    (j : Fin 2) {F : Torus2 → Torus2 → V}
    (hF : Continuous (fun q : Torus2 × Torus2 => F q.1 q.2))
    (hD : Continuous (fun q : Torus2 × Torus2 => covD act A j (F q.1) q.2))
    (hDiff : ∀ y, Differentiable ℝ (F y ∘ torusProj)) (x : Torus2) :
    covD act A j (fun z => ∫ y, F y z) x = ∫ y, covD act A j (F y) x := by
  have hCompact : IsCompact (univ : Set (Torus2 × Torus2)) := isCompact_univ
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨D, hD'⟩ := hCompact.exists_bound_of_continuousOn hD.continuousOn
  refine covD_integral_of_dominated act A hA j F (fun _ => C) (fun _ => D)
    (integrable_const _) (integrable_const _) ?_ ?_ ?_ (ae_of_all _ hDiff) x
  · intro z
    exact (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro z
    exact (hD.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ae_of_all _ fun y z => ⟨hC (y, z) (mem_univ _), hD' (y, z) (mem_univ _)⟩

/-- Joint smoothness of every terminal covariant word of a jointly smooth family. -/
private theorem contDiff_covariantDerivativeWord_terminalLift {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {F : P → Torus2 → V}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (Fin 2 → ℝ) => F q.1 (torusProj q.2)))
    (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (Fin 2 → ℝ) =>
      covariantDerivativeWord act A (F q.1) w (torusProj q.2)) := by
  induction w with
  | nil => exact hF
  | cons i w ih =>
    exact contDiff_covD_terminalLift act hA
      (F := fun a => covariantDerivativeWord act A (F a) w) (by simpa using ih) i

/-- Every ordered terminal covariant word commutes with integration in the source
variable of a jointly smooth family on `𝕋² × 𝕋²`. -/
theorem covariantDerivativeWord_integral_of_joint_contDiff
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {F : Torus2 → Torus2 → V}
    (hF : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => F (torusProj q.1) (torusProj q.2)))
    (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord act A (fun z => ∫ y, F y z) w x =
      ∫ y, covariantDerivativeWord act A (F y) w x := by
  have hquot := torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap
  have hW (u : List (Fin 2)) : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        covariantDerivativeWord act A (F (torusProj q.1)) u (torusProj q.2)) :=
    contDiff_covariantDerivativeWord_terminalLift act hA (F := fun η => F (torusProj η)) hF u
  have hWc (u : List (Fin 2)) : Continuous (fun q : Torus2 × Torus2 =>
      covariantDerivativeWord act A (F q.1) u q.2) :=
    hquot.continuous_comp_iff.mp (hW u).continuous
  have hAc : Continuous A := continuous_of_continuous_comp_torusProj hA.continuous
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hDiff (y : Torus2) :
        Differentiable ℝ (covariantDerivativeWord act A (F y) w ∘ torusProj) := by
      obtain ⟨η, rfl⟩ := torusProj_surjective y
      exact ((hW w).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    change covD act A i (covariantDerivativeWord act A (fun z => ∫ y, F y z) w) x =
      ∫ y, covD act A i (covariantDerivativeWord act A (F y) w) x
    rw [funext ih]
    exact covD_integral_of_continuous_torusPair act A hAc i
      (F := fun y => covariantDerivativeWord act A (F y) w) (hWc w) (hWc (i :: w)) hDiff x

/-- Positive-time restart (L1453–1465, L6236–6240): from any `0 < s < t ≤ T` the given
rough-start propagation is the actual kernel applied to its smooth slice at time `s`. -/
theorem integral_isCovHeatKernel_apply_isCovHeatPropagation_eq (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    (∫ y, p s y t x (v s y)) = v t x := by
  let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hv' : IsPropagationFrom (fun r => covLap act (B r)) κ T v₀ v := hv
  have hSlab : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hvSlab : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s T) v :=
    ⟨hv'.1.1.mono (prod_mono_left hSlab), fun r hr => hv'.1.2 r (interior_mono hSlab hr)⟩
  have hBSlab : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc s T ×ˢ univ) :=
    hB.1.mono (prod_mono_left hSlab)
  exact Proofs.integral_covHeatKernel_apply_classical_eq act S.inner_rhoStar_left hp
    le_rfl hs hst ht hBSlab hvSlab x

/-- Every terminal covariant word of the propagation at `t` is the kernel word integrated
against the slice at `s`. -/
theorem covariantDerivativeWord_isCovHeatPropagation_eq_integral (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x =
      ∫ y, covariantDerivativeKernelWord ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (B t) (p s y t) w x (v s y) := by
  let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hv' : IsPropagationFrom (fun r => covLap act (B r)) κ T v₀ v := hv
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hRep : (fun z => ∫ y, p s y t z (v s y)) = v t :=
    funext (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hB hv hp hs hst ht)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice hB.1 ⟨hs.trans hst, ht⟩
  have hvs : ContDiff ℝ (⊤ : ℕ∞) (v s ∘ torusProj) :=
    contDiff_torusLift_slice hv'.1.1 ⟨hs, hst.le.trans ht⟩
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      p s (torusProj q.1) t (torusProj q.2) (v s (torusProj q.1))) :=
    (hp'.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).clm_apply (hvs.comp contDiff_fst)
  have hI := covariantDerivativeWord_integral_of_joint_contDiff act hA
    (F := fun y z => p s y t z (v s y)) hF w x
  rw [← hRep]
  refine hI.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  have hK : ContDiff ℝ (⊤ : ℕ∞) (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hp'.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  exact (Proofs.covariantDerivativeKernelWord_apply_of_contDiff act hA hK w x (v s y)).symm

/-- All-order positive restart estimate:
`√(t-s)^k ‖D^w v(t,x)‖ ≤ C (1 + N_k^k) sup_y ‖v(s,y)‖` for `|w| = k`, `t - s ≤ 1`. -/
theorem exists_norm_covariantDerivativeWord_isCovHeatPropagation_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
        Real.sqrt (t - s) ^ k * ‖covariantDerivativeWord
            ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖ ≤
          C * (1 + scalarTerminalWordCurvatureControl S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B s t k ^ k) *
            ⨆ y : Torus2, ‖v s y‖ := by
  obtain ⟨C, hC, hK⟩ := Proofs.exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔤) (E := V) (V := V) (n := n) k
  refine ⟨32 * Real.pi * C, mul_pos (by positivity) hC, ?_⟩
  intro S κ T B hB v₀ v hv s t hs hst ht hlag w hw x
  let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hv' : IsPropagationFrom (fun r => covLap act (B r)) κ T v₀ v := hv
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S
    (hs.trans (hst.trans_le ht)) hB).1
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  let N := scalarTerminalWordCurvatureControl S act B s t k
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k).1
  let g : C(Torus2, V) := ⟨v s, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv'.1.1 ⟨hs, hst.le.trans ht⟩).continuous⟩
  let D := C * (1 + N ^ k) * ‖g‖ / Real.sqrt d ^ (k + 2)
  let η (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hD : 0 ≤ D :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (add_nonneg zero_le_one (pow_nonneg hN k)))
      (norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hη : Continuous η :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hPoint (y : Torus2) :
      ‖covariantDerivativeKernelWord act (B t) (p s y t) w x (v s y)‖ ≤ D * η y := by
    have hKy := hK S act S.ρStar_act S.inner_rhoStar_left hB hp hs hst ht hlag y x w hw
    calc
      _ ≤ ‖covariantDerivativeKernelWord act (B t) (p s y t) w x‖ * ‖v s y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (1 + N ^ k) * η y / Real.sqrt d ^ (k + 2)) * ‖g‖ :=
        mul_le_mul hKy (g.norm_coe_le_norm y) (norm_nonneg _) ((norm_nonneg _).trans hKy)
      _ = D * η y := by dsimp only [D]; ring
  have hNorm : ‖∫ y, covariantDerivativeKernelWord act (B t) (p s y t) w x (v s y)‖ ≤
      D * (32 * Real.pi * d) := calc
    _ ≤ ∫ y, D * η y :=
      norm_integral_le_of_norm_le
        ((hη.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ hPoint)
    _ = D * ∫ y, η y := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD
  have hg : ‖g‖ = ⨆ y : Torus2, ‖v s y‖ := ContinuousMap.norm_eq_iSup_norm g
  change Real.sqrt d ^ k * ‖covariantDerivativeWord act (B t) (v t) w x‖ ≤
    32 * Real.pi * C * (1 + N ^ k) * _
  rw [covariantDerivativeWord_isCovHeatPropagation_eq_integral S hB hv hp hs hst ht w x, ← hg]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  calc
    _ ≤ Real.sqrt d ^ k * (D * (32 * Real.pi * d)) :=
      mul_le_mul_of_nonneg_left hNorm (pow_nonneg hsd.le _)
    _ = _ := by
      rw [show 32 * Real.pi * d = 32 * Real.pi * Real.sqrt d ^ 2 by
        rw [Real.sq_sqrt hd.le]]
      dsimp only [D]
      field_simp [hsd.ne']
      ring

/-- The `s = t/2` form used by F-7a (`t ≤ 2` keeps the lag at most one). -/
theorem exists_norm_covariantDerivativeWord_isCovHeatPropagation_le_half (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
      ∀ t ∈ Ioc 0 T, t ≤ 2 → ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
        Real.sqrt t ^ k * ‖covariantDerivativeWord
            ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖ ≤
          C * (1 + scalarTerminalWordCurvatureControl S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B (t / 2) t k ^ k) *
            ⨆ y : Torus2, ‖v (t / 2) y‖ := by
  obtain ⟨C, hC, hE⟩ := exists_norm_covariantDerivativeWord_isCovHeatPropagation_le
    (n := n) (𝔤 := 𝔤) (V := V) k
  refine ⟨Real.sqrt 2 ^ k * C, mul_pos (pow_pos (Real.sqrt_pos.2 two_pos) k) hC, ?_⟩
  intro S κ T B hB v₀ v hv t ht ht₂ w hw x
  have hlag : t - t / 2 ≤ 1 := by linarith [ht₂]
  have h := hE S hB hv (half_pos ht.1) (half_lt_self ht.1) ht.2 hlag w hw x
  have hsq : Real.sqrt t ^ k = Real.sqrt 2 ^ k * Real.sqrt (t - t / 2) ^ k := by
    rw [← mul_pow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  rw [hsq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end YangMillsGlobal

end
