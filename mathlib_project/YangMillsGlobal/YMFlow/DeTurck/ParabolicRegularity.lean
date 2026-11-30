/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.SlabCalculus
public import YangMillsGlobal.YMFlow.Gauge.ParameterDependence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # Spatial derivatives of time paths on a closed slab -/

public section

open Set
open scoped Topology

namespace YangMillsGlobal
namespace Parabolic

abbrev Plane := Fin 2 → ℝ

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : ℝ}

/-- Evaluate a path-valued spatial field on spacetime, extending time by its endpoint value. -/
@[expose] noncomputable def evalField (hT : 0 ≤ T) (u : Plane → C(Icc 0 T, E))
    (p : ℝ × Plane) := u p.2 (projIcc 0 T hT p.1)

theorem continuous_evalField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {u : Plane → C(Icc 0 T, E)} (hu : Continuous u) :
    Continuous (evalField hT u) := by
  change Continuous (fun p : ℝ × Plane => u p.2 (projIcc 0 T hT p.1))
  exact (hu.comp continuous_snd).eval (continuous_projIcc.comp continuous_fst)

/-- Differentiate a time path as a single Banach-space-valued function of the spatial variable. -/
@[expose] noncomputable def spacePartial (j : Fin 2) (u : Plane → E) (x : Plane) : E :=
  fderiv ℝ u x (Pi.single j 1)

theorem contDiff_partial {u : Plane → E} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (spacePartial j u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem partial_clm (L : E →L[ℝ] F) {u : Plane → E} (hu : Differentiable ℝ u) (j : Fin 2) :
    spacePartial j (fun x => L (u x)) = fun x => L (spacePartial j u x) := by
  funext x
  exact congrArg (fun D : Plane →L[ℝ] F => D (Pi.single j 1))
    ((L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv)

theorem partial_add {u v : Plane → E} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (j : Fin 2) :
    spacePartial j (fun x => u x + v x) = fun x => spacePartial j u x + spacePartial j v x := by
  funext x
  exact congrArg (fun D : Plane →L[ℝ] E => D (Pi.single j 1))
    (((hu x).hasFDerivAt.add (hv x).hasFDerivAt).fderiv)

/-- An integrated time equation differentiates in space because time integration is bounded linear
on the Banach space of time paths. -/
def HasVelocity (hT : 0 ≤ T) (u v : Plane → C(Icc 0 T, E)) : Prop :=
  ∃ A : Plane → E, ContDiff ℝ (⊤ : ℕ∞) A ∧ ∀ x, u x =
    ContinuousMap.const _ (A x) + TemporalGauge.primitiveCLM hT (v x)

theorem hasVelocity_of_hasDerivAt [CompleteSpace E] (hT : 0 ≤ T)
    {u v : Plane → C(Icc 0 T, E)} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hd : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => evalField hT u (s, x))
      (evalField hT v (t, x)) t) : HasVelocity hT u v := by
  let zeroT : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  refine ⟨fun x => u x zeroT, (ContinuousMap.evalCLM ℝ (M := E) zeroT).contDiff.comp hu, ?_⟩
  intro x
  ext t : 1
  let F := TemporalGauge.extendCurve hT (u x)
  let G := TemporalGauge.extendCurve hT (v x)
  have ht : 0 ≤ t.val := t.2.1
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) (f' := G)
    ht (TemporalGauge.continuous_extendCurve hT (u x)).continuousOn
    (fun s hs => hd x s ⟨hs.1, hs.2.trans_le t.2.2⟩)
    ((TemporalGauge.continuous_extendCurve hT (v x)).intervalIntegrable _ _)
  change u x t = u x zeroT + ∫ s in (0 : ℝ)..t.val, G s
  rw [hft]
  simp only [F, TemporalGauge.extendCurve_of_mem hT _ t.2, TemporalGauge.extendCurve_of_mem hT _
    (show (0 : ℝ) ∈ Icc 0 T from zeroT.2)]
  abel

theorem HasVelocity.spacePartial (hT : 0 ≤ T) {u v : Plane → C(Icc 0 T, E)}
    (h : HasVelocity hT u v) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (j : Fin 2) :
    HasVelocity hT (Parabolic.spacePartial j u) (Parabolic.spacePartial j v) := by
  obtain ⟨A, hA, heq⟩ := h
  refine ⟨Parabolic.spacePartial j A, contDiff_partial hA j, ?_⟩
  let L := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) (M := E)
  let K := TemporalGauge.primitiveCLM (E := E) hT
  have hL : Differentiable ℝ (fun x => L (A x)) :=
    L.differentiable.comp (hA.differentiable (by simp))
  have hK : Differentiable ℝ (fun x => K (v x)) :=
    K.differentiable.comp (hv.differentiable (by simp))
  have hfun : u = fun x => L (A x) + K (v x) := funext heq
  rw [hfun, partial_add hL hK, partial_clm L (hA.differentiable (by simp)),
    partial_clm K (hv.differentiable (by simp))]
  exact fun _ => rfl

theorem HasVelocity.hasDerivAt [CompleteSpace E] (hT : 0 ≤ T) {u v : Plane → C(Icc 0 T, E)}
    (h : HasVelocity hT u v) (x : Plane) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => evalField hT u (s, x)) (evalField hT v (t, x)) t := by
  obtain ⟨A, _, heq⟩ := h
  have hmem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hd := TemporalGauge.hasDerivWithinAt_primitiveCLM hT (v x) t hmem
  have hn : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have he : (fun s => evalField hT u (s, x)) =
      fun s => A x + TemporalGauge.extendCurve hT (TemporalGauge.primitiveCLM hT (v x)) s := by
    funext s
    simp only [evalField, heq, ContinuousMap.add_apply, ContinuousMap.const_apply,
      TemporalGauge.extendCurve]
  rw [he]
  simpa only [evalField, projIcc_of_mem hT hmem] using
    ((hd.hasDerivAt hn).const_add (A x))

/-- Iterated coordinate derivatives, with the head of the list applied last. -/
@[expose] noncomputable def spaceWord : List (Fin 2) → (Plane → E) → Plane → E
  | [], u => u
  | j :: w, u => spacePartial j (spaceWord w u)

theorem smooth_spaceWord {u : Plane → E} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceWord w u) := by
  induction w with
  | nil => exact hu
  | cons j w ih => exact contDiff_partial ih j

theorem HasVelocity.spaceWord (hT : 0 ≤ T) {u v : Plane → C(Icc 0 T, E)}
    (h : HasVelocity hT u v) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (w : List (Fin 2)) :
    HasVelocity hT (Parabolic.spaceWord w u) (Parabolic.spaceWord w v) := by
  induction w with
  | nil => exact h
  | cons j w ih => exact ih.spacePartial hT (smooth_spaceWord hv w) j

/-- Every spatial derivative, evaluated on the time slab, has joint regularity of order m. -/
@[expose] def Regular (hT : 0 ≤ T) (m : ℕ) (u : Plane → C(Icc 0 T, E)) : Prop :=
  ∀ w, ContDiffOn ℝ m (evalField hT (spaceWord w u)) (Icc 0 T ×ˢ univ)

theorem Regular.contDiffOn {hT : 0 ≤ T} {m : ℕ} {u : Plane → C(Icc 0 T, E)}
    (h : Regular hT m u) :
    ContDiffOn ℝ m (evalField hT u) (Icc 0 T ×ˢ univ) := h []

theorem regular_zero (hT : 0 ≤ T) {u : Plane → C(Icc 0 T, E)} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Regular hT 0 u := fun w => contDiffOn_zero.mpr
      (continuous_evalField hT (smooth_spaceWord hu w).continuous).continuousOn

theorem spaceWord_append_singleton (w : List (Fin 2)) (j : Fin 2) (u : Plane → E) :
    spaceWord (w ++ [j]) u = spaceWord w (spacePartial j u) := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (spacePartial i) ih

theorem Regular.spacePartial {hT : 0 ≤ T} {m : ℕ} {u : Plane → C(Icc 0 T, E)}
    (hu : Regular hT m u) (j : Fin 2) : Regular hT m (Parabolic.spacePartial j u) := by
  intro w
  rw [← spaceWord_append_singleton]
  exact hu _

theorem spaceWord_add {u v : Plane → E} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (w : List (Fin 2)) :
    spaceWord w (fun x => u x + v x) = fun x => spaceWord w u x + spaceWord w v x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change spacePartial j (spaceWord w _) = _
    rw [ih, partial_add ((smooth_spaceWord hu w).differentiable (by simp))
      ((smooth_spaceWord hv w).differentiable (by simp))]
    rfl

theorem Regular.add {hT : 0 ≤ T} {m : ℕ} {u v : Plane → C(Icc 0 T, E)}
    (hru : Regular hT m u) (hrv : Regular hT m v) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) : Regular hT m (fun x => u x + v x) := by
  intro w
  rw [spaceWord_add hu hv]
  exact (hru w).add (hrv w)

theorem spaceWord_clm (L : E →L[ℝ] F) {u : Plane → E} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (w : List (Fin 2)) :
    spaceWord w (fun x => L (u x)) = fun x => L (spaceWord w u x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change spacePartial j (spaceWord w _) = _
    rw [ih, partial_clm L ((smooth_spaceWord hu w).differentiable (by simp))]
    rfl

theorem Regular.clm {hT : 0 ≤ T} {m : ℕ} {u : Plane → C(Icc 0 T, E)}
    (hru : Regular hT m u) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (L : E →L[ℝ] F) :
    Regular hT m (fun x => L.compLeftContinuous ℝ _ (u x)) := by
  intro w
  rw [spaceWord_clm _ hu]
  exact L.contDiff.comp_contDiffOn (hru w)

private theorem spacePartial_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {u : Plane → E} {v : Plane → F} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (j : Fin 2) : spacePartial j (fun x => B (u x) (v x)) =
      fun x => B (u x) (spacePartial j v x) + B (spacePartial j u x) (v x) := by
  funext x
  exact congrArg (fun D : Plane →L[ℝ] G => D (Pi.single j 1))
    (((B.hasFDerivAt.comp x (hu x).hasFDerivAt).clm_apply (hv x).hasFDerivAt).fderiv)

theorem Regular.bilinear {hT : 0 ≤ T} {m : ℕ}
    {u : Plane → C(Icc 0 T, E)} {v : Plane → C(Icc 0 T, F)}
    (hru : Regular hT m u) (hrv : Regular hT m v)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (B : E →L[ℝ] F →L[ℝ] G)
    (K : C(Icc 0 T, E) →L[ℝ] C(Icc 0 T, F) →L[ℝ] C(Icc 0 T, G))
    (hk : ∀ f g t, K f g t = B (f t) (g t)) :
    Regular hT m (fun x => K (u x) (v x)) := by
  intro w
  induction w using List.reverseRecOn generalizing u v with
  | nil =>
    have heq : evalField hT (spaceWord [] (fun x => K (u x) (v x))) =
        fun p => B (evalField hT u p) (evalField hT v p) := funext fun p => hk _ _ _
    rw [heq]
    exact (B.contDiff.comp_contDiffOn (hru [])).clm_apply (hrv [])
  | append_singleton w j ih =>
    rw [spaceWord_append_singleton, spacePartial_bilinear K (hu.differentiable (by simp))
      (hv.differentiable (by simp))]
    have hp := contDiff_partial hu j
    have hq := contDiff_partial hv j
    rw [spaceWord_add (u := fun x => K (u x) (Parabolic.spacePartial j v x))
      (v := fun x => K (Parabolic.spacePartial j u x) (v x))
      ((K.contDiff.comp hu).clm_apply hq) ((K.contDiff.comp hp).clm_apply hv)]
    exact (ih hru (hrv.spacePartial j) hu hq).add (ih (hru.spacePartial j) hrv hp hv)

private noncomputable def coordinateCLM (v : Fin 2 → E) : Plane →L[ℝ] E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).smulRight (v j)

private theorem coordinateCLM_reconstruct (L : Plane →L[ℝ] E) :
    coordinateCLM (fun j => L (Pi.single j 1)) = L := by
  ext v
  simp only [coordinateCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem hasFDerivAt_evalField (hT : 0 ≤ T) {u : Plane → C(Icc 0 T, E)}
    (hu : Differentiable ℝ u) (t : ℝ) (x : Plane) :
    HasFDerivAt (fun y => evalField hT u (t, y))
      (coordinateCLM (fun j => evalField hT (spacePartial j u) (t, x))) x := by
  let L := ContinuousMap.evalCLM ℝ (M := E) (projIcc 0 T hT t)
  have hd := L.hasFDerivAt.comp x (hu x).hasFDerivAt
  exact (coordinateCLM_reconstruct (L.comp (fderiv ℝ u x))) ▸ hd

/-- A time derivative whose spatial derivatives are jointly C^m upgrades the solution
and all its spatial derivatives from joint C^m to joint C^(m+1). -/
theorem regular_succ_of_velocity [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {u v : Plane → C(Icc 0 T, E)} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (heq : HasVelocity hT.le u v)
    (m : ℕ) (hru : Regular hT.le m u) (hrv : Regular hT.le m v) : Regular hT.le (m+1) u := by
  intro w
  let V := fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (evalField hT.le (spaceWord w v) z)
  let D := fun z => coordinateCLM (fun j => evalField hT.le (spaceWord (j::w) u) z)
  have hV : ContDiffOn ℝ m V (Icc 0 T ×ˢ univ) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn (hrv w)
  have hD : ContDiffOn ℝ m D (Icc 0 T ×ˢ univ) := by
    apply ContDiffOn.sum
    intro j _
    exact ((ContinuousLinearMap.smulRightL ℝ Plane E) _).contDiff.comp_contDiffOn (hru (j::w))
  apply contDiffOn_slab_succ_of_partials hT m (hru w).continuousOn hV hD
  · exact fun z hz => ((heq.spaceWord hT.le hv w).hasDerivAt hT.le z.2 hz).hasFDerivAt
  · exact fun z _ => hasFDerivAt_evalField hT.le ((smooth_spaceWord hu w).differentiable (by simp))
      z.1 z.2

end Parabolic
end YangMillsGlobal

end
