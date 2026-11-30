/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.TemporalGauge
public import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.SlabCalculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The spatial derivative of right adjoint transport -/

public section

open Set

namespace YangMillsGlobal.TemporalGauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem partial_right_generator (S : YMHSetting n 𝔤 V)
    {P : Torus2 → 𝔤 →L[ℝ] 𝔤} {w : Torus2 → 𝔤}
    (hP : Differentiable ℝ (P ∘ torusProj)) (hw : Differentiable ℝ (w ∘ torusProj))
    (x : Torus2) (i : Fin 2) :
    torusPartial i (fun y => (P y).comp (bracketCLM S (w y))) x =
      (P x).comp (bracketCLM S (torusPartial i w x)) +
        (torusPartial i P x).comp (bracketCLM S (w x)) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have had := (bracketCLM S).hasFDerivAt.comp y (hw y).hasFDerivAt
  have hd := (hP y).hasFDerivAt.clm_comp had
  rw [torusPartial_torusProj (h := fun z => (P z).comp (bracketCLM S (w z))) hd.differentiableAt,
    torusPartial_torusProj (hw y), torusPartial_torusProj (hP y)]
  exact congrArg (fun D : (Fin 2 → ℝ) →L[ℝ] (𝔤 →L[ℝ] 𝔤) => D (Pi.single i 1)) hd.fderiv

private theorem residual_derivative (S : YMHSetting n 𝔤 V) {T : ℝ}
    (P : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤) (q : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → 𝔤)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ interior (Icc 0 T))
    (hw : Differentiable ℝ (w t ∘ torusProj))
    (hPt : ∀ x, HasDerivAt (fun s => P s x) ((P t x).comp (bracketCLM S (w t x))) t)
    (x : Torus2) (i : Fin 2)
    (hqt : HasDerivAt (fun s => q s x i)
      (torusPartial i (w t) x + S.bracket (q t x i) (w t x)) t) :
    HasDerivAt (fun s => torusPartial i (P s) x - (P s x).comp (bracketCLM S (q s x i)))
      ((torusPartial i (P t) x - (P t x).comp (bracketCLM S (q t x i))).comp
        (bracketCLM S (w t x))) t := by
  have hm := hasDerivAt_torusPartial ht (hP.of_le (by simp)) hPt x i
  have hs := (contDiff_torus_slice hP (interior_subset ht)).differentiable (by simp)
  rw [partial_right_generator S hs hw] at hm
  have hqad := (bracketCLM S).hasFDerivAt.comp_hasDerivAt t hqt
  have hd := hm.sub ((hPt x).clm_comp hqad)
  apply hd.congr_deriv
  ext X
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    bracketCLM_apply, map_add]
  rw [S.bracket_act (q t x i) (w t x) X]
  simp only [map_sub]
  abel

private theorem continuousOn_time_slice {E : Type*} [TopologicalSpace E]
    {T : ℝ} {g : ℝ → Torus2 → E} (y : Fin 2 → ℝ)
    (hg : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun s => g s (torusProj y)) (Icc 0 T) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, mem_univ y⟩)

/-- The spatial compatibility equation follows from the evolution of the transport and
the logarithmic derivative, by uniqueness of a homogeneous linear operator ODE. -/
theorem spatial_rightAdTransport (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (P : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤) (q : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → 𝔤)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hP0 : ∀ x, P 0 x = ContinuousLinearMap.id ℝ 𝔤) (hq0 : ∀ x, q 0 x = 0)
    (hPt : ∀ t ∈ interior (Icc 0 T), ∀ x, HasDerivAt (fun s => P s x)
      ((P t x).comp (bracketCLM S (w t x))) t)
    (hqt : ∀ t ∈ interior (Icc 0 T), ∀ x i, HasDerivAt (fun s => q s x i)
      (torusPartial i (w t) x + S.bracket (q t x i) (w t x)) t) :
    ∀ t ∈ Icc 0 T, ∀ x i, torusPartial i (P t) x = (P t x).comp (bracketCLM S (q t x i)) := by
  intro t ht x i
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let x := torusProj y
  let R := fun s => torusPartial i (P s) x - (P s x).comp (bracketCLM S (q s x i))
  let A := fun s => (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip (bracketCLM S (w s x))
  have hqtime := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp_continuousOn
    (continuousOn_time_slice (g := q) y hq.continuousOn)
  have hR : ContinuousOn R (Icc 0 T) :=
    (continuousOn_time_slice (g := fun s => torusPartial i (P s)) y
      (contDiffOn_torusPartial (m := 0) hT (hP.of_le (by simp)) i).continuousOn).sub
      ((continuousOn_time_slice (g := P) y hP.continuousOn).clm_comp
        ((bracketCLM S).continuous.comp_continuousOn hqtime))
  have hA : ContinuousOn A (Icc 0 T) :=
    (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip.continuous.comp_continuousOn
      ((bracketCLM S).continuous.comp_continuousOn
        (continuousOn_time_slice (g := w) y hw.continuousOn))
  have hD (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt R (A s (R s)) s := by
    have hsi : s ∈ interior (Icc 0 T) := by simpa only [interior_Icc] using hs
    exact residual_derivative S P q w hP hsi
      ((contDiff_torus_slice hw (interior_subset hsi)).differentiable (by simp))
      (hPt s hsi) x i (hqt s hsi x i)
  have hzero : R 0 = 0 := by simp [R, torusPartial, hP0, hq0]
  have heq := linearODE_Icc_unique A hA R (fun _ => 0)
    (fun s hs => hasDerivWithinAt_Icc_of_interior hT hR (hA.clm_apply hR) hD hs)
    (fun s _ => by simpa only [map_zero] using hasDerivWithinAt_const s (Icc 0 T) (0 : 𝔤 →L[ℝ] 𝔤))
    hzero
  exact sub_eq_zero.mp (heq ht)

end YangMillsGlobal.TemporalGauge

end
