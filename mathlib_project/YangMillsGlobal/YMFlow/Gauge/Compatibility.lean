/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.JointRegularity
public import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Smooth temporal transport and logarithmic derivative -/

public section

namespace YangMillsGlobal.TemporalGauge

open Set

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The temporal gauge fields are actual smooth solutions of their linear
equations, constructed from the temporal coefficient alone. -/
theorem exists_smooth_temporalTransport (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (w : ℝ → Torus2 → 𝔤)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => w z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) :
    ∃ (P : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤) (q : ℝ → Torus2 → OneFormVal 𝔤),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => P z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × GaugePlane => q z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) ∧
      (∀ x, P 0 x = ContinuousLinearMap.id ℝ 𝔤) ∧ (∀ x, q 0 x = 0) ∧
      (∀ t ∈ interior (Icc 0 T), ∀ x, HasDerivAt (fun s => P s x)
        ((P t x).comp (bracketCLM S (w t x))) t) ∧
      (∀ t ∈ interior (Icc 0 T), ∀ x i, HasDerivAt (fun s => q s x i)
        (torusPartial i (w t) x + S.bracket (q t x i) (w t x)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ x X Y, P t x (S.bracket X Y) = S.bracket (P t x X) (P t x Y)) := by
  let C := fun t x => (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip (bracketCLM S (w t x))
  have hC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => C z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip.contDiff.comp_contDiffOn
      ((bracketCLM S).contDiff.comp_contDiffOn hw)
  let A := fun t x => -(bracketCLM S (w t x))
  have hA : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => A z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    ((bracketCLM S).contDiff.comp_contDiffOn hw).neg
  have hdw (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => torusPartial i (w z.1) (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    contDiffOn_torusPartial hT (by simpa using hw) i
  let P := torusLinearSolution hT.le C hC.continuousOn (fun _ => ContinuousLinearMap.id ℝ 𝔤)
  let Q := fun i => torusForcedSolution hT.le A hA.continuousOn
    (fun t => torusPartial i (w t)) (hdw i).continuousOn (fun _ => 0)
  let q := fun t x => WithLp.toLp 2 (fun i => Q i t x)
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => P z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    contDiffOn_torusLinearSolution hT C hC _ contDiff_const
  have hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × GaugePlane => q z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) := by
    apply (contDiffOn_piLp 2).2
    intro i
    exact contDiffOn_torusForcedSolution hT A hA _ (hdw i) _ contDiff_const
  have hP0 (x : Torus2) : P 0 x = ContinuousLinearMap.id ℝ 𝔤 :=
    torusLinearSolution_initial hT.le C hC.continuousOn _ x
  have hq0 (x : Torus2) : q 0 x = 0 := by
    apply PiLp.ext
    intro i
    exact torusForcedSolution_initial hT.le A hA.continuousOn _ (hdw i).continuousOn _ x
  have hPd (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) :
      HasDerivWithinAt (fun s => P s x) ((P t x).comp (bracketCLM S (w t x))) (Icc 0 T) t :=
    hasDerivWithinAt_torusLinearSolution hT.le C hC.continuousOn _ x t ht
  have hqd (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) (i : Fin 2) :
      HasDerivWithinAt (fun s => q s x i)
        (torusPartial i (w t) x + S.bracket (q t x i) (w t x)) (Icc 0 T) t := by
    have hd := hasDerivWithinAt_torusForcedSolution hT.le A hA.continuousOn
      (fun t => torusPartial i (w t)) (hdw i).continuousOn (fun _ => 0) x t ht
    change HasDerivWithinAt (fun s => Q i s x)
      (A t x (Q i t x) + torusPartial i (w t) x) (Icc 0 T) t at hd
    change HasDerivWithinAt (fun s => Q i s x)
      (torusPartial i (w t) x + S.bracket (Q i t x) (w t x)) (Icc 0 T) t
    convert hd using 1
    simp only [A, neg_apply, bracketCLM_apply, S.bracket_swap (w t x) (Q i t x), add_comm]
  refine ⟨P, q, hP, hq, hP0, hq0, ?_, ?_, ?_⟩
  · intro t ht x
    exact (hPd t (interior_subset ht) x).hasDerivAt (by
      rw [interior_Icc] at ht
      exact Icc_mem_nhds ht.1 ht.2)
  · intro t ht x i
    exact (hqd t (interior_subset ht) x i).hasDerivAt (by
      rw [interior_Icc] at ht
      exact Icc_mem_nhds ht.1 ht.2)
  · intro t ht x X Y
    have hwx := continuousOn_torusTimeSlice w hw.continuousOn x
    obtain ⟨R, hR0, hRd, hRbr, _⟩ := exists_rightAdTransport_Icc S hT.le (fun s => w s x) hwx
    have hCx : ContinuousOn (fun s => C s x) (Icc 0 T) :=
      continuousOn_torusTimeSlice C hC.continuousOn x
    have heq := linearODE_Icc_unique (fun s => C s x) hCx (fun s => P s x) R
      (fun s hs => hPd s hs x) hRd ((hP0 x).trans hR0.symm)
    have heqt : P t x = R t := heq ht
    rw [heqt]
    exact hRbr t ht X Y

end YangMillsGlobal.TemporalGauge

end
