/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.TemporalGauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Flatness of the spatial logarithmic derivative -/

public section

open Set MeasureTheory

namespace YangMillsGlobal.TemporalGauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem log_curvature_deriv (S : YMHSetting n 𝔤 V) {T : ℝ}
    (q : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → 𝔤)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ interior (Icc 0 T))
    (hw : ContDiff ℝ 2 (w t ∘ torusProj))
    (hqt : ∀ x i, HasDerivAt (fun s => q s x i) (covD S.bracket (q t) i (w t) x) t)
    (x : Torus2) (i j : Fin 2) :
    HasDerivAt (fun s => curvature S (q s) x i j)
      (S.bracket (curvature S (q t) x i j) (w t x)) t := by
  let d (k : Fin 2) := covD S.bracket (q t) k (w t)
  have hcomp (k : Fin 2) : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2) k) (Icc 0 T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp_contDiffOn (hq.of_le (by simp))
  have hcomm := covD_commutator S
    ((contDiff_torus_slice hq (interior_subset ht)).of_le (by simp)) hw i j x
  have hm (k l : Fin 2) := hasDerivAt_torusPartial (u := fun s y => q s y l) ht
    (hcomp l) (fun y => hqt y l) x k
  have hb := ((bracketCLM S).hasFDerivAt.comp_hasDerivAt t (hqt x i)).clm_apply (hqt x j)
  have hd := ((hm i j).sub (hm j i)).add hb
  apply hd.congr_deriv
  rw [← hcomm]
  change torusPartial i (d j) x - torusPartial j (d i) x +
    (S.bracket (d i x) (q t x j) + S.bracket (q t x i) (d j x)) =
    (torusPartial i (d j) x + S.bracket (q t x i) (d j x)) -
    (torusPartial j (d i) x + S.bracket (q t x j) (d i x))
  rw [S.bracket_swap (q t x j) (d i x)]
  abel

/-- An initially zero connection evolving by the infinitesimal gauge action stays flat. -/
theorem logarithmic_curvature_zero (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (q : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → 𝔤)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hw : ∀ t ∈ interior (Icc 0 T), ContDiff ℝ 2 (w t ∘ torusProj))
    (hzero : ∀ x, q 0 x = 0)
    (hqt : ∀ t ∈ interior (Icc 0 T), ∀ x i,
      HasDerivAt (fun s => q s x i) (covD S.bracket (q t) i (w t) x) t) :
    ∀ t ∈ Icc 0 T, ∀ x i j, curvature S (q t) x i j = 0 := by
  have h01 (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) : curvature S (q t) x 0 1 = 0 := by
    let f (s : ℝ) := curvature S (q s) x 0 1
    obtain ⟨y, hy⟩ := torusProj_surjective x
    have hc : ContinuousOn f (Icc 0 T) := by
      subst x
      exact (contDiffOn_curvature S hT (m := 0) (hq.of_le (by simp))).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ y⟩)
    have hinit : f 0 = 0 := by simp [f, curvature, hzero, torusPartial]
    have d (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r => inner ℝ (f r) (f r)) 0 s := by
      have hsi : s ∈ interior (Icc 0 T) := by
        rw [interior_Icc]
        exact ⟨hs.1, hs.2.trans_le ht.2⟩
      have h := log_curvature_deriv S q w hq hsi (hw s hsi) (hqt s hsi) x 0 1
      change HasDerivAt f (S.bracket (f s) (w s x)) s at h
      have hz : inner ℝ (S.bracket (f s) (w s x)) (f s) = 0 := by
        rw [S.inner_bracket_left, S.bracket_self]
        simp
      have hz' : inner ℝ (f s) (S.bracket (f s) (w s x)) = 0 :=
        (real_inner_comm _ _).trans hz
      simpa only [hz, hz', add_zero] using h.inner ℝ h
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hc.inner hc).mono (Icc_subset_Icc_right ht.2)) d
      (intervalIntegrable_const (a := 0) (b := t))
    have hn : (0 : ℝ) = ‖f t‖ ^ 2 := by simpa [hinit] using hft
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f t)] : ‖f t‖ = 0)
  intro t ht x i j
  fin_cases i <;> fin_cases j
  · exact curvature_self ..
  · exact h01 t ht x
  · change curvature S (q t) x 1 0 = 0
    rw [curvature_swap S (q t) x, h01 t ht x, neg_zero]
  · exact curvature_self ..

end YangMillsGlobal.TemporalGauge

end
