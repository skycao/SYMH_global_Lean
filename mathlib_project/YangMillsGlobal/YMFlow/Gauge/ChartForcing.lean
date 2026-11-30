/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ExpChart
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Local coefficients for the exponential DeTurck gauge -/

public section

open Set
open scoped NNReal

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private noncomputable def chartQuadratic (x : 𝔤 × (Fin 2 → 𝔤)) : 𝔤 :=
  (S.gaugeExpRightLogDifferential x.1).inverse
    (∑ j, fderiv ℝ S.gaugeExpRightLogDifferential x.1 (x.2 j) (x.2 j))

private noncomputable def chartLinear (x : 𝔤 × (Fin 2 → 𝔤)) :
    OneFormVal 𝔤 × 𝔤 →L[ℝ] 𝔤 :=
  -((S.gaugeExpRightLogDifferential x.1).inverse.comp
    ((∑ j : Fin 2, (fderiv ℝ S.gaugeExpAdjoint x.1 (x.2 j)).comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).comp
          (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) 𝔤))) +
      (S.gaugeExpAdjoint x.1).comp (ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) 𝔤)))

private theorem contDiffOn_chartQuadratic :
    ContDiffOn ℝ (⊤ : ℕ∞) S.chartQuadratic
      {x : 𝔤 × (Fin 2 → 𝔤) | (S.gaugeExpRightLogDifferential x.1).IsInvertible} := by
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : 𝔤 × (Fin 2 → 𝔤) => (S.gaugeExpRightLogDifferential x.1).inverse)
      {x | (S.gaugeExpRightLogDifferential x.1).IsInvertible} :=
    S.contDiffOn_gaugeExpRightLogDifferential_inverse.comp
      contDiff_fst.contDiffOn (fun _ hx => hx)
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpRightLogDifferential) :=
    S.contDiff_gaugeExpRightLogDifferential.fderiv_right (by simp)
  have hOne (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : 𝔤 × (Fin 2 → 𝔤) =>
        fderiv ℝ S.gaugeExpRightLogDifferential x.1 (x.2 j) (x.2 j)) := by
    have hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔤 × (Fin 2 → 𝔤) => x.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin 2 => 𝔤) j).comp contDiff_snd
    exact ((hD.comp contDiff_fst).clm_apply hP).clm_apply hP
  have hSum : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔤 × (Fin 2 → 𝔤) =>
      ∑ j, fderiv ℝ S.gaugeExpRightLogDifferential x.1 (x.2 j) (x.2 j)) := by
    simpa only [Fin.sum_univ_two] using (hOne 0).add (hOne 1)
  exact hInv.clm_apply hSum.contDiffOn

private theorem contDiffOn_chartLinear :
    ContDiffOn ℝ (⊤ : ℕ∞) S.chartLinear
      {x : 𝔤 × (Fin 2 → 𝔤) | (S.gaugeExpRightLogDifferential x.1).IsInvertible} := by
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : 𝔤 × (Fin 2 → 𝔤) => (S.gaugeExpRightLogDifferential x.1).inverse)
      {x | (S.gaugeExpRightLogDifferential x.1).IsInvertible} :=
    S.contDiffOn_gaugeExpRightLogDifferential_inverse.comp
      contDiff_fst.contDiffOn (fun _ hx => hx)
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpAdjoint) :=
    S.contDiff_gaugeExpAdjoint.fderiv_right (by simp)
  let P (j : Fin 2) : OneFormVal 𝔤 × 𝔤 →L[ℝ] 𝔤 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).comp
      (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) 𝔤)
  have hOne (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : 𝔤 × (Fin 2 → 𝔤) => (fderiv ℝ S.gaugeExpAdjoint x.1 (x.2 j)).comp (P j)) := by
    have hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔤 × (Fin 2 → 𝔤) => x.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin 2 => 𝔤) j).comp contDiff_snd
    exact ((hD.comp contDiff_fst).clm_apply hP).clm_comp contDiff_const
  have hSum : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔤 × (Fin 2 → 𝔤) =>
      ∑ j, (fderiv ℝ S.gaugeExpAdjoint x.1 (x.2 j)).comp (P j)) := by
    simpa only [Fin.sum_univ_two] using (hOne 0).add (hOne 1)
  have hDiv : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔤 × (Fin 2 → 𝔤) =>
      (S.gaugeExpAdjoint x.1).comp (ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) 𝔤)) :=
    (S.contDiff_gaugeExpAdjoint.comp contDiff_fst).clm_comp contDiff_const
  exact (hInv.clm_comp (hSum.add hDiv).contDiffOn).neg

/-- The exact quadratic jet term and the coefficient linear in the background and its divergence
are Lipschitz on a common small chart ball. The displayed identities determine both coefficients
there because the logarithmic differential is invertible. -/
theorem exists_gaugeChart_forcingCoefficients :
    ∃ r > (0 : ℝ), ∃ Q : 𝔤 × (Fin 2 → 𝔤) → 𝔤,
      ∃ L : 𝔤 × (Fin 2 → 𝔤) → (OneFormVal 𝔤 × 𝔤) →L[ℝ] 𝔤,
      ∃ Cq Cl : ℝ≥0,
        LipschitzOnWith Cq Q (Metric.closedBall 0 r) ∧
        LipschitzOnWith Cl L (Metric.closedBall 0 r) ∧
        ∀ x ∈ Metric.closedBall (0 : 𝔤 × (Fin 2 → 𝔤)) r,
          (S.gaugeExpRightLogDifferential x.1).IsInvertible ∧
          S.gaugeExpRightLogDifferential x.1 (Q x) =
            (∑ j, fderiv ℝ S.gaugeExpRightLogDifferential x.1 (x.2 j) (x.2 j)) ∧
          ∀ B : OneFormVal 𝔤, ∀ d : 𝔤,
            S.gaugeExpRightLogDifferential x.1 (L x (B, d)) =
              -((∑ j, fderiv ℝ S.gaugeExpAdjoint x.1 (x.2 j) (B j)) + S.gaugeExpAdjoint x.1 d) := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp
    S.eventually_isInvertible_gaugeExpRightLogDifferential
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hDomain : Metric.closedBall (0 : 𝔤 × (Fin 2 → 𝔤)) r ⊆
      {x | (S.gaugeExpRightLogDifferential x.1).IsInvertible} := by
    intro x hx
    apply hBall
    have hNorm : ‖x.1‖ ≤ r := (norm_fst_le x).trans (by simpa only [Metric.mem_closedBall,
      dist_zero_right] using hx)
    simpa only [Metric.mem_ball, dist_zero_right] using hNorm.trans_lt (half_lt_self hε)
  have hConvex := convex_closedBall (0 : 𝔤 × (Fin 2 → 𝔤)) r
  have hCompact := isCompact_closedBall (0 : 𝔤 × (Fin 2 → 𝔤)) r
  obtain ⟨Cq, hq⟩ := (S.contDiffOn_chartQuadratic.mono hDomain).exists_lipschitzOnWith
    (by simp) hConvex hCompact
  obtain ⟨Cl, hl⟩ := (S.contDiffOn_chartLinear.mono hDomain).exists_lipschitzOnWith
    (by simp) hConvex hCompact
  refine ⟨r, hr, S.chartQuadratic, S.chartLinear, Cq, Cl, hq, hl, ?_⟩
  intro x hx
  have hi := hDomain hx
  have he (v : 𝔤) :
      S.gaugeExpRightLogDifferential x.1 ((S.gaugeExpRightLogDifferential x.1).inverse v) = v :=
    DFunLike.congr_fun hi.self_comp_inverse v
  refine ⟨hi, he _, ?_⟩
  intro B d
  simp only [chartLinear, neg_apply, map_neg, ContinuousLinearMap.comp_apply, add_apply,
    sum_apply, PiLp.proj_apply]
  rw [he]
  rfl

end YangMillsGlobal.YMHSetting


namespace YangMillsGlobal

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time weight strictly larger than the bound's exponent gives a continuous zero trace. -/
theorem exists_weightedPath_zeroExtension {a b T M : ℝ} (hab : a < b)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (U : ℝ → E) (hU : ContinuousOn U (Ioc 0 T))
    (hBound : ∀ t ∈ Ioc 0 T, t ^ a * ‖U t‖ ≤ M) :
    ∃ V : C(Icc (0 : ℝ) T, E), ‖V‖ ≤ M * T ^ (b - a) ∧
      (∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) → V t = (t : ℝ) ^ b • U t) ∧
      (∀ t : Icc (0 : ℝ) T, (t : ℝ) = 0 → V t = 0) := by
  let v (t : ℝ) : E := if 0 < t then t ^ b • U t else 0
  have hNorm (t : ℝ) (ht : t ∈ Icc 0 T) : ‖v t‖ ≤ M * t ^ (b - a) := by
    by_cases hpos : 0 < t
    · simp only [v, ite_eq_left hpos, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
      calc
        t ^ b * ‖U t‖ = t ^ (b - a) * (t ^ a * ‖U t‖) := by
          rw [← mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
        _ ≤ t ^ (b - a) * M :=
          mul_le_mul_of_nonneg_left (hBound t ⟨hpos, ht.2⟩) (Real.rpow_nonneg ht.1 _)
        _ = M * t ^ (b - a) := mul_comm _ _
    · simpa only [v, ite_eq_right hpos, norm_zero] using
        mul_nonneg hM (Real.rpow_nonneg ht.1 (b - a))
  have hv : ContinuousOn v (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with hzero | hpos
    · subst t
      have hz : v 0 = 0 := by simp [v]
      rw [ContinuousWithinAt, hz]
      apply squeeze_zero_norm'
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact hNorm s hs
      · have hp := (Real.continuousAt_rpow_const 0 (b - a)
          (Or.inr (sub_nonneg.mpr hab.le))).const_mul M
        simpa only [ContinuousWithinAt, Real.zero_rpow (sub_pos.mpr hab).ne',
          mul_zero] using hp.continuousWithinAt (s := Icc 0 T)
    · have hSame : Icc (0 : ℝ) T ∩ Ioi 0 = Ioc 0 T := by
        ext s
        exact ⟨fun hs => ⟨hs.2, hs.1.2⟩, fun hs => ⟨⟨hs.1.le, hs.2⟩, hs.1⟩⟩
      apply (continuousWithinAt_inter (Ioi_mem_nhds hpos)).mp
      rw [hSame]
      have hp := (Real.continuousAt_rpow_const t b (Or.inl hpos.ne')).continuousWithinAt
        (s := Ioc 0 T)
      exact (hp.smul (hU t ⟨hpos, ht.2⟩)).congr_of_mem
        (fun s hs => ite_eq_left hs.1) ⟨hpos, ht.2⟩
  let V : C(Icc (0 : ℝ) T, E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hv⟩
  refine ⟨V, (V.norm_le (mul_nonneg hM (Real.rpow_nonneg hT _))).2 ?_, ?_, ?_⟩
  · intro t
    exact (hNorm t t.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow t.2.1 t.2.2 (sub_nonneg.mpr hab.le)) hM)
  · exact fun _ ht => ite_eq_left ht
  · intro t ht
    change v t = 0
    simp [v, ht]

end YangMillsGlobal
