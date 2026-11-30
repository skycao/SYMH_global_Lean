/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianWeighted
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantHessian
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundTerminalHessianEnergy

/-! # Order-two early plus late split of the actual rough-background remainder -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace YangMillsGlobal

section LateHessianForceGraph

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The midpoint late Hessian window bound for the actual rough-background force
graph: the window force is the restriction of `JG` to `[b/2, b]`, the gradient
majorant is the actual first force norm, and the force terms are the actual
`N₂` integrals. -/
theorem exists_midpoint_lateCovariantHessian_weighted_le_of_forceGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T₀ T b : ℝ}, T ≤ T₀ → 0 < b →
      b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
      ContinuousOn (fun r => ⨆ z : Torus2,
        ‖curvatureHeatPotential S S.bracket (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T₀ B q →
      ∀ {m₀ m₁ m₂ : ℝ → ℝ} {W₁ W₂ : ℝ},
        ContinuousOn m₀ (Icc (b / 2) b) → ContinuousOn m₁ (Icc (b / 2) b) →
        ContinuousOn m₂ (Icc (b / 2) b) →
        (∀ s ∈ Icc (b / 2) b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d : Fin 2),
          ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d e : Fin 2),
          ‖covD S.bracket (B s) e (covD S.bracket (B s) d
            (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s) →
        (∫ s in (b / 2)..b, Real.sqrt s * m₁ s) ≤ W₁ →
        (∫ s in (b / 2)..b, s * m₂ s) ≤ W₂ →
      ∀ {u G : ℝ → C(Torus2, OneFormVal 𝔤)}
        (JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤))),
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) →
        (∀ s ∈ Ioc 0 T, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) →
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) →
        IntervalIntegrable (backgroundDeturckForceSpatialNorm S B (fun r => u r) 0) volume 0 b →
        (∀ v ∈ Icc 0 b, IntervalIntegrable (fun s => (v - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) volume 0 v) →
        BddAbove (range fun v : Icc (0 : ℝ) b => ∫ s in 0..(v : ℝ),
          ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
            backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) →
        IntervalIntegrable (fun s =>
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) volume 0 b →
        IntervalIntegrable (fun s => (b - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s) volume 0 b →
        ∃ J : torusC1Submodule (OneFormVal 𝔤),
        ∃ Q : C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤))),
          (∀ x, J.1.1 x = ∫ s in (b / 2)..b, ∫ y, q s y b x (G s y)) ∧
          (∀ x, Q x = covariantHessianOneForm S.bracket (B b) J.1.1 x) ∧
          ∀ x, b * ‖Q x‖ ≤
            Real.exp (∫ s in (b / 2)..b, 96 * ‖S.bracket.toContinuousBilinearMap‖ * m₀ s) *
              (768 * ‖S.bracket.toContinuousBilinearMap‖ *
                  ((Real.exp (∫ r in 0..b, ⨆ z : Torus2,
                        ‖curvatureHeatPotential S S.bracket (B r) z‖) +
                      C * curvatureHeatGradientFactor S S.bracket B 0 b) *
                    (W₁ + W₂) *
                    ((∫ s in 0..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s) +
                      ⨆ v : Icc (0 : ℝ) b, ∫ s in 0..(v : ℝ),
                        ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
                          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s)) +
                8 * Real.sqrt (∫ s in 0..b,
                  backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) +
                16 * (∫ s in 0..b, (b - s) ^ (-(1 / 2 : ℝ)) *
                  backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s)) := by
  obtain ⟨C, hC, hW⟩ := exists_midpoint_lateCovariantHessian_weighted_le
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S T₀ T b hTT₀ hb hbT hb₁ B hB hPc hFc q hq m₀ m₁ m₂ W₁ W₂ hm₀ hm₁ hm₂
    hF₀ hF₁ hF₂ hW₁ hW₂ u G JG hJG hGval hM hF0I hV₀ hBdd hW1I hV₁
  have hab : b / 2 < b := half_lt_self hb
  have hb2 : 0 < b / 2 := half_pos hb
  have hsub : Icc (b / 2) b ⊆ Ioc 0 T := fun s hs => ⟨hb2.trans_le hs.1, hs.2.trans hbT⟩
  -- the restriction of the actual force graph to the late window
  let G' : C(Icc (b / 2) b, torusC1Submodule (OneFormVal 𝔤)) :=
    JG.comp ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have hGe (s : ℝ) (hs : s ∈ Icc (b / 2) b) :
      IccExtend hab.le (fun r : Icc (b / 2) b => (G' r).1.1) s = G s :=
    (IccExtend_of_mem hab.le _ hs).trans (hJG ⟨s, hsub hs⟩)
  have hFnn (j : Fin 2) (s : ℝ) :
      0 ≤ backgroundDeturckForceSpatialNorm S B (fun r => u r) j s := by
    unfold backgroundDeturckForceSpatialNorm
    split <;> exact Real.iSup_nonneg fun _ => norm_nonneg _
  have hG0 (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖G s‖ = backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    unfold backgroundDeturckForceSpatialNorm
    rw [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    exact iSup_congr fun x => congrArg norm (hGval s hs x)
  have hFc' (j : Fin 2) : ContinuousOn
      (backgroundDeturckForceSpatialNorm S B (fun r => u r) j) (Icc (b / 2) b) :=
    (continuousOn_iff_continuous_domRestrict.2 (hM j)).mono hsub
  -- rpow time weights against square-root weights
  have hW0 (s : ℝ) : backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s =
      Real.sqrt s * backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s := by
    rw [backgroundDeturckForceTimeWeight, Real.sqrt_eq_rpow]
    norm_num
  have hW1 (s : ℝ) : backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s =
      s * backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s := by
    rw [backgroundDeturckForceTimeWeight]
    norm_num
  have hTerm (s : ℝ) (hs : s ≤ b) : (b - s) ^ (-(1 / 2 : ℝ)) *
      backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s =
        s * (backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s / Real.sqrt (b - s)) := by
    rw [hW1, Real.rpow_neg (sub_nonneg.2 hs), ← Real.sqrt_eq_rpow]
    ring
  -- the force gradient through the flux norm identities
  have hNormEq (s : Icc (b / 2) b) (y : Torus2) :
      ‖covariantGradientOneForm S.bracket (B s) (G' s).1.1 y‖ =
        ‖backgroundDeturckForceGradient S (B s) (u s) y‖ := by
    have hfun : ((G' s).1.1 : Torus2 → OneFormVal 𝔤) = backgroundDeturckForce S (B s) (u s) :=
      funext fun z => (congrArg (fun f : C(Torus2, OneFormVal 𝔤) => f z)
        (hJG ⟨s, hsub s.2⟩)).trans (hGval s (hsub s.2) z)
    rw [hfun]
    exact (norm_covariantHessianForceFlux_eq S.bracket (B s) _ 0 y).symm.trans
      (norm_covariantHessianForceFlux_background_eq S (B s) (u s) 0 y)
  have hG₁ (s : Icc (b / 2) b) (y : Torus2) :
      ‖covariantGradientOneForm S.bracket (B s) (G' s).1.1 y‖ ≤
        backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s := by
    have hBs : Continuous (B s) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (m := 1) (f := B) (hB.1.of_le (by simp))
        ⟨hb2.le.trans s.2.1, s.2.2.trans (hbT.trans hTT₀)⟩).continuous
    have hc := continuous_covariantGradientOneForm_of_lift S.bracket hBs
      (contDiff_torusC1Value (G' s))
    calc _ ≤ ⨆ x, ‖covariantGradientOneForm S.bracket (B s) (G' s).1.1 x‖ :=
          le_ciSup (isCompact_range hc.norm).bddAbove y
      _ = _ := by
        unfold backgroundDeturckForceSpatialNorm
        rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
        exact iSup_congr (hNormEq s)
  -- the actual N₂ integrals
  have hEqN₀ : (∫ s in (b / 2)..b,
      ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G' r).1.1) s‖) =
        ∫ s in (b / 2)..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hab.le] at hs
      exact (congrArg norm (hGe s hs)).trans (hG0 s (hsub hs))
  have hN₀ : (∫ s in (b / 2)..b,
      ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G' r).1.1) s‖) ≤
        ∫ s in 0..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s := by
    rw [hEqN₀]
    exact intervalIntegral.integral_mono_interval hb2.le hab.le le_rfl
      (Eventually.of_forall (hFnn 0)) hF0I
  have hN₁ : ∀ t ∈ Ioc (b / 2) b, Real.sqrt (b / 2) * (∫ s in (b / 2)..t,
      ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G' r).1.1) s‖ / Real.sqrt (t - s)) ≤
        ⨆ v : Icc (0 : ℝ) b, ∫ s in 0..(v : ℝ), ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s := by
    intro t ht
    have ht0 : t ∈ Icc 0 b := ⟨hb2.le.trans ht.1.le, ht.2⟩
    have hmem (s : ℝ) (hs : s ∈ uIcc (b / 2) t) : s ∈ Icc (b / 2) b := by
      rw [uIcc_of_le ht.1.le] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    have hφI := hV₀ t ht0
    have hψI : IntervalIntegrable (fun s =>
        backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s / Real.sqrt (t - s))
        volume (b / 2) t := by
      have h := (intervalIntegrable_invSqrt_window ht.1.le).continuousOn_mul
        ((hFc' 0).mono hmem)
      simpa only [div_eq_mul_inv] using h
    have hWnn (s : ℝ) (hs : 0 ≤ s) :
        0 ≤ backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s := by
      rw [hW0]
      exact mul_nonneg (Real.sqrt_nonneg _) (hFnn 0 s)
    have hEqN₁ : (∫ s in (b / 2)..t,
        ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G' r).1.1) s‖ / Real.sqrt (t - s)) =
          ∫ s in (b / 2)..t,
            backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s / Real.sqrt (t - s) :=
      intervalIntegral.integral_congr fun s hs =>
        congrArg (· / Real.sqrt (t - s))
          ((congrArg norm (hGe s (hmem s hs))).trans (hG0 s (hsub (hmem s hs))))
    rw [hEqN₁, ← intervalIntegral.integral_const_mul]
    calc _ ≤ ∫ s in (b / 2)..t, (t - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (hψI.const_mul _)
            (hφI.mono_set ?_) fun s hs => ?_
          · rw [uIcc_of_le ht.1.le, uIcc_of_le ht0.1]
            exact Icc_subset_Icc_left hb2.le
          · rw [hW0, Real.rpow_neg (sub_nonneg.2 hs.2.le), ← Real.sqrt_eq_rpow]
            calc Real.sqrt (b / 2) * (backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s /
                  Real.sqrt (t - s)) ≤
                Real.sqrt s * (backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s /
                  Real.sqrt (t - s)) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs.1.le)
                  (div_nonneg (hFnn 0 s) (Real.sqrt_nonneg _))
              _ = _ := by ring
      _ ≤ ∫ s in 0..t, (t - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s :=
          intervalIntegral.integral_mono_interval hb2.le ht.1.le le_rfl
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs =>
              mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 hs.2) _) (hWnn s hs.1.le))) hφI
      _ ≤ _ := le_ciSup hBdd (⟨t, ht0⟩ : Icc (0 : ℝ) b)
  have hgw : IntervalIntegrable (fun s =>
      (s * backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s) ^ 2) volume 0 b := by
    simpa only [hW1] using hW1I
  have hgL : IntervalIntegrable (fun s =>
      s * (backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s / Real.sqrt (b - s)))
      volume 0 b :=
    hV₁.congr fun s hs => by
      rw [uIoc_of_le hb.le] at hs
      exact hTerm s hs.2
  obtain ⟨J, Q, hJ, hQ, hQb⟩ := hW S S.bracket S.bracket_act S.inner_bracket_left hb
    (hbT.trans hTT₀) hb₁ hB hPc hFc hq hm₀ hm₁ hm₂ hF₀ hF₁ hF₂ hW₁ hW₂ G' (hFc' 1)
    (fun s _ => hFnn 1 s) hgw hgL hG₁ hN₀ hN₁
  have hL2 : (∫ s in 0..b,
      (s * backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s) ^ 2) =
        ∫ s in 0..b, backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2 := by
    simp only [hW1]
  have hTI : (∫ s in 0..b,
      s * (backgroundDeturckForceSpatialNorm S B (fun r => u r) 1 s / Real.sqrt (b - s))) =
        ∫ s in 0..b, (b - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hb.le] at hs
      exact (hTerm s hs.2).symm
  refine ⟨J, Q, fun x => ?_, hQ, fun x => ?_⟩
  · rw [hJ x]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    exact congrArg (fun F : C(Torus2, OneFormVal 𝔤) => ∫ y, q s y b x (F y))
      (hGe s ⟨hs.1.le, hs.2.le⟩)
  · have h := hQb x
    rw [hL2, hTI] at h
    exact h

end LateHessianForceGraph

section Subtraction

open Proofs

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  in
/-- Hessian subtraction needing only C¹ values and C¹ covariant-gradient
components, in place of spatial C² of both fields. -/
theorem covariantHessianOneForm_sub_of_gradient_contDiff [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (huD : ∀ i j : Fin 2,
      ContDiff ℝ 1 ((fun y => covariantGradientOneForm act A u y i j) ∘ torusProj))
    (hvD : ∀ i j : Fin 2,
      ContDiff ℝ 1 ((fun y => covariantGradientOneForm act A v y i j) ∘ torusProj))
    (x : Torus2) :
    covariantHessianOneForm act A (fun y => u y - v y) x =
      covariantHessianOneForm act A u x - covariantHessianOneForm act A v x := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  let D (f : Torus2 → OneFormVal E) (y : Torus2) := covariantGradientOneForm act A f y i j
  have hD : D (fun y => u y - v y) = D u - D v := by
    funext y
    dsimp only [D]
    rw [covariantGradientOneForm_sub_of_contDiff act A hu hv]
    rfl
  change covD act A k (D (fun y => u y - v y)) x =
    covD act A k (D u) x - covD act A k (D v) x
  rw [hD]
  exact congrFun (covD_sub_of_contDiff act A (huD i j) (hvD i j) k) x

end Subtraction

section EarlyLateSplit

open Proofs

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Adjacent-interval identity: the early contribution is the full window
response minus the late window response, with the same kernel and force. -/
theorem earlyCovariantCurvatureDuhamel_eq_sub
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (G : ℝ → C(Torus2, OneFormVal E)) (hG : ContinuousOn G (Ioo 0 t))
    (hGI : IntervalIntegrable (fun s => ‖G s‖) volume 0 t)
    {w l : Torus2 → OneFormVal E}
    (hwK : ∀ x, w x = ∫ s in 0..t, ∫ y, q s y t x (G s y))
    (hlK : ∀ x, l x = ∫ s in (t / 2)..t, ∫ y, q s y t x (G s y)) :
    earlyCovariantCurvatureDuhamel q t G = fun y => w y - l y := by
  have hI (y : Torus2) : IntervalIntegrable (fun s => ∫ z, q s z t y (G s z)) volume 0 t :=
    intervalIntegrable_covariantCurvatureHeat_window_apply S act hSkew le_rfl ht htT hB hq
      G hG hGI y
  have hmid₀ : 0 ≤ t / 2 := by positivity
  have hmidt : t / 2 ≤ t := by linarith only [ht]
  have hsub₁ : uIcc (0 : ℝ) (t / 2) ⊆ uIcc (0 : ℝ) t := by
    rw [uIcc_of_le hmid₀, uIcc_of_le ht.le]
    exact Icc_subset_Icc_right hmidt
  have hsub₂ : uIcc (t / 2) t ⊆ uIcc (0 : ℝ) t := by
    rw [uIcc_of_le hmidt, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left hmid₀
  funext y
  rw [hwK y, hlK y]
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    ((hI y).mono_set hsub₁) ((hI y).mono_set hsub₂)
  change (∫ s in 0..(t / 2), ∫ z, q s z t y (G s z)) =
    (∫ s in 0..t, ∫ z, q s z t y (G s z)) - (∫ s in (t / 2)..t, ∫ z, q s z t y (G s z))
  rw [← hAdd, add_sub_cancel_right]

/-- The actual full response splits into early and late Hessians. The early derivative
regularity and the C² full response give the differentiable subtraction. -/
theorem covariantHessianOneForm_eq_early_add_late_of_gradient_contDiff
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (G : ℝ → C(Torus2, OneFormVal E)) (hG : ContinuousOn G (Ioo 0 t))
    (hGI : IntervalIntegrable (fun s => ‖G s‖) volume 0 t)
    {w : Torus2 → OneFormVal E} (hw : ContDiff ℝ 2 (w ∘ torusProj))
    (hwK : ∀ x, w x = ∫ s in 0..t, ∫ y, q s y t x (G s y))
    (he : ContDiff ℝ 1 (earlyCovariantCurvatureDuhamel q t G ∘ torusProj))
    (heD : ContDiff ℝ 1 (covariantGradientOneForm act (B t)
      (earlyCovariantCurvatureDuhamel q t G) ∘ torusProj))
    {l : Torus2 → OneFormVal E}
    (hlK : ∀ x, l x = ∫ s in (t / 2)..t, ∫ y, q s y t x (G s y)) (x : Torus2) :
    covariantHessianOneForm act (B t) w x =
      covariantHessianOneForm act (B t) (earlyCovariantCurvatureDuhamel q t G) x +
        covariantHessianOneForm act (B t) l x := by
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp)) ⟨ht.le, htT⟩
  have hwD (i j : Fin 2) : ContDiff ℝ 1
      ((fun y => covariantGradientOneForm act (B t) w y i j) ∘ torusProj) := by
    have hwi : ContDiff ℝ 2 ((fun y => w y i) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp hw
    exact contDiff_covD_comp_torusProj act hB₁ (by norm_num; exact hwi) j
  have heD' (i j : Fin 2) : ContDiff ℝ 1
      ((fun y => covariantGradientOneForm act (B t) (earlyCovariantCurvatureDuhamel q t G) y i j)
        ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp heD)
  have hEq := earlyCovariantCurvatureDuhamel_eq_sub S act hSkew ht htT hB hq G hG hGI hwK hlK
  have hl : l = fun y => w y - earlyCovariantCurvatureDuhamel q t G y := by
    funext y
    rw [hEq]
    exact (sub_sub_cancel (w y) (l y)).symm
  rw [hl, covariantHessianOneForm_sub_of_gradient_contDiff act (hw.of_le (by norm_num)) he hwD heD']
  abel

end EarlyLateSplit

section ActualSplit

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Order-two early plus late estimate for the actual rough-background
remainder `u b - v b`. Internal helper, not the source result. -/
theorem exists_roughRemainder_covariantHessian_early_late_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T₀ T b : ℝ},
      T ≤ T₀ → 0 < b → b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
      ContinuousOn (fun r => ⨆ z : Torus2,
        ‖curvatureHeatPotential S S.bracket (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T₀ B q →
      ∀ {m₀ m₁ m₂ : ℝ → ℝ} {W₁ W₂ : ℝ},
        ContinuousOn m₀ (Icc (b / 2) b) → ContinuousOn m₁ (Icc (b / 2) b) →
        ContinuousOn m₂ (Icc (b / 2) b) →
        (∀ s ∈ Icc (b / 2) b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d : Fin 2),
          ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d e : Fin 2),
          ‖covD S.bracket (B s) e (covD S.bracket (B s) d
            (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s) →
        (∫ s in (b / 2)..b, Real.sqrt s * m₁ s) ≤ W₁ →
        (∫ s in (b / 2)..b, s * m₂ s) ≤ W₂ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
        IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∀ {u G : ℝ → C(Torus2, OneFormVal 𝔤)}
        (JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤))),
        ContinuousOn G (Ioc 0 T) → IntervalIntegrable (fun s => ‖G s‖) volume 0 T →
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) →
        (∀ s ∈ Ioc 0 T, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) →
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) →
        (∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t ∘ torusProj)) →
        (∀ t ∈ Ioc 0 T, ∀ x, u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) →
        IntervalIntegrable (backgroundDeturckForceSpatialNorm S B (fun r => u r) 0) volume 0 b →
        (∀ v ∈ Icc 0 b, IntervalIntegrable (fun s => (v - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) volume 0 v) →
        BddAbove (range fun v : Icc (0 : ℝ) b => ∫ s in 0..(v : ℝ),
          ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
            backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) →
        IntervalIntegrable (fun s =>
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) volume 0 b →
        IntervalIntegrable (fun s => (b - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s) volume 0 b →
        ∃ J : torusC1Submodule (OneFormVal 𝔤),
          (∀ x, J.1.1 x = ∫ s in (b / 2)..b, ∫ y, q s y b x (G s y)) ∧
          (∀ x, u b x - v b x = earlyCovariantCurvatureDuhamel q b G x + J.1.1 x) ∧
          (∀ x, covariantHessianOneForm S.bracket (B b) (fun y => u b y - v b y) x =
            covariantHessianOneForm S.bracket (B b) (earlyCovariantCurvatureDuhamel q b G) x +
              covariantHessianOneForm S.bracket (B b) J.1.1 x) ∧
          ∀ x, b * ‖covariantHessianOneForm S.bracket (B b) (fun y => u b y - v b y) x‖ ≤
            C₁ * curvatureHeatHessianFactor S S.bracket B 0 b *
                (∫ s in 0..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s) +
              Real.exp (∫ s in (b / 2)..b, 96 * ‖S.bracket.toContinuousBilinearMap‖ * m₀ s) *
                (768 * ‖S.bracket.toContinuousBilinearMap‖ *
                    ((Real.exp (∫ r in 0..b, ⨆ z : Torus2,
                          ‖curvatureHeatPotential S S.bracket (B r) z‖) +
                        C₂ * curvatureHeatGradientFactor S S.bracket B 0 b) *
                      (W₁ + W₂) *
                      ((∫ s in 0..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s) +
                        ⨆ v : Icc (0 : ℝ) b, ∫ s in 0..(v : ℝ),
                          ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
                            backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s)) +
                  8 * Real.sqrt (∫ s in 0..b,
                    backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) +
                  16 * (∫ s in 0..b, (b - s) ^ (-(1 / 2 : ℝ)) *
                    backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s)) := by
  obtain ⟨C₁, hC₁, hE⟩ := exists_earlyCovariantCurvatureDuhamel_hessian_withRegularity
    (𝔤 := 𝔤) (E := 𝔤) (V := V) (n := n)
  obtain ⟨C₂, hC₂, hL⟩ := exists_midpoint_lateCovariantHessian_weighted_le_of_forceGraph
    (𝔤 := 𝔤) (V := V) (n := n)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro S κ T₀ T b hTT₀ hb hbT hb₁ B hB hPc hFc q hq m₀ m₁ m₂ W₁ W₂ hm₀ hm₁ hm₂
    hF₀ hF₁ hF₂ hW₁ hW₂ u₀ v hv u G JG hGc hGI hJG hGval hM hu₂ hR hF0I hV₀ hBdd hW1I hV₁
  have hbT₀ : b ≤ T₀ := hbT.trans hTT₀
  have hbI : b ∈ Ioc 0 T := ⟨hb, hbT⟩
  -- positive-time restriction of the actual force to the slab `(0, b]`
  have hGb : ContinuousOn G (Ioo 0 b) := hGc.mono fun s hs => ⟨hs.1, hs.2.le.trans hbT⟩
  have hGIb : IntervalIntegrable (fun s => ‖G s‖) volume 0 b :=
    hGI.mono_set (by
      rw [uIcc_of_le hb.le, uIcc_of_le (hb.le.trans hbT)]
      exact Icc_subset_Icc_right hbT)
  -- full remainder at the terminal time: C² from `u` and from the classical `v`
  have hw : ContDiff ℝ 2 ((fun y => u b y - v b y) ∘ torusProj) :=
    (hu₂ b hbI).sub ((contDiff_torusLift_slice hv.1.1 ⟨hb, hbT₀⟩).of_le
      (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
  have hwK : ∀ x, (fun y => u b y - v b y) x = ∫ s in 0..b, ∫ y, q s y b x (G s y) :=
    hR b hbI
  obtain ⟨J, Q, hJ, hQ, hQb⟩ := hL S hTT₀ hb hbT hb₁ hB hPc hFc hq hm₀ hm₁ hm₂
    hF₀ hF₁ hF₂ hW₁ hW₂ JG hJG hGval hM hF0I hV₀ hBdd hW1I hV₁
  have hEq := earlyCovariantCurvatureDuhamel_eq_sub S S.bracket S.inner_bracket_left hb hbT₀
    hB hq G hGb hGIb hwK hJ
  obtain ⟨hEarlyValue, hEarlyGradient, hEarlyBound⟩ :=
    hE S S.bracket S.bracket_act S.inner_bracket_left hB hq hb hbT₀ hb₁ G hGb hGIb
  have hSplit (x : Torus2) :=
    covariantHessianOneForm_eq_early_add_late_of_gradient_contDiff S S.bracket
      S.inner_bracket_left hb hbT₀ hB hq G hGb hGIb hw hwK hEarlyValue hEarlyGradient hJ x
  -- early bound, with the force L¹ norm rewritten as the actual N₀
  have hG0 (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖G s‖ = backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    unfold backgroundDeturckForceSpatialNorm
    rw [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    exact iSup_congr fun x => congrArg norm (hGval s hs x)
  have hN : (∫ s in 0..b, ‖G s‖) =
      ∫ s in 0..b, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
      rw [uIoc_of_le hb.le] at hs
      exact hG0 s ⟨hs.1, hs.2.trans hbT⟩)
  refine ⟨J, hJ, fun x => ?_, hSplit, fun x => ?_⟩
  · rw [hEq]
    exact (sub_add_cancel _ _).symm
  · have hEb : b * ‖covariantHessianOneForm S.bracket (B b)
        (earlyCovariantCurvatureDuhamel q b G) x‖ ≤
          C₁ * curvatureHeatHessianFactor S S.bracket B 0 b * ∫ s in 0..b, ‖G s‖ :=
      (hEarlyBound x).2.2
    rw [hN] at hEb
    have hS := hSplit x
    rw [← hQ x] at hS
    calc b * ‖covariantHessianOneForm S.bracket (B b) (fun y => u b y - v b y) x‖
        = b * ‖covariantHessianOneForm S.bracket (B b)
            (earlyCovariantCurvatureDuhamel q b G) x + Q x‖ := by rw [hS]
      _ ≤ b * ‖covariantHessianOneForm S.bracket (B b)
            (earlyCovariantCurvatureDuhamel q b G) x‖ + b * ‖Q x‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hb.le
      _ ≤ _ := add_le_add hEb (hQb x)

end ActualSplit

end YangMillsGlobal

end
