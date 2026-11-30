/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.MatrixAdjointOperator
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Curvature comparison on the admissible rough-background witness -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_curl_add_bracket_le_of_firstJet (S : YMHSetting n 𝔤 V)
    {A u : Torus2 → OneFormVal 𝔤} {x : Torus2} {M₀ M₁ : ℝ}
    (h₀ : ‖u x‖ ≤ M₀)
    (h₁ : ‖covariantGradientOneForm S.bracket A u x‖ ≤ M₁) :
    ‖covariantCurl S A u x + S.bracket (u x 0) (u x 1)‖ ≤
      2 * M₁ + ‖S.bracket.toContinuousBilinearMap‖ * M₀ ^ 2 := by
  let Du := covariantGradientOneForm S.bracket A u x
  have hDir (i j : Fin 2) : ‖covD S.bracket A i (fun y => u y j) x‖ ≤ M₁ :=
    (PiLp.norm_apply_le (Du j) i).trans ((PiLp.norm_apply_le Du j).trans h₁)
  have hCurl : ‖covariantCurl S A u x‖ ≤ 2 * M₁ := by
    rw [covariantCurl, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hDir 0 1) (hDir 1 0))
  let bracket := S.bracket.toContinuousBilinearMap
  have hComp (j : Fin 2) : ‖u x j‖ ≤ M₀ := (PiLp.norm_apply_le _ j).trans h₀
  have hBracket : ‖S.bracket (u x 0) (u x 1)‖ ≤ ‖bracket‖ * M₀ ^ 2 := calc
    _ ≤ ‖bracket (u x 0)‖ * ‖u x 1‖ := (bracket (u x 0)).le_opNorm _
    _ ≤ (‖bracket‖ * M₀) * M₀ := by
      exact mul_le_mul ((bracket.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hComp 0) (norm_nonneg bracket))) (hComp 1) (norm_nonneg _)
        (mul_nonneg (norm_nonneg bracket) ((norm_nonneg _).trans h₀))
    _ = _ := by rw [pow_two, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hCurl hBracket)

/-- Internal (#98; TeX L6515–6560). The (0,1) curvature component of a connection path. -/
@[expose] noncomputable def curvature01 (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (t : ℝ) : Torus2 → 𝔤 := fun x => curvature S (B t) x 0 1

/-- Internal (#98; TeX L6515–6560, used at L14820–14823 and L15277). On the same
admissible witness, the curvature of the rough background is close to the gauge-transformed
curvature of the smooth flow. -/
theorem sameWitnessCurvature_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
      ∃ c₀ D : ℝ, 0 < c₀ ∧ 0 < D ∧
        ∀ {T K : ℝ}, T ∈ Ioc 0 1 → 1 ≤ K →
        ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
          {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
        IsYMFlowOn S (Icc 0 T) Bs →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
        gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
          ENNReal.ofReal c₀ →
        RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
        ∀ t ∈ Ioc 0 T,
          eLpNorm (fun x => curvature01 S B t x -
              S.matrixAdjointOperator (g t x) (curvature01 S Bs t x)) ⊤ volume ≤
            ENNReal.ofReal (D * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  intro κ hκ hκ' C hC
  let c₀ := (1 / 2 : ℝ) / (C + 1)
  let b := ‖S.bracket.toContinuousBilinearMap‖
  have hc₀ : 0 < c₀ := div_pos (by norm_num) (by positivity)
  have hc : c₀ * (C + 1) = 1 / 2 := div_mul_cancel₀ _ (by positivity)
  have hc₁ : c₀ ≤ 1 / 2 := by nlinarith [mul_nonneg hc₀.le hC]
  have hcC : C * c₀ ≤ 1 := by nlinarith
  refine ⟨c₀, 2 * (2 + b), hc₀, by dsimp [b]; positivity, ?_⟩
  intro T K hT hK Bs B U L u₀ g g₀ hBs hNorm hSmall hWitness t ht
  obtain ⟨_, _, _, _, _, ⟨A₀s, A₀, _, _, hFlow⟩, hU, hGauge, hL, hRem, _, _⟩ := hWitness
  have hK₀ := zero_le_one.trans hK
  have ht₀ := ht.1
  let M := (gronwallPertLoss S C₀ T Bs 2).toReal
  have hFinite := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT.1 hBs
  have hM : 1 ≤ M := by
    have hOne := (one_le_gronwallFactor hC₀ (fun s => curvature S (Bs s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T Bs 2)
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hFinite hOne
  have hSmallT : M * (T ^ ((1 - κ) / 2) * K) ≤ c₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hc₀.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hFinite]
    exact hSmall
  have hSmallt : M * (t ^ ((1 - κ) / 2) * K) ≤ c₀ := calc
    _ ≤ M * (T ^ ((1 - κ) / 2) * K) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) hK₀)
        (zero_le_one.trans hM)
    _ ≤ _ := hSmallT
  have hScaled : t ^ ((1 - κ) / 2) * (2 * K) ≤ 1 := by
    have htK : t ^ ((1 - κ) / 2) * K ≤ c₀ :=
      (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg ht.1.le _) hK₀) hM).trans hSmallt
    calc
      _ = 2 * (t ^ ((1 - κ) / 2) * K) := by ring
      _ ≤ 1 := by linarith
  have hRemReal : C * K ^ 2 * t ^ ((1 - κ) / 2) * M ≤ K := calc
    _ = (C * (M * (t ^ ((1 - κ) / 2) * K))) * K := by ring
    _ ≤ (C * c₀) * K := by gcongr
    _ ≤ K := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcC hK₀
  have hRemNorm : covariantHeatJetOrderTwoNormOf S (-κ) t Bs (U - L) ≤ ENNReal.ofReal K := by
    refine (hRem t ht).trans ?_
    rw [← ENNReal.ofReal_toReal hFinite, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hRemReal
  have hu₀ : u₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨W, hW, hW₀, _⟩ := hL.2.1
    exact hW₀ ▸ hW.1 0 ⟨le_rfl, hT.1.le⟩
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv S hκ hκ' hT.1 hT.2
    hBs hu₀ hL] at hNorm
  have hLJets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S
    hκ.le hT.2 hK₀ hNorm t ht
  have hRemJets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S
    hκ.le (ht.2.trans hT.2) hK₀ hRemNorm t ⟨ht.1, le_rfl⟩
  have hUs : ContDiff ℝ 1 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice hU ht).of_le (by simp)
  have hLs : ContDiff ℝ 1 (L t ∘ torusProj) :=
    (contDiff_torusLift_slice hL.1.1 ht).of_le (by simp)
  have hAdmissible := hGauge t ht
  have hg : IsSmoothGauge S (g t) := by
    simpa only [inv_inv] using S.isSmoothGauge_inv hAdmissible.1
  have hAction : Bs t + U t = S.matrixGaugeActionConn (g t)⁻¹ (B t) := by
    funext x
    exact PiLp.ext fun j => S.ι_injective ((hAdmissible.2 x j).trans
      ((S.isSmoothGaugeActionConn_matrixGaugeActionConn _ hAdmissible.1 (B t)).2 x j).symm)
  have hB : B t = S.matrixGaugeActionConn (g t) (Bs t + U t) := by
    rw [hAction]
    simpa only [inv_inv] using (S.matrixGaugeActionConn_inv hAdmissible.1 (B t)).symm
  have hBss : ContDiff ℝ 1 (Bs t ∘ torusProj) :=
    (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
  have hSum : ContDiff ℝ 1 ((Bs t + U t) ∘ torusProj) := hBss.add hUs
  have hBcont : Continuous (curvature01 S B t) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0)
        ((contDiff_torusLift_slice hFlow.2.1.1 ht).of_le (by simp)) 0 1).continuous
  have hBscont : Continuous (curvature01 S Bs t) :=
    continuous_of_continuous_comp_torusProj (contDiff_curvature S (m := 0) hBss 0 1).continuous
  have hAdcont := continuous_of_continuous_comp_torusProj
    (S.differentiable_matrixAdjointOperator_comp (g t) hg).continuous
  have hDiffcont : Continuous (fun x => curvature01 S B t x -
      S.matrixAdjointOperator (g t x) (curvature01 S Bs t x)) :=
    hBcont.sub (hAdcont.clm_apply hBscont)
  rw [eLpNorm_exponent_top hDiffcont.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  refine ae_of_all _ fun x => ?_
  have hWeight {value linear remainder e : ℝ} (hTri : value ≤ remainder + linear)
      (hd : t ^ e * linear ≤ K) (hr : t ^ e * remainder ≤ K) :
      value ≤ (2 * K) * t ^ (-e) := by
    rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _), mul_comm]
    calc
      _ ≤ t ^ e * (remainder + linear) :=
        mul_le_mul_of_nonneg_left hTri (Real.rpow_nonneg ht.1.le _)
      _ ≤ 2 * K := by rw [mul_add, two_mul]; exact add_le_add hr hd
  have hValue : ‖U t x‖ ≤ (2 * K) * t ^ (-(κ / 2)) :=
    hWeight (norm_le_norm_sub_add (U t x) (L t x)) (hLJets x).1 (hRemJets x).1
  have hGrad : ‖covariantGradientOneForm S.bracket (Bs t) (U t) x‖ ≤
      (2 * K) * t ^ (-((1 + κ) / 2)) := by
    have hDiff := (hRemJets x).2.1
    change t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (Bs t)
      (fun y => U t y - L t y) x‖ ≤ K at hDiff
    rw [covariantGradientOneForm_sub_of_contDiff _ _ hUs hLs] at hDiff
    exact hWeight (norm_le_norm_sub_add _ _) (hLJets x).2.1 hDiff
  have hComp {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => f (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hf.differentiable (by simp))
  have hQuadratic : ((2 * K) * t ^ (-(κ / 2))) ^ 2 ≤ (2 * K) * t ^ (-((1 + κ) / 2)) := by
    have hPow : t ^ (-(κ / 2)) * t ^ (-(κ / 2)) =
        t ^ ((1 - κ) / 2) * t ^ (-((1 + κ) / 2)) := by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      congr 1
      ring
    calc
      _ = (2 * K) ^ 2 * (t ^ (-(κ / 2)) * t ^ (-(κ / 2))) := by ring
      _ = (t ^ ((1 - κ) / 2) * (2 * K)) * ((2 * K) * t ^ (-((1 + κ) / 2))) := by
        rw [hPow]
        ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hScaled (by positivity)
  calc
    _ = ‖covariantCurl S (Bs t) (U t) x + S.bracket (U t x 0) (U t x 1)‖ := by
      rw [curvature01, curvature01, hB, S.curvature_matrixGaugeActionConn _ hg _
        (hSum.differentiable (by simp)), ← map_sub, S.norm_matrixAdjointOperator_apply,
        curvature_zero_one_add_covariantCurl S (hComp hBss) (hComp hUs), add_assoc,
        add_sub_cancel_left]
    _ ≤ 2 * ((2 * K) * t ^ (-((1 + κ) / 2))) + b * ((2 * K) * t ^ (-(κ / 2))) ^ 2 :=
      norm_curl_add_bracket_le_of_firstJet S hValue hGrad
    _ ≤ (2 + b) * ((2 * K) * t ^ (-((1 + κ) / 2))) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hQuadratic
        (norm_nonneg S.bracket.toContinuousBilinearMap))
    _ ≤ (2 * (2 + b)) * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1) := by
      rw [show -((1 + κ) / 2) = -(κ / 2) + -(1 / 2 : ℝ) by ring, Real.rpow_add ht.1]
      calc
        _ = (2 * (2 + b)) * K * t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by
          dsimp [b]
          positivity)

end YangMillsGlobal

end
