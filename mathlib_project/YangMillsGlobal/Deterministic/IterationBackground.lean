/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationParameters
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Heat.CurvatureNormFactorial
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughComparison

/-! # Background bounds for the deterministic iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#103; TeX L6294–6305, L7290–7298 and L7330–7332). The background
and linear connection estimates on every prefix of the admissible horizon. -/
structure IterationBackgroundBounds (S : YMHSetting n 𝔤 V) (κ C₀ a T KB : ℝ)
    (Bs B U L : ℝ → Torus2 → OneFormVal 𝔤) : Prop where
  background : ∃ B₀ : TestDual (OneFormVal 𝔤), IsDeterministicBackground S κ T B₀ B
  zeroth : ∀ t ∈ Ioc 0 T,
    curvNorm S B (fun s => curvature S (B s)) 0 t 0 ≤
      curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 0 + ENNReal.ofReal KB
  gronwall : ∀ t ∈ Ioc 0 T,
    gronwallFactor C₀ (fun s => curvature S (B s)) 0 t ≤
      ENNReal.ofReal KB * gronwallFactor C₀ (fun s => curvature S (Bs s)) 0 t
  second : ∀ t ∈ Ioc 0 T,
    1 + curvNorm S B (fun s => curvature S (B s)) 0 t 2 ≤
      ENNReal.ofReal (KB * t ^ (-a / 10))
  curvature_sup : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
    ‖curvature S (Bs t) x 0 1‖ + ‖curvature S (B t) x 0 1‖ ≤ KB * t ^ (-1 - a / 10)
  rough_jets : ∀ t ∈ Ioc 0 T, ∀ w : List (Fin 2), w.length ≤ 1 → ∀ x : Torus2,
    ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (U t) w x‖ +
        ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (L t) w x‖ ≤
      KB * t ^ (-2 * a - (κ + (w.length : ℝ)) / 2)

/-- Internal (#103; TeX L6296, L7290–7298 and L7330–7332). A positive power
on a prefix absorbs the loss on the full horizon. -/
private theorem iteration_prefix_power {t T p q : ℝ} (ht : t ∈ Ioc 0 T) (hT : T ≤ 1)
    (hp : 0 ≤ p) (hpq : q ≤ p) : t ^ p * T ^ (-q) ≤ 1 := by
  have hTpos := ht.1.trans_le ht.2
  calc
    _ ≤ T ^ p * T ^ (-q) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 hp) (by positivity)
    _ = T ^ (p - q) := by rw [← Real.rpow_add hTpos, sub_eq_add_neg]
    _ ≤ 1 := Real.rpow_le_one hTpos.le hT (sub_nonneg.mpr hpq)

/-- Internal (#103; TeX L6296 and L7330–7332). The packed gradient controls
each singleton word. -/
private theorem iteration_singleton_norm_le_gradient (S : YMHSetting n 𝔤 V)
    {B v : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ (⊤ : ℕ∞) (B ∘ torusProj))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    ‖covariantDerivativeWord (oneFormAct S.bracket) B v [i] x‖ ≤
      ‖covariantGradientOneForm S.bracket B v x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [covariantDerivativeWord_oneFormAct_apply S.bracket hB hv]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (covariantGradientOneForm S.bracket B v x j) i) 2

/-- Internal (#103; TeX L6292–6296 and L7330–7332). The linear propagation
and remainder bounds give the first two rough jets with the horizon fixed. -/
private theorem iteration_rough_jets (S : YMHSetting n 𝔤 V)
    {κ a T C₀ C : ℝ} (hκ : 0 < κ) (hκhalf : κ < 1 / 2) (ha : 0 < a)
    (hg : 0 < (1 - κ) / 2 - 3 * a) (hT : 0 < T) (hT₁ : T ≤ 1) (hC : 0 ≤ C)
    {Bs U L : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hL : IsCovHeatPropagationCurv S S.bracket κ T Bs u₀ L)
    (hLoss : gronwallPertLoss S C₀ T Bs 2 ≤ ENNReal.ofReal (T ^ (-a)))
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)))
    (hR : ∀ t ∈ Ioc 0 T, covariantHeatJetOrderTwoNormOf S (-κ) t Bs (U - L) ≤
      ENNReal.ofReal (C * (T ^ (-2 * a)) ^ 2 * t ^ ((1 - κ) / 2)) *
        gronwallPertLoss S C₀ T Bs 2) :
    ∀ t ∈ Ioc 0 T, ∀ w : List (Fin 2), w.length ≤ 1 → ∀ x : Torus2,
      ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (U t) w x‖ +
        ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (L t) w x‖ ≤
        (2 + C) * T ^ (-2 * a) * t ^ (-((κ + (w.length : ℝ)) / 2)) := by
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκhalf hT hT₁ hBs hu₀ hL] at hDatum
  let K := T ^ (-2 * a)
  have hK : 0 ≤ K := Real.rpow_nonneg hT.le _
  intro t ht w hw x
  have hCprefix : t ^ ((1 - κ) / 2) * T ^ (-(3 * a)) ≤ 1 :=
    iteration_prefix_power ht hT₁ (by linarith) (by linarith)
  have hRnorm : covariantHeatJetOrderTwoNormOf S (-κ) t Bs (U - L) ≤ ENNReal.ofReal (C * K) :=
    calc
      _ ≤ ENNReal.ofReal (C * K ^ 2 * t ^ ((1 - κ) / 2)) * ENNReal.ofReal (T ^ (-a)) :=
        (hR t ht).trans (mul_le_mul' le_rfl hLoss)
      _ ≤ ENNReal.ofReal (C * K) := by
        rw [← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg hC (sq_nonneg K)) (Real.rpow_nonneg ht.1.le _))]
        apply ENNReal.ofReal_le_ofReal
        have hPow : K * T ^ (-a) = T ^ (-(3 * a)) := by
          dsimp only [K]
          rw [← Real.rpow_add hT]
          congr 1
          ring
        calc
          _ = (C * K) * (t ^ ((1 - κ) / 2) * (K * T ^ (-a))) := by ring
          _ ≤ C * K := by rw [hPow]; exact mul_le_of_le_one_right (by positivity) hCprefix
  have hJlinear := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT₁ hK hDatum t ht x
  have hJerror := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le
    (ht.2.trans hT₁) (mul_nonneg hC hK) hRnorm t ⟨ht.1, le_rfl⟩ x
  let e := (κ + (w.length : ℝ)) / 2
  let D (v : ℝ → Torus2 → OneFormVal 𝔤) :=
    covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (v t) w x
  have hBsₜ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
  have hUₜ := contDiff_torusLift_slice hU ht
  have hLₜ := contDiff_torusLift_slice hL.1.1 ht
  have hWord {v : ℝ → Torus2 → OneFormVal 𝔤} {M : ℝ}
      (hv : ContDiff ℝ (⊤ : ℕ∞) (v t ∘ torusProj))
      (h₀ : t ^ (κ / 2) * ‖v t x‖ ≤ M)
      (h₁ : t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (Bs t) (v t) x‖ ≤ M) :
      t ^ e * ‖D v‖ ≤ M := by
    rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
    · simpa [D, e, covariantDerivativeWord] using h₀
    · have hle := iteration_singleton_norm_le_gradient S hBsₜ hv i x
      simpa [D, e, add_comm κ] using
        (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.1.le ((1 + κ) / 2))).trans h₁
    · simp at hw
  have hDiff : D (U - L) = D U - D L := by
    rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
    · rfl
    · exact congrFun (covD_sub_of_contDiff (oneFormAct S.bracket) (Bs t)
        (hUₜ.of_le (by simp)) (hLₜ.of_le (by simp)) i) x
    · simp at hw
  have hTri : ‖D U‖ ≤ ‖D (U - L)‖ + ‖D L‖ := by
    simpa only [hDiff, sub_add_cancel] using norm_add_le (D U - D L) (D L)
  have hMul := mul_le_mul_of_nonneg_left (add_le_add_right hTri ‖D L‖)
    (Real.rpow_nonneg ht.1.le e)
  have hWD := hWord (v := U - L) (hUₜ.sub hLₜ) hJerror.1 hJerror.2.1
  have hWL := hWord (v := L) hLₜ hJlinear.1 hJlinear.2.1
  change ‖D U‖ + ‖D L‖ ≤ (2 + C) * K * t ^ (-e)
  rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht.1 e),
    mul_comm (‖D U‖ + ‖D L‖)]
  simp only [mul_add] at hMul ⊢
  linarith only [hMul, hWD, hWL]

/-- Internal (#103; TeX L6294–6303 and L7290–7294). Curvature expands in
the reference gauge, with its quadratic error absorbed by the positive time power. -/
private theorem iteration_curvature_pointwise (S : YMHSetting n 𝔤 V)
    {κ a T C : ℝ} (ha : 0 < a) (hg : 0 < (1 - κ) / 2 - 3 * a)
    (hT : T ≤ 1) (hC : 0 ≤ C)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hB : IsYMFlowOn S (Ioc 0 T) B) {g : ℝ → Torus2 → S.G}
    (hGauge : ∀ t ∈ Ioc 0 T, IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hJets : ∀ t ∈ Ioc 0 T, ∀ w : List (Fin 2), w.length ≤ 1 → ∀ x : Torus2,
      ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (U t) w x‖ +
        ‖covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (L t) w x‖ ≤
        (2 + C) * T ^ (-2 * a) * t ^ (-((κ + (w.length : ℝ)) / 2))) :
    ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖curvature S (B t) x 0 1‖ ≤ ‖curvature S (Bs t) x 0 1‖ +
        (2 * (2 + C) + ‖S.bracket.toContinuousBilinearMap‖ * (2 + C) ^ 2) *
          T ^ (-2 * a) * t ^ (-((1 + κ) / 2)) := by
  intro t ht x
  let D := 2 + C
  let K := T ^ (-2 * a)
  let e := (1 + κ) / 2
  have hK : 0 ≤ K := Real.rpow_nonneg (ht.1.le.trans ht.2) _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hBsₜ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
  have hUₜ := contDiff_torusLift_slice hU ht
  have hDiff {v : Torus2 → OneFormVal 𝔤} (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj))
      (j : Fin 2) : Differentiable ℝ (fun y => v (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hv.differentiable (by simp))
  have h₀ : ‖U t x‖ ≤ D * K * t ^ (-(κ / 2)) :=
    (le_add_of_nonneg_right (norm_nonneg (L t x))).trans (by
      simpa [D, K, covariantDerivativeWord] using hJets t ht [] (by simp) x)
  have h₁ (i j : Fin 2) : ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ D * K * t ^ (-e) := by
    let W := covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (U t) [i] x
    have hW : ‖W‖ ≤ D * K * t ^ (-e) := (le_add_of_nonneg_right (norm_nonneg _)).trans (by
      simpa [W, D, K, e, add_comm κ] using hJets t ht [i] (by simp) x)
    have hComp := covariantDerivativeWord_oneFormAct_apply S.bracket hBsₜ hUₜ [i] x j
    exact (congrArg norm hComp).ge.trans ((PiLp.norm_apply_le W j).trans hW)
  have hSmall : t ^ ((1 - κ) / 2) * K ≤ 1 := by
    simpa only [K, ← neg_mul] using
      iteration_prefix_power (p := (1 - κ) / 2) (q := 2 * a) ht hT (by linarith) (by linarith)
  have hSquare : (D * K * t ^ (-(κ / 2))) ^ 2 ≤ D ^ 2 * K * t ^ (-e) := by
    have hPow : (t ^ (-(κ / 2))) ^ 2 = t ^ ((1 - κ) / 2) * t ^ (-e) := by
      rw [← Real.rpow_mul_natCast ht.1.le, ← Real.rpow_add ht.1]
      congr 1
      dsimp only [e]
      push_cast
      ring
    calc
      _ = (t ^ ((1 - κ) / 2) * K) * (D ^ 2 * K * t ^ (-e)) := by
        rw [mul_pow, hPow]
        ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (sq_nonneg D) hK) (Real.rpow_nonneg ht.1.le _)) hSmall
  have hEq : Bs t + U t = S.matrixGaugeActionConn (g t)⁻¹ (B t) := by
    funext y
    refine PiLp.ext fun j => S.ι_injective ?_
    exact ((hGauge t ht).2 y j).trans
      ((S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hGauge t ht).1 _).2 y j).symm
  have hInv : twoFormNorm (curvature S (Bs t + U t) x) = ‖curvature S (B t) x 0 1‖ := by
    rw [hEq, S.twoFormNorm_curvature_matrixGaugeActionConn _ (hGauge t ht).1
      ((contDiff_torusLift_slice hB.1 ht).differentiable (by simp)) x,
      twoFormNorm_curvature_eq_norm]
  calc
    _ = twoFormNorm (curvature S (Bs t + U t) x) := hInv.symm
    _ ≤ twoFormNorm (curvature S (Bs t) x) + 2 * (D * K * t ^ (-e)) +
        ‖S.bracket.toContinuousBilinearMap‖ * (D * K * t ^ (-(κ / 2))) ^ 2 :=
      twoFormNorm_curvature_add_le S (hDiff hBsₜ) (hDiff hUₜ) h₀ h₁
    _ ≤ twoFormNorm (curvature S (Bs t) x) + 2 * (D * K * t ^ (-e)) +
        ‖S.bracket.toContinuousBilinearMap‖ * (D ^ 2 * K * t ^ (-e)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hSquare (norm_nonneg S.bracket.toContinuousBilinearMap))
    _ = _ := by rw [twoFormNorm_curvature_eq_norm]; dsimp [D, K, e]; ring

/-- Internal (#103; TeX L6303 and L7290–7294). Integrate the pointwise
curvature error to control the exponent in the Gronwall comparison. -/
private theorem iteration_curvature_l1_comparison (S : YMHSetting n 𝔤 V)
    {κ t A : ℝ} (hκ : κ < 1 / 2) (ht : 0 < t) (hA : 0 ≤ A)
    {Bs B : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 t) Bs)
    (hF : ∀ s ∈ Ioc 0 t, ∀ x : Torus2, ‖curvature S (B s) x 0 1‖ ≤
      ‖curvature S (Bs s) x 0 1‖ + A * s ^ (-((1 + κ) / 2))) :
    twoFormL1LinfNorm (fun s => curvature S (B s)) 0 t ≤
      twoFormL1LinfNorm (fun s => curvature S (Bs s)) 0 t +
        ENNReal.ofReal (4 * A * t ^ ((1 - κ) / 2)) := by
  let β := -((1 + κ) / 2)
  let X (s : ℝ) := ⨆ x : Torus2, ENNReal.ofReal ‖curvature S (Bs s) x 0 1‖
  have hFc : Continuous (fun q : Icc (0 : ℝ) t × Torus2 => curvature S (Bs q.1) q.2 0 1) :=
    continuous_torusLift_slab (f := fun s x => curvature S (Bs s) x 0 1)
      (contDiffOn_curvature_torusLift S ht (m := (⊤ : ℕ∞))
        (B := Bs) (by simpa using hBs.1) 0 1).continuousOn
  have hW (x : Torus2) : ContinuousOn (fun s => twoFormNorm
      (twoFormDerivativeWord S Bs (fun s => curvature S (Bs s)) [] s x)) (Icc 0 t) := by
    simp only [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hFc.comp (continuous_id.prodMk continuous_const)).norm
  have hX : AEMeasurable X (volume.restrict (Ioc 0 t)) := by
    simpa only [X, weightedTwoFormSup, twoFormNorm_twoFormDerivativeWord_curvature,
      covariantDerivativeWord, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      (aemeasurable_weightedTwoFormSup_of_continuousOn (c := 0) (s₀ := 0) hW).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  let E (s : ℝ) := ENNReal.ofReal (A * s ^ β)
  have herr : (∫⁻ s in Ioc 0 t, E s) ≤ ENNReal.ofReal (4 * A * t ^ ((1 - κ) / 2)) := by
    have hβ : -1 < β := by dsimp [β]; linarith
    have hint : IntegrableOn (fun s : ℝ => s ^ β) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hβ)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] fun s : ℝ => s ^ β :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => Real.rpow_nonneg hs.1.le _
    simp only [E, ENNReal.ofReal_mul hA]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith : (0 : ℝ) < β + 1).ne', sub_zero,
      ← ENNReal.ofReal_mul hA, show β + 1 = (1 - κ) / 2 by dsimp [β]; ring]
    have hd : 0 < (1 - κ) / 2 := by linarith
    have hInv : 1 / ((1 - κ) / 2) ≤ 4 := (div_le_iff₀ hd).mpr (by linarith)
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ = (A * t ^ ((1 - κ) / 2)) * (1 / ((1 - κ) / 2)) := by ring
      _ ≤ (A * t ^ ((1 - κ) / 2)) * 4 := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
  simp only [twoFormNorm_curvature_eq_norm]
  calc
    _ ≤ ∫⁻ s in Ioc 0 t, X s + E s := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => iSup_le fun x => ?_
      exact (ENNReal.ofReal_le_ofReal (hF s hs x)).trans
        (ENNReal.ofReal_add_le.trans
          (add_le_add (le_iSup (fun y => ENNReal.ofReal ‖curvature S (Bs s) y 0 1‖) x) le_rfl))
    _ ≤ _ := by rw [lintegral_add_left' hX]; exact add_le_add le_rfl herr

/-- Internal (#103; TeX L6298–6305 and L6714–6717). Full support identifies
the essential supremum of a continuous spatial field with its supremum. -/
private theorem iteration_eLpNorm_top_eq {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) : eLpNorm f ⊤ volume = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (f := f)
    (Eventually.of_forall fun x => le_iSup (fun y => ‖f y‖ₑ) x)) ?_
  have hClosed : IsClosed {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)]
      univ := (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hx =>
        propext (iff_true_intro hx)
  refine iSup_le fun x => ?_
  change x ∈ {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume}
  rw [hClosed.ae_eq_univ_iff_eq.mp hAE]
  trivial

/-- Internal (#103; TeX L6298–6305 and L6704–6723). The initial-class time
weight cancels the singular factors in the spatial comparisons. -/
private theorem iteration_initial_weight {t κ p c d J : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d) (hJ : 0 ≤ J) :
    t ^ (p + κ / 2) * (c + J * t ^ (-(κ / 2)) * (t ^ (-p) + d)) ≤ c + J * (1 + d) := by
  have hcancel : t ^ (p + κ / 2) * t ^ (-(κ / 2)) = t ^ p := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hcancel' : t ^ p * t ^ (-p) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc
    _ = t ^ (p + κ / 2) * c + J * (1 + t ^ p * d) := by
      rw [mul_add, show t ^ (p + κ / 2) * (J * t ^ (-(κ / 2)) * (t ^ (-p) + d)) =
        J * ((t ^ (p + κ / 2) * t ^ (-(κ / 2))) * (t ^ (-p) + d)) by ring,
        hcancel, mul_add (t ^ p), hcancel']
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hc (Real.rpow_le_one ht.le ht₁ (by positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_of_le_one_left hd (Real.rpow_le_one ht.le ht₁ hp))) hJ)

/-- Internal (#103; TeX L6294–6305 and L6704–6723). The witness supplies the
trace and its timewise comparison yields the two §5 background weights. -/
private theorem iteration_background_of_witness (S : YMHSetting n 𝔤 V)
    {κ T C₀ K C : ℝ} (hκ : 0 ≤ κ) (hT : T ∈ Ioc 0 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    {u₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀) :
    ∃ B₀ : TestDual (OneFormVal 𝔤), IsDeterministicBackground S κ T B₀ B := by
  obtain ⟨_, _, _, _, _, ⟨_, B₀, _, _, hFlow⟩, _, _, _, _, hBounds, _⟩ := hW
  obtain ⟨M, N, hM, hN, hReference⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT.1 hBs
  let J := C * K
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 0 1‖ ≤ M + J * 2 ∧
      ∀ i : Fin 2, t ^ (1 + κ / 2) *
        ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ 2 * N + J * (1 + M) := by
    let F (A : Torus2 → OneFormVal 𝔤) (y : Torus2) := curvature S A y 0 1
    let D (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) := covD S.bracket A i (F A)
    have hCont {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
        Continuous (F A) ∧ ∀ i, Continuous (D A i) := by
      have hF : ContDiff ℝ (⊤ : ℕ∞) (F A ∘ torusProj) :=
        contDiff_curvature S (by simpa only [ENat.coe_top_add_one] using hA) 0 1
      refine ⟨continuous_of_continuous_comp_torusProj hF.continuous, fun i => ?_⟩
      exact continuous_of_continuous_comp_torusProj
        (contDiff_covD_comp_torusProj S.bracket hA (by
          simpa only [ENat.coe_top_add_one] using hF) i).continuous
    obtain ⟨hFs, hDs⟩ := hCont (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht))
    obtain ⟨hFb, hDb⟩ := hCont (contDiff_torusLift_slice hFlow.2.1.1 ht)
    have hSup {f : Torus2 → 𝔤} {M' : ℝ} (hf : Continuous f) (hm : ∀ y, ‖f y‖ ≤ M') :
        eLpNorm f ⊤ volume ≤ ENNReal.ofReal M' := by
      rw [iteration_eLpNorm_top_eq hf]
      exact iSup_le fun y => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hm y)
    have hSupF : eLpNorm (F (Bs t)) ⊤ volume ≤ ENNReal.ofReal M := hSup hFs fun y => by
      simpa only [F, twoFormNorm_curvature_eq_norm] using
        (hReference t (Ioc_subset_Icc_self ht) y).1
    have hSupD (i : Fin 2) : eLpNorm (D (Bs t) i) ⊤ volume ≤ ENNReal.ofReal N :=
      hSup (hDs i) fun y => by
        have hRef := (hReference t (Ioc_subset_Icc_self ht) y).2
        fin_cases i
        · change ‖D (Bs t) 0 y‖ ≤ N
          simpa only [F, D, covDivCurvature_apply_one, norm_neg] using
            (PiLp.norm_apply_le (covDivCurvature S (Bs t) y) (1 : Fin 2)).trans hRef
        · change ‖D (Bs t) 1 y‖ ≤ N
          simpa only [F, D, covDivCurvature_apply_zero] using
            (PiLp.norm_apply_le (covDivCurvature S (Bs t) y) (0 : Fin 2)).trans hRef
    have hSupSum : (∑ i : Fin 2, eLpNorm (D (Bs t) i) ⊤ volume) ≤ ENNReal.ofReal (2 * N) := by
      rw [Fin.sum_univ_two, two_mul N, ENNReal.ofReal_add hN hN]
      exact add_le_add (hSupD 0) (hSupD 1)
    have hpF : ‖F (B t) x‖ₑ ≤ eLpNorm (F (B t)) ⊤ volume := by
      rw [iteration_eLpNorm_top_eq hFb]
      exact le_iSup (fun y => ‖F (B t) y‖ₑ) x
    have hpD (i : Fin 2) : ‖D (B t) i x‖ₑ ≤ ∑ j : Fin 2, eLpNorm (D (B t) j) ⊤ volume := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
      rw [iteration_eLpNorm_top_eq (hDb i)]
      exact le_iSup (fun y => ‖D (B t) i y‖ₑ) x
    obtain ⟨hBF, hBD⟩ := hBounds t ht ⊤ (Or.inr rfl)
    have ht₁ := ht.2.trans hT.2
    have hF : ‖F (B t) x‖ ≤ M + J * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1) := by
      have hJt := Real.rpow_nonneg ht.1.le (-(κ / 2))
      have hErr := mul_nonneg (mul_nonneg hCK hJt)
        (add_nonneg (Real.rpow_nonneg ht.1.le (-(1 / 2 : ℝ))) zero_le_one)
      apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hM hErr)).mp
      rw [ofReal_norm, ENNReal.ofReal_add hM hErr]
      exact hpF.trans (hBF.trans (add_le_add hSupF le_rfl))
    have hD (i : Fin 2) : ‖D (B t) i x‖ ≤ 2 * N + J * t ^ (-(κ / 2)) * (t ^ (-1 : ℝ) + M) := by
      have hJt := mul_nonneg hCK (Real.rpow_nonneg ht.1.le (-(κ / 2)))
      have hTime := Real.rpow_nonneg ht.1.le (-1 : ℝ)
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm,
        ENNReal.ofReal_add (by positivity : 0 ≤ 2 * N) (mul_nonneg hJt (add_nonneg hTime hM)),
        ENNReal.ofReal_mul hJt, ENNReal.ofReal_add hTime hM]
      exact (hpD i).trans (hBD.trans
        (add_le_add hSupSum (mul_le_mul' le_rfl (add_le_add le_rfl hSupF))))
    constructor
    · rw [show (1 + κ) / 2 = 1 / 2 + κ / 2 by ring]
      exact (mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg ht.1.le _)).trans
        (by simpa only [one_add_one_eq_two] using
          iteration_initial_weight ht.1 ht₁ hκ (by norm_num : (0 : ℝ) ≤ 1 / 2) hM zero_le_one hCK)
    · intro i
      exact (mul_le_mul_of_nonneg_left (hD i) (Real.rpow_nonneg ht.1.le _)).trans
        (iteration_initial_weight ht.1 ht₁ hκ zero_le_one (by positivity) hM hCK)
  refine ⟨B₀, hFlow, ?_, ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun t ht => iSup_le fun x => ?_)
      (ENNReal.ofReal_lt_top (r := M + J * 2))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hPoint t ht x).1
  · have hTerm (i : Fin 2) : (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ENNReal.ofReal (t ^ (1 + κ / 2)) *
          ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ) < ⊤ := by
      refine lt_of_le_of_lt (iSup₂_le fun t ht => iSup_le fun x => ?_)
        (ENNReal.ofReal_lt_top (r := 2 * N + J * (1 + M)))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      exact ENNReal.ofReal_le_ofReal ((hPoint t ht x).2 i)
    rw [Fin.sum_univ_two]
    exact ENNReal.add_lt_top.mpr ⟨hTerm 0, hTerm 1⟩

/-- Internal (#103; TeX L7240–7243 and L7290–7294). The order-100 loss
bounds the tenth power of the smooth curvature factor on a prefix. -/
private theorem iteration_smooth_curvature_power (S : YMHSetting n 𝔤 V)
    {C₀ a t T : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 < a) (ht : t ∈ Ioc 0 T)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤)
    (hLoss : gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    (1 + curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 2) ^ 10 ≤
      ENNReal.ofReal (t ^ (-a / 10)) := by
  let X := 1 + curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 2
  have hFull : X ^ 100 ≤ ENNReal.ofReal (t ^ (-a)) := calc
    _ = 1 * X ^ 100 := (one_mul _).symm
    _ ≤ gronwallPertLoss S C₀ t Bs 100 :=
      mul_le_mul' (one_le_gronwallFactor hC₀ _ _ _) le_rfl
    _ ≤ ENNReal.ofReal (T ^ (-a)) :=
      (gronwallPertLoss_mono_horizon S hC₀ Bs 100 ht.2).trans hLoss
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr ha.le))
  have hTarget : (ENNReal.ofReal (t ^ (-a / 10))) ^ (10 : ℕ) = ENNReal.ofReal (t ^ (-a)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul_natCast ht.1.le]
    congr 2
    push_cast
    ring
  apply (ENNReal.rpow_le_rpow_iff (z := (10 : ℕ)) (by norm_num)).mp
  simpa only [ENNReal.rpow_natCast, ← pow_mul, hTarget] using hFull

/-- Internal (#103; TeX L6294–6305, L7240–7243, L7290–7298 and L7330–7332).
The connection estimates hold on every prefix for each supplied admissible witness. -/
theorem exists_iterationBackgroundBounds_of_admissible_witness_internal
    (S : YMHSetting n 𝔤 V) {C₀ γ₀ γ₁ a ϰ Krough : ℝ}
    (hC₀ : 0 ≤ C₀) (hp : IterationParameterBounds γ₀ γ₁ a ϰ) (hKrough : 0 < Krough) :
    let κ := kappaOf ϰ
    ∃ KB > (0 : ℝ), ∀ {T : ℝ}, T ∈ Ioc 0 (1 / 128) →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
      gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
        RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀ →
      IterationBackgroundBounds S κ C₀ a T KB Bs B U L := by
  intro κ
  obtain ⟨Cfac, hCfac, hFactorial⟩ := curvature_norm_factorial S 2
  let D := 2 + Krough
  let A := 2 * D + ‖S.bracket.toContinuousBilinearMap‖ * D ^ 2
  let Kzero := 6 * A
  let Kgr := Real.exp (C₀ * (4 * A))
  let P := 1 + Kzero
  let Ktwo := 1 + Cfac * (P + P ^ 6)
  let Ksup := 2 * (1 + P)
  let KB := 1 + Kzero + Kgr + Ktwo + Ksup + D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hKzero : 0 ≤ Kzero := by dsimp [Kzero]; positivity
  have hKgr : 0 ≤ Kgr := (Real.exp_pos _).le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hKtwo : 0 ≤ Ktwo := by dsimp [Ktwo]; positivity
  have hKsup : 0 ≤ Ksup := by dsimp [Ksup]; positivity
  have hKB : 0 < KB := by dsimp only [KB]; linarith
  have hKzeroKB : Kzero ≤ KB := by dsimp only [KB]; linarith
  have hKgrKB : Kgr ≤ KB := by dsimp only [KB]; linarith
  have hKtwoKB : Ktwo ≤ KB := by dsimp only [KB]; linarith
  have hKsupKB : Ksup ≤ KB := by dsimp only [KB]; linarith
  have hDKB : D ≤ KB := by dsimp only [KB]; linarith
  refine ⟨KB, hKB, ?_⟩
  intro T hT Bs hSmooth u₀ hu₀ hLoss hDatum B U L g g₀ hWitness
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have hBs : IsYMFlowOn S (Icc 0 T) Bs := hSmooth.1.mono fun _ hs => hs.1
  have hκ : 0 < κ := hp.kappa_pos
  have hκhalf : κ < 1 / 2 := hp.kappa_lt_half
  have ha := hp.a_pos
  have hGain : 0 < (1 - κ) / 2 - 3 * a := hp.rough_cutoff_gain
  have hK := Real.rpow_nonneg hT.1.le (-2 * a)
  have hBg := iteration_background_of_witness S hκ.le ⟨hT.1, hT₁⟩
    (mul_nonneg hKrough.le hK) hBs hWitness.1
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hFlow⟩, hU, hGauge, hL, hR, _, _⟩ := hWitness.1
  have hB : IsYMFlowOn S (Ioc 0 T) B := hFlow.2.1
  have hJets := iteration_rough_jets S hκ hκhalf ha hGain hT.1 hT₁ hKrough.le hBs hu₀ hU hL
    ((gronwallPertLoss_mono_k S C₀ T Bs (by decide : 2 ≤ 100)).trans hLoss) hDatum hR
  have hCurv := iteration_curvature_pointwise S ha hGain hT₁ hKrough.le hBs hB hGauge hU hJets
  let Fs (s : ℝ) := curvature S (Bs s)
  let Fb (s : ℝ) := curvature S (B s)
  have hTime (t : ℝ) (ht : t ∈ Ioc 0 T) : t ^ ((1 - κ) / 2) * T ^ (-2 * a) ≤ 1 := by
    simpa only [← neg_mul] using
      iteration_prefix_power (p := (1 - κ) / 2) (q := 2 * a) ht hT₁ (by linarith) (by linarith)
  have hZero (t : ℝ) (ht : t ∈ Ioc 0 T) :
      curvNorm S B Fb 0 t 0 ≤ curvNorm S Bs Fs 0 t 0 + ENNReal.ofReal Kzero := by
    have hPrefix := hBs.mono (Icc_subset_Icc_right ht.2)
    have hComparison := curvNorm_curvature_zero_le_add_of_pointwise_le S hκ hκhalf ht.1 hA hK
      hPrefix (fun s hs x => hCurv s ⟨hs.1, hs.2.trans ht.2⟩ x)
    refine hComparison.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    simpa only [Kzero, mul_assoc, mul_comm (t ^ ((1 - κ) / 2)), mul_one] using
      mul_le_mul_of_nonneg_left (hTime t ht) (show 0 ≤ 6 * A by positivity)
  have hGr (t : ℝ) (ht : t ∈ Ioc 0 T) :
      gronwallFactor C₀ Fb 0 t ≤ ENNReal.ofReal KB * gronwallFactor C₀ Fs 0 t := by
    have hPrefix := hBs.mono (Icc_subset_Icc_right ht.2)
    have hInt := iteration_curvature_l1_comparison S hκhalf ht.1 (mul_nonneg hA hK) hPrefix
      (fun s hs x => hCurv s ⟨hs.1, hs.2.trans ht.2⟩ x)
    have hInt' : twoFormL1LinfNorm Fb 0 t ≤ twoFormL1LinfNorm Fs 0 t + ENNReal.ofReal (4 * A) := by
      refine hInt.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      simpa only [mul_assoc, mul_comm (t ^ ((1 - κ) / 2)), mul_one] using
        mul_le_mul_of_nonneg_left (hTime t ht) (show 0 ≤ 4 * A by positivity)
    have hExp := ennrealExpMul_mono_right hC₀ hInt'
    rw [← ennrealExpMul_mul_right, ennrealExpMul_of_ne_top _ (ENNReal.ofReal_ne_top (r := 4 * A)),
      ENNReal.toReal_ofReal (by positivity), mul_comm] at hExp
    exact hExp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKgrKB) le_rfl)
  have hCurvature (t : ℝ) (ht : t ∈ Ioc 0 T) :
      1 + curvNorm S B Fb 0 t 2 ≤ ENNReal.ofReal (KB * t ^ (-a / 10)) ∧
      ∀ x : Torus2, ‖Fs t x 0 1‖ + ‖Fb t x 0 1‖ ≤ KB * t ^ (-1 - a / 10) := by
    let X := 1 + curvNorm S Bs Fs 0 t 2
    let Y := curvNorm S B Fb 0 t 0
    let P' := ENNReal.ofReal P
    let Z := ENNReal.ofReal (t ^ (-a / 10))
    have hX : 1 ≤ X := le_self_add
    have hSX : curvNorm S Bs Fs 0 t 0 ≤ X :=
      (curvNorm_mono_k S Bs Fs 0 t (by decide : 0 ≤ 2)).trans le_add_self
    have hXP : X ^ 10 ≤ Z := iteration_smooth_curvature_power S hC₀ ha ht Bs hLoss
    have hXZ : X ≤ Z := (by
      simpa only [pow_one] using (pow_le_pow_right₀ hX (by decide : 1 ≤ 10)) : X ≤ X ^ 10).trans hXP
    have hX6 : X ^ 6 ≤ Z := (pow_le_pow_right₀ hX (by decide : 6 ≤ 10)).trans hXP
    have hP' : P' = 1 + ENNReal.ofReal Kzero := by
      dsimp only [P', P]
      rw [ENNReal.ofReal_add zero_le_one hKzero, ENNReal.ofReal_one]
    have hYX : Y ≤ P' * X := calc
      _ ≤ X + ENNReal.ofReal Kzero := (hZero t ht).trans (add_le_add hSX le_rfl)
      _ ≤ X + ENNReal.ofReal Kzero * X :=
        add_le_add le_rfl (le_mul_of_one_le_right zero_le hX)
      _ = _ := by rw [hP', add_mul, one_mul]
    have hYZ := hYX.trans (mul_le_mul' le_rfl hXZ)
    have hY6 : Y ^ 6 ≤ P' ^ 6 * Z := calc
      _ ≤ (P' * X) ^ 6 := pow_le_pow_left' hYX 6
      _ = P' ^ 6 * X ^ 6 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul' le_rfl hX6
    constructor
    · have hFac : curvNorm S B Fb 0 t 2 ≤ ENNReal.ofReal Cfac * (Y + Y ^ 6) := by
        simpa only [show (2 + 1).factorial = 6 by decide] using
          hFactorial ht.1 (ht.2.trans hT₁) (hB.mono (Ioc_subset_Ioc_right ht.2))
      have hPoly : (1 + ENNReal.ofReal Cfac * (P' + P' ^ 6)) = ENNReal.ofReal Ktwo := by
        have hInner : ENNReal.ofReal (P + P ^ 6) = P' + P' ^ 6 := by
          rw [ENNReal.ofReal_add hP (pow_nonneg hP 6), ENNReal.ofReal_pow hP]
        dsimp only [Ktwo]
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hCfac.le (add_nonneg hP (pow_nonneg hP 6))),
          ENNReal.ofReal_one, ENNReal.ofReal_mul hCfac.le, hInner]
      have hTwo : 1 + curvNorm S B Fb 0 t 2 ≤ ENNReal.ofReal Ktwo * Z := calc
        _ ≤ 1 + ENNReal.ofReal Cfac * (Y + Y ^ 6) := add_le_add le_rfl hFac
        _ ≤ Z + ENNReal.ofReal Cfac * (P' * Z + P' ^ 6 * Z) :=
          add_le_add (hX.trans hXZ) (mul_le_mul' le_rfl (add_le_add hYZ hY6))
        _ = _ := by rw [← add_mul P' (P' ^ 6), ← mul_assoc, ← hPoly, add_mul, one_mul]
      rw [ENNReal.ofReal_mul hKB.le]
      exact hTwo.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKtwoKB) le_rfl)
    · intro x
      have hs := ofReal_mul_norm_curvature_le_two_mul_curvNorm_of_isYMFlowOn S
        (hBs.mono Ioc_subset_Icc_self) ht x
      have hb := ofReal_mul_norm_curvature_le_two_mul_curvNorm_of_isYMFlowOn S hB ht x
      have hLocal (B' : ℝ → Torus2 → OneFormVal 𝔤) :
          curvNorm S B' (fun s => curvature S (B' s)) (t / 2) t 0 ≤
            curvNorm S B' (fun s => curvature S (B' s)) 0 t 0 :=
        curvNorm_mono_interval S B' _ (div_nonneg ht.1.le (by norm_num)) le_rfl 0
      have hWeighted : ENNReal.ofReal (t * (‖Fs t x 0 1‖ + ‖Fb t x 0 1‖)) ≤
          ENNReal.ofReal (Ksup * t ^ (-a / 10)) := by
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg ht.1.le (norm_nonneg _))
          (mul_nonneg ht.1.le (norm_nonneg _))]
        calc
          _ ≤ 2 * Z + 2 * (P' * Z) := add_le_add
            (hs.trans (mul_le_mul' le_rfl ((hLocal Bs).trans (hSX.trans hXZ))))
            (hb.trans (mul_le_mul' le_rfl ((hLocal B).trans hYZ)))
          _ = _ := by
            dsimp only [Ksup, P', Z]
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 + P)),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_add zero_le_one hP, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
              mul_assoc, add_mul, one_mul, mul_add]
      have hReal := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hKsup (Real.rpow_nonneg ht.1.le _))).mp hWeighted
      calc
        _ ≤ Ksup * t ^ (-a / 10) / t := (le_div_iff₀ ht.1).mpr (by simpa [mul_comm] using hReal)
        _ = Ksup * t ^ (-1 - a / 10) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht.1]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKsupKB (Real.rpow_nonneg ht.1.le _)
  refine ⟨hBg,
    fun t ht => (hZero t ht).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hKzeroKB)),
    hGr, fun t ht => (hCurvature t ht).1, fun t ht => (hCurvature t ht).2, ?_⟩
  intro t ht w hw x
  refine (hJets t ht w hw x).trans ?_
  have hTime := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (show -2 * a ≤ 0 by linarith)
  calc
    D * T ^ (-2 * a) * t ^ (-((κ + (w.length : ℝ)) / 2))
      ≤ KB * t ^ (-2 * a) * t ^ (-((κ + (w.length : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hDKB hTime hK hKB.le) (Real.rpow_nonneg ht.1.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add ht.1]; congr 2

end YangMillsGlobal.Proofs
