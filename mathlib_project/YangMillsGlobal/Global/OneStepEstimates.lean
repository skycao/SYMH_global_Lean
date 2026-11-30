/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Section5.CovariantCurl
public import YangMillsGlobal.Frozen.Section11.CurvatureL2
public import YangMillsGlobal.Frozen.Section11.LinearConnTest

import Mathlib.Tactic.Ring
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Midpoint transfer estimates for the modified iteration -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; TeX L14394–14448). The completed positive-lag jet of the midpoint transfer from
the stopped running test. -/
theorem transferJet_internal (S : YMHSetting n 𝔤 V) :
    ∀ {ϰ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {U : ℝ → TestDual (OneFormVal 𝔤)}
      {f : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 → 0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 →
      (∃ u₀, IsInitialClassFlow S (kappaOf ϰ) T u₀ (fun s => B (T / 2 + s))) →
      linearConnTest S ϰ T T B U ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ) / 2) →
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) T (fun s => B (T / 2 + s))
        (U (T / 2)) f →
      ∀ j : Fin 2, ∀ x : Torus2,
        ‖f (T / 2) x‖ ≤ (T / 2) ^ (-kappaOf ϰ / 2) * (T ^ (-lambda1Of ϰ) / 2) ∧
        ‖covDOneForm S.bracket (B T) j (f (T / 2)) x‖ ≤
          (T / 2) ^ (-(1 + kappaOf ϰ) / 2) * (T ^ (-lambda1Of ϰ) / 2) := by
  intro ϰ T B U f hT hT₁ hκ hκ' hFlow hTest hf j x
  let t := T / 2
  let κ := kappaOf ϰ
  let M := T ^ (-lambda1Of ϰ) / 2
  let Bmid : ℝ → Torus2 → OneFormVal 𝔤 := fun s => B (t + s)
  let D := fun s i => covDOneForm S.bracket (Bmid s) i
  have ht : t ∈ Ioc 0 T := ⟨half_pos hT, half_le_self hT.le⟩
  have ht₁ : t ≤ 1 := ht.2.trans hT₁
  obtain ⟨_, ⟨_, hYM, A, hA, _, hRep⟩, hF, hDF⟩ := hFlow
  obtain ⟨w, hw, hw₀, _⟩ := hf.2.1
  have hU : U t ∈ negHolderSpace (-κ) := hw₀ ▸ hw.1 0 ⟨le_rfl, hT.le⟩
  have hNorm : covHolderNormOf D (-κ) T f ≤ ENNReal.ofReal M := by
    rw [← covHolderNormCurv_eq_covHolderNormOf_of_isCovHeatPropagationCurv
      S hκ hκ' hT hYM ⟨A, hA, hRep⟩ hF hDF hU hf]
    apply le_trans ?_ hTest
    unfold linearConnTest
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hUnweight {a : ℝ} (ha : 0 ≤ a) (z : OneFormVal 𝔤)
      (hz : ENNReal.ofReal (min (t ^ a) 1) * ‖z‖ₑ ≤ ENNReal.ofReal M) :
      ‖z‖ ≤ t ^ (-a) * M := by
    rw [min_eq_left (Real.rpow_le_one ht.1.le ht₁ ha), ← ofReal_norm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le a)] at hz
    have hM : 0 ≤ M := div_nonneg (Real.rpow_nonneg hT.le _) zero_le_two
    have h := (ENNReal.ofReal_le_ofReal_iff hM).mp hz
    rw [Real.rpow_neg ht.1.le, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 a)).2 (by simpa only [mul_comm] using h)
  have hValue : ‖f t x‖ ≤ t ^ (-(κ / 2)) * M := by
    apply hUnweight (div_nonneg hκ.le zero_le_two)
    refine le_trans ?_ hNorm
    unfold covHolderNormOf
    refine le_sup_of_le_left (le_iSup_of_le t (le_iSup_of_le ht ?_))
    rw [neg_neg]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun y : Torus2 => ‖f t y‖ₑ) x) bot_le
  have hDerivative : ‖D t j (f t) x‖ ≤ t ^ (-((1 + κ) / 2)) * M := by
    apply hUnweight (div_nonneg (add_nonneg zero_le_one hκ.le) zero_le_two)
    refine le_trans ?_ hNorm
    unfold covHolderNormOf
    refine le_sup_of_le_right (le_iSup_of_le t (le_iSup_of_le ht ?_))
    rw [neg_neg, add_comm κ 1]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    exact (le_iSup (fun y : Torus2 => ‖D t j (f t) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun i => ⨆ y : Torus2, ‖D t i (f t) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ j))
  have hMid : t + t = T := by dsimp [t]; ring
  exact ⟨by simpa only [neg_div] using hValue,
    by simpa only [D, Bmid, hMid, neg_div] using hDerivative⟩

/-- Internal (#98; TeX L14490–14526). The three terms added by a smooth connection increment. -/
@[expose] noncomputable def transferAddedTerms (S : YMHSetting n 𝔤 V)
    (C v : Torus2 → OneFormVal 𝔤) : ℝ :=
  let J := covariantCurl S C v
  let F := fun x => curvature S C x 0 1
  2 * (∫ x, @inner ℝ 𝔤 _ (F x) (S.bracket (v x 0) (v x 1))) +
    2 * (∫ x, @inner ℝ 𝔤 _ (F x) (J x)) + (∫ x, ‖J x‖ ^ 2)

/-- Internal (#98; TeX L14490–14526). Exact expansion of the squared curvature norm under a
smooth increment, with the omitted terms isolated. -/
theorem transferCurvatureIdentity_internal (S : YMHSetting n 𝔤 V) :
    ∀ C v : Torus2 → OneFormVal 𝔤,
      ContDiff ℝ (⊤ : ℕ∞) (C ∘ torusProj) →
      ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj) →
      let J := covariantCurl S C v
      let Q := fun x => S.bracket (v x 0) (v x 1)
      curvatureL2 S (C + v) ^ 2 = curvatureL2 S C ^ 2 + transferAddedTerms S C v +
        2 * (∫ x, @inner ℝ 𝔤 _ (J x) (Q x)) + (∫ x, ‖Q x‖ ^ 2) := by
  intro C v hC hv J Q
  let F := fun x => curvature S C x 0 1
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hC₁ : ContDiff ℝ 1 (C ∘ torusProj) := hC.of_le (by simp)
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hCp (j : Fin 2) : ContDiff ℝ 1 ((fun x => C x j) ∘ torusProj) :=
    (p j).contDiff.comp hC₁
  have hvp (j : Fin 2) : ContDiff ℝ 1 ((fun x => v x j) ∘ torusProj) :=
    (p j).contDiff.comp hv₁
  have hF : Continuous F := continuous_curvature_zero_one S hC₁
  have hJ : Continuous J :=
    (continuous_covD_bracket S hC₁ (hvp 1) 0).sub (continuous_covD_bracket S hC₁ (hvp 0) 1)
  have hvContinuous := continuous_of_continuous_comp_torusProj hv.continuous
  have hvComponent (i : Fin 2) : Continuous (fun x => v x i) :=
    (p i).continuous.comp hvContinuous
  have hQ : Continuous Q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hvComponent 0)).clm_apply (hvComponent 1)
  have hSq {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
      curvatureL2 S A ^ 2 = ∫ x, ‖curvature S A x 0 1‖ ^ 2 := by
    unfold curvatureL2
    rw [← ENNReal.toReal_pow,
      eLpNorm_twoFormNorm_curvature_sq S ((continuous_curvature_zero_one S hA).norm.pow 2),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hCv : ContDiff ℝ 1 ((C + v) ∘ torusProj) := hC₁.add hv₁
  rw [hSq hCv, hSq hC₁, transferAddedTerms]
  have hIntegrable {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  let fSq (x : Torus2) := ‖F x‖ ^ 2
  let jSq (x : Torus2) := ‖J x‖ ^ 2
  let qSq (x : Torus2) := ‖Q x‖ ^ 2
  let fQ (x : Torus2) := 2 * inner ℝ (F x) (Q x)
  let fJ (x : Torus2) := 2 * inner ℝ (F x) (J x)
  let jQ (x : Torus2) := 2 * inner ℝ (J x) (Q x)
  have hFSq : Continuous fSq := hF.norm.pow 2
  have hJSq : Continuous jSq := hJ.norm.pow 2
  have hQSq : Continuous qSq := hQ.norm.pow 2
  have hFQ : Continuous fQ := continuous_const.mul (hF.inner hQ)
  have hFJ : Continuous fJ := continuous_const.mul (hF.inner hJ)
  have hJQ : Continuous jQ := continuous_const.mul (hJ.inner hQ)
  calc
    (∫ x, ‖curvature S (C + v) x 0 1‖ ^ 2) =
        ∫ x, (fSq + fQ + fJ + jSq + jQ + qSq) x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change ‖curvature S (C + v) x 0 1‖ ^ 2 = _
      rw [curvature_add_connection S
        (fun j => (hCp j).differentiable (by simp))
        (fun j => (hvp j).differentiable (by simp))]
      change ‖F x + J x + Q x‖ ^ 2 = _
      rw [norm_add_sq_real (F x + J x) (Q x), norm_add_sq_real (F x) (J x), inner_add_left]
      simp only [Pi.add_apply, fSq, fQ, fJ, jSq, jQ, qSq]
      ring
    _ = _ := by
      rw [integral_add' (hIntegrable ((((hFSq.add hFQ).add hFJ).add hJSq).add hJQ))
          (hIntegrable hQSq),
        integral_add' (hIntegrable (((hFSq.add hFQ).add hFJ).add hJSq)) (hIntegrable hJQ),
        integral_add' (hIntegrable ((hFSq.add hFQ).add hFJ)) (hIntegrable hJSq),
        integral_add' (hIntegrable (hFSq.add hFQ)) (hIntegrable hFJ),
        integral_add' (hIntegrable hFSq) (hIntegrable hFQ)]
      simp only [fSq, fQ, fJ, jSq, jQ, qSq, F, J, Q, integral_const_mul]
      ring

end YangMillsGlobal

end
