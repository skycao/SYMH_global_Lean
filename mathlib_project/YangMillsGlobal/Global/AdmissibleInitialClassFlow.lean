module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d

/-! # Initial-class flow on the prescribed restart horizon -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The rough flow on a prescribed admissible horizon satisfies the initial-class
weights in its selected gauge, with the same initial trace and curvature comparison
as the rough construction (L13444). -/
theorem YMHSetting.exists_isInitialClassFlow_on_admissible_horizon
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K →
    (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ →
    ∃ g : ℝ → Torus2 → S.G, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
    ∃ B₀ : C(Torus2, OneFormVal 𝔤), ∃ A : TestDual (OneFormVal 𝔤),
      let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
      ⇑B₀ = B 0 ∧ (∀ x, g T x = 1) ∧ (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) A ∧
      IsInitialClassFlow S κ T A B_g ∧
      ∀ t ∈ Ioc 0 T, ∀ x, let C := ‖S.bracket.toContinuousBilinearMap‖
        ‖curvature S (B_g t) x 0 1‖ ≤ ‖curvature S (B t) x 0 1‖ +
          (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2))) := by
  obtain ⟨c₀, _Cstar, _Cenergy, hc₀, hc₁, _hCstar, _hCe, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon hκ hκ'
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro T hT hT₁ B hB u₀ hu₀ C₀ K hC₀ hK hNorm hSmall
  obtain ⟨_v, u, g, B₀, Z, _hv, _hu, _hg, hEnd, hHol, _hCont, hYM, hB₀, hZ, hGauge, hRep,
    _hRem, _hRemNorm, hCurv, _hDirs, _hEnergy⟩ :=
    hSolve hT hT₁ hB hu₀ hC₀ hK hNorm hSmall
  obtain ⟨M, N, _hM, _hN, hBd⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hB
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC0 : 0 ≤ C := norm_nonneg _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨g, u, B₀, Z 0, hB₀, hEnd, hHol, hGauge,
    ⟨⟨hT, hYM, Z, hZ, rfl, hRep⟩, ⟨M + (2 + C) * (2 * K), ?_⟩,
      ⟨N + 2 * (2 + 4 * C + C ^ 2) * (2 * K) + 2 * C * (2 * K) * M, ?_⟩⟩,
    fun t ht x => ((hCurv t ht).1 x).1⟩
  · intro t ht x
    have htp : 0 < t := ht.1
    have hWeight (e a : ℝ) : t ^ e * (a * t ^ (-e)) = a := by
      rw [mul_comm a, ← mul_assoc, ← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero,
        one_mul]
    have hw : t ^ ((1 + κ) / 2) ≤ 1 :=
      Real.rpow_le_one htp.le (ht.2.trans hT₁) (by linarith)
    have hw0 : 0 ≤ t ^ ((1 + κ) / 2) := Real.rpow_nonneg htp.le _
    have hc := ((hCurv t ht).1 x).1
    change ‖curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) x 0 1‖ ≤
      ‖curvature S (B t) x 0 1‖ + (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2))) at hc
    rw [← mul_assoc] at hc
    have hF₀ := (hBd t (Ioc_subset_Icc_self ht) x).1
    rw [twoFormNorm_curvature_eq_norm] at hF₀
    change t ^ ((1 + κ) / 2) *
      twoFormNorm (curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) x) ≤ _
    rw [twoFormNorm_curvature_eq_norm]
    have hA : t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 0 1‖ ≤ M :=
      (mul_le_of_le_one_left (norm_nonneg _) hw).trans hF₀
    calc t ^ ((1 + κ) / 2) *
          ‖curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) x 0 1‖
        ≤ t ^ ((1 + κ) / 2) * (‖curvature S (B t) x 0 1‖ +
            (2 + C) * (2 * K) * t ^ (-((1 + κ) / 2))) :=
          mul_le_mul_of_nonneg_left hc hw0
      _ = t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 0 1‖ + (2 + C) * (2 * K) := by
          rw [mul_add, hWeight]
      _ ≤ M + (2 + C) * (2 * K) := by linarith
  · intro t ht x
    have htp : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.trans hT₁
    have hw : t ^ ((2 + κ) / 2) ≤ 1 := Real.rpow_le_one htp.le ht1 (by linarith)
    have hw0 : 0 ≤ t ^ ((2 + κ) / 2) := Real.rpow_nonneg htp.le _
    have h1 : t ^ ((2 + κ) / 2) * t ^ (-((2 + κ) / 2)) = 1 := by
      rw [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero]
    have h2 : t ^ ((2 + κ) / 2) * t ^ (-(κ / 2)) = t := by
      rw [← Real.rpow_add htp, show (2 + κ) / 2 + -(κ / 2) = (1 : ℝ) by ring, Real.rpow_one]
    have hd := ((hCurv t ht).1 x).2
    change ‖covariantGradient S.bracket (S.matrixGaugeActionConn (g t) (B t + ⇑(u t)))
        (fun y => curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) y 0 1) x‖ ≤
      ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
        2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))) +
        2 * (C * ((2 * K) * t ^ (-(κ / 2)))) * ‖curvature S (B t) x 0 1‖ at hd
    obtain ⟨hF₀, hD₀⟩ := hBd t (Ioc_subset_Icc_self ht) x
    rw [twoFormNorm_curvature_eq_norm] at hF₀
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at hD₀
    change t ^ ((2 + κ) / 2) *
      ‖covDivCurvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) x‖ ≤ _
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
    have hCK : 0 ≤ 2 * C * (2 * K) :=
      mul_nonneg (mul_nonneg zero_le_two hC0) (mul_nonneg zero_le_two hK0)
    have hA : t ^ ((2 + κ) / 2) *
        ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ ≤ N :=
      (mul_le_of_le_one_left (norm_nonneg _) hw).trans hD₀
    have hB' : 2 * C * (2 * K) * t * ‖curvature S (B t) x 0 1‖ ≤ 2 * C * (2 * K) * M := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) ht1).trans hF₀) hCK
    calc t ^ ((2 + κ) / 2) *
          ‖covariantGradient S.bracket (S.matrixGaugeActionConn (g t) (B t + ⇑(u t)))
            (fun y => curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) y 0 1) x‖
        ≤ t ^ ((2 + κ) / 2) *
            (‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
              2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))) +
              2 * (C * ((2 * K) * t ^ (-(κ / 2)))) * ‖curvature S (B t) x 0 1‖) :=
          mul_le_mul_of_nonneg_left hd hw0
      _ = t ^ ((2 + κ) / 2) *
            ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
          2 * (2 + 4 * C + C ^ 2) * (2 * K) *
            (t ^ ((2 + κ) / 2) * t ^ (-((2 + κ) / 2))) +
          2 * C * (2 * K) * (t ^ ((2 + κ) / 2) * t ^ (-(κ / 2))) *
            ‖curvature S (B t) x 0 1‖ := by ring
      _ = t ^ ((2 + κ) / 2) *
            ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
          2 * (2 + 4 * C + C ^ 2) * (2 * K) +
          2 * C * (2 * K) * t * ‖curvature S (B t) x 0 1‖ := by rw [h1, h2, mul_one]
      _ ≤ N + 2 * (2 + 4 * C + C ^ 2) * (2 * K) + 2 * C * (2 * K) * M := by linarith

end YangMillsGlobal

end
