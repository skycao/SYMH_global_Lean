module

public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedCovariantHessian
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce
import YangMillsGlobal.YMFlow.RoughBackgroundForceGraph
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Force bounds for the rough covariant Duhamel remainder -/

public section

open Set MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem unweight_small_positive_power {γ t M q : ℝ} (ht : 0 < t)
    (h : t ^ γ * q ≤ M) : q ≤ M * t ^ (-γ) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht γ), mul_comm]
  exact h

/-- The value and first covariant derivative of the actual perturbation inherit the
two critical time powers from the continuous weighted first jet. -/
theorem exists_roughBackgroundPerturbation_weightBounds (S : YMHSetting n 𝔤 V)
    {κ T T₀ : ℝ} (hT : 0 < T) (hTT : T ≤ T₀) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (hU : ∀ t, U t = roughJetWeight (κ / 2) t (J t)) :
    let u (s : ℝ) := (J (projIcc 0 T hT.le s)).1.1
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2))) ∧
      (∀ s ∈ Ioc 0 T, ∀ i j x,
        ‖covD S.bracket (B s) i (fun y => u s y j) x‖ ≤ M * s ^ (-((1 + κ) / 2))) := by
  intro u
  obtain ⟨m, hm⟩ := isCompact_univ.exists_bound_of_continuousOn U.continuous.continuousOn
  let M₀ := max m 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hBc : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc (0 : ℝ) T ×ˢ univ) :=
    hB.1.continuousOn.mono (prod_mono_left (Icc_subset_Icc_right hTT))
  obtain ⟨MB, hMB₀, hMB⟩ := exists_bound_torusLift_slab hBc
  let C : ℝ := 1 + ‖S.bracket.toContinuousBilinearMap‖ * MB
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hMB₀)
  have hC₀ := zero_le_one.trans hC
  have hJet (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖u s‖ ≤ M₀ * s ^ (-(κ / 2)) ∧
      ‖J (projIcc 0 T hT.le s)‖ ≤ M₀ * s ^ (-(κ / 2 + 1 / 2)) := by
    let t : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2⟩
    have he : projIcc 0 T hT.le s = t := projIcc_of_mem hT.le t.2
    have ht : ‖U t‖ ≤ M₀ := (hm t (mem_univ _)).trans (le_max_left _ _)
    have h₁ : ‖(U t).1‖ ≤ M₀ := (le_max_left _ _).trans ht
    have h₂ : ‖(U t).2‖ ≤ M₀ := (le_max_right _ _).trans ht
    rw [hU t] at h₁ h₂
    change ‖s ^ (κ / 2) • (J t).1.1‖ ≤ M₀ at h₁
    change ‖s ^ (κ / 2 + 1 / 2) • (J t).1.2‖ ≤ M₀ at h₂
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)] at h₁ h₂
    have hv := unweight_small_positive_power hs.1 h₁
    have hd := unweight_small_positive_power hs.1 h₂
    have hs₁ := hs.2.trans hT₁
    have hp : s ^ (-(κ / 2)) ≤ s ^ (-(κ / 2 + 1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hs.1 hs₁ (by linarith)
    change ‖(J (projIcc 0 T hT.le s)).1.1‖ ≤ _ ∧ _ ≤ _
    rw [he]
    exact ⟨hv, max_le (hv.trans (mul_le_mul_of_nonneg_left hp hM₀)) hd⟩
  refine ⟨C * M₀, mul_nonneg hC₀ hM₀, ?_, ?_⟩
  · intro s hs x
    refine ((u s).norm_coe_le_norm x).trans ((hJet s hs).1.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM₀ hC)
      (Real.rpow_nonneg hs.1.le _)
  · intro s hs i j x
    let K := J (projIcc 0 T hT.le s)
    have hgrad := norm_covD_sub_backgroundJet_le S (B s) K 0 i j x
    have hZero : covD S.bracket (B s) i
        (fun y => (0 : torusC1Submodule (OneFormVal 𝔤)).1.1 y j) x = 0 := by
      change covD S.bracket (B s) i (fun _ => 0) x = 0
      simp [covD, torusPartial]
    rw [hZero, sub_zero, sub_zero] at hgrad
    rw [show -((1 + κ) / 2) = -(κ / 2 + 1 / 2) by ring]
    refine hgrad.trans ?_
    have hCoeff : 1 + ‖S.bracket.toContinuousBilinearMap‖ * ‖B s x‖ ≤ C :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hMB s (Ioc_subset_Icc_self hs) x)
        (ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap)) 1
    exact (mul_le_mul hCoeff (hJet s hs).2 (norm_nonneg _) hC₀).trans_eq
      (mul_assoc C M₀ _).symm

/-- The rough covariant Duhamel representation and integrable force bounds hold for
the same trajectory and the same nonlinear force. -/
theorem exists_backgroundDeturck_roughRemainder_withForceTimeBounds
    (S : YMHSetting n 𝔤 V) {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : Ioc (0 : ℝ) T₀,
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)), ∃ M : ℝ, 0 ≤ M ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ t ∈ Ioc 0 (T : ℝ),
          let R := C * (M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2))
          let F := backgroundDeturckForceSpatialNorm S B (fun r => u r) 0
          let H := backgroundDeturckForceTimeWeight S B (fun r => u r)
          (IntervalIntegrable F volume 0 t ∧ (∫ s in 0..t, F s) ≤ R) ∧
          (∀ j, IntervalIntegrable (fun s => H j s ^ 2) volume 0 t ∧
            Real.sqrt (∫ s in 0..t, H j s ^ 2) ≤ R ∧
            ∀ w ∈ Icc 0 t, IntervalIntegrable (fun s => (w - s) ^ (-(1 / 2 : ℝ)) * H j s)
              volume 0 w ∧ (∫ s in 0..w, (w - s) ^ (-(1 / 2 : ℝ)) * H j s) ≤ R) ∧
          backgroundDeturckForceN2 S B (fun r => u r) t ≤ 5 * R ∧
          t ^ (κ / 2) * backgroundDeturckForceN2 S B (fun r => u r) t ≤
            5 * C * (M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ)) := by
  obtain ⟨C, hC, hTime⟩ := exists_backgroundDeturckForceTimeBounds_of_spatialRegularity S hκ hκ'
  obtain ⟨T, u, W, G, JG, U, f, J, P, hU₀, hU, hu, hP, hMild, hW, hW₀,
    hGc, hGi, hJG, hG, hMc, hReg⟩ :=
    exists_backgroundDeturck_roughRemainder_withWeightedJet S hκ hκ' hT₀ hT₁ hB hq hu₀ hv
  have hT : 0 < (T : ℝ) := T.property.1
  obtain rfl : u = fun s => (J (projIcc 0 (T : ℝ) hT.le s)).1.1 := funext hu
  obtain ⟨M₂, hM₂, h₂⟩ := exists_backgroundRoughMild_covariantSecondJet_bound
    S hκ hκ' hT hT₀ T.property.2 hT₁ hB hu₀ U f J hU₀ hU P hP hMild
  obtain ⟨M₁, hM₁, h₀, h₁⟩ := exists_roughBackgroundPerturbation_weightBounds S hT
    T.property.2 (T.property.2.trans hT₁) hB J U hU
  have hBT : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc (0 : ℝ) T ×ˢ univ) :=
    hB.1.mono (prod_mono_left (Icc_subset_Icc_right T.property.2))
  have hB2 (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) : ContDiff ℝ 2 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hBT.of_le (by simp)) (Ioc_subset_Icc_self hs)
  have hFc (i : Fin 2) : ContinuousOn
      (backgroundDeturckForceSpatialNorm S B (fun r => (J (projIcc 0 (T : ℝ) hT.le r)).1.1) i)
      (Ioc 0 (T : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mpr (hMc i)
  have hM : 0 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  refine ⟨C, hC, T, _, W, G, JG, max M₁ M₂, hM, hW, hW₀,
    hGc, hGi, hJG, hG, hMc, hReg, fun t ht => ?_⟩
  exact hTime hM hB2 (fun s hs => (hReg s hs).2.1) hFc
    (fun s hs x => (h₀ s hs x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _)))
    (fun s hs i j x => (h₁ s hs i j x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _)))
    (fun s hs l i j x => (h₂ s hs l i j x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.1.le _)))
    t ht

end YangMillsGlobal

end
