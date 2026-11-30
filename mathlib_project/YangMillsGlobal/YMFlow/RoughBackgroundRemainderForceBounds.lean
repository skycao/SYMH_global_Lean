/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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


namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_le_unweight_of_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ t R : ℝ} {v : E} (ht : 0 < t) (h : ‖t ^ γ • v‖ ≤ R) :
    ‖v‖ ≤ R * t ^ (-γ) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le γ)] at h
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht γ), mul_comm]
  exact h

/-- A common supremum bound on the three weighted jets gives the pointwise
unweighted bounds of orders zero, one, and two for the same perturbation. -/
private theorem roughBackgroundPerturbation_bounds_of_weightedCovariantJets
    (S : YMHSetting n 𝔤 V) {κ t R : ℝ} (ht : 0 < t)
    (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → OneFormVal 𝔤)
    (U : C(Torus2, OneFormVal 𝔤)) (G : C(Torus2, OneFormVal (OneFormVal 𝔤)))
    (H : C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤))))
    (hU : ∀ x, U x = t ^ (κ / 2) • u x)
    (hG : ∀ x i j, G x i j = t ^ ((1 + κ) / 2) •
      covD S.bracket B j (fun y => u y i) x)
    (hH : ∀ x i j k, H x i j k = t ^ (1 + κ / 2) •
      covariantHessianOneForm S.bracket B u x i j k)
    (hBound : ‖(U, G, H)‖ ≤ R) :
    (∀ x, ‖u x‖ ≤ R * t ^ (-(κ / 2))) ∧
    (∀ i j x, ‖covD S.bracket B i (fun y => u y j) x‖ ≤ R * t ^ (-((1 + κ) / 2))) ∧
    ∀ l i j x, ‖covD S.bracket B l (covD S.bracket B i (fun y => u y j)) x‖ ≤
      R * t ^ (-((2 + κ) / 2)) := by
  have hU' : ‖U‖ ≤ R := (norm_fst_le (U, G, H)).trans hBound
  have hGH : ‖(G, H)‖ ≤ R := (norm_snd_le (U, G, H)).trans hBound
  have hG' : ‖G‖ ≤ R := (norm_fst_le (G, H)).trans hGH
  have hH' : ‖H‖ ≤ R := (norm_snd_le (G, H)).trans hGH
  refine ⟨fun x => ?_, fun i j x => ?_, fun l i j x => ?_⟩
  · apply norm_le_unweight_of_smul ht
    rw [← hU x]
    exact (U.norm_coe_le_norm x).trans hU'
  · apply norm_le_unweight_of_smul ht
    rw [← hG x j i]
    exact (PiLp.norm_apply_le _ i).trans ((PiLp.norm_apply_le _ j).trans
      ((G.norm_coe_le_norm x).trans hG'))
  · have hγ : (2 + κ) / 2 = 1 + κ / 2 := by ring
    rw [hγ]
    apply norm_le_unweight_of_smul ht
    change ‖t ^ (1 + κ / 2) • covariantHessianOneForm S.bracket B u x j i l‖ ≤ R
    rw [← hH x j i l]
    exact (PiLp.norm_apply_le _ l).trans ((PiLp.norm_apply_le _ i).trans
      ((PiLp.norm_apply_le _ j).trans ((H.norm_coe_le_norm x).trans hH')))


end YangMillsGlobal

namespace YangMillsGlobal

open Set MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform force-time bounds on the weighted covariant jets of a supplied flat mild trajectory. -/
theorem exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds_of_mild_uniform
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∀ (T : Ioc (0 : ℝ) T₀)
        (U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)))
        (f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)))
        (J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤))
        (_hU₀ : U ⟨0, le_rfl, T.property.1.le⟩ = 0)
        (_hU : ∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t))
        (_hMild : ∀ s : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let z : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property.1.le, s.property.2⟩
          ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x = backgroundFlatForcing S (B s) (J z).1.1 x ∧
          (J z).1.1 x = heatFlow s u₀ x +
            (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f s).1.1 x),
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        (∀ s : ℝ, u s = (J (projIcc 0 (T : ℝ) T.2.1.le s)).1.1) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)),
          let M := X ⟨t, ht.1.le, ht.2⟩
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
  refine ⟨C, hC, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv T U f J hU₀ hU hMild
  obtain ⟨u, W, G, JG, P, hu, hP, hW, hW₀, hGc, hGi, hJG, hG, hMc, hReg⟩ :=
    exists_backgroundDeturck_roughRemainder_of_mild S hκ hκ' hT₀ hT₁ hB hq hu₀ hv
      T U f J hU hMild
  have hT : 0 < (T : ℝ) := T.property.1
  obtain ⟨D, H, X, hD₀, hH₀, hDcov, hHcov, hXpos, hXle, hXmin, hX₀⟩ :=
    exists_backgroundRoughMild_weightedCovariantJets_runningNorm S hκ hκ' hT hT₀
      T.2.2 hT₁ hB hu₀ U f J hU₀ hU P hP hMild
  let A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)) :=
    ⟨fun s => (U s).1, U.continuous.fst⟩
  have hProj (s : Icc (0 : ℝ) T) : u s = (J s).1.1 := by
    rw [hu, projIcc_of_mem hT.le s.2]
  have hJets (s : Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) (x : Torus2) :
      A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
        (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
          covD S.bracket (B s) j (fun y => u s y i) x) ∧
        ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
          covariantHessianOneForm S.bracket (B s) (u s) x i j k := by
    rw [hProj s]
    refine ⟨?_, hDcov s hs x, hHcov s hs x⟩
    change (U s).1 x = _
    rw [hU s]
    rfl
  have hBT : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc (0 : ℝ) T ×ˢ univ) :=
    hB.1.mono (prod_mono_left (Icc_subset_Icc_right T.property.2))
  have hB2 (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) : ContDiff ℝ 2 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hBT.of_le (by simp)) (Ioc_subset_Icc_self hs)
  have hFc (i : Fin 2) : ContinuousOn
      (backgroundDeturckForceSpatialNorm S B (fun r => u r) i) (Ioc 0 (T : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mpr (hMc i)
  refine ⟨u, W, G, JG, A, D, H, X, hu, hX₀, hXpos, hXle, hXmin,
    hJets, hW, hW₀, hGc, hGi, hJG, hG, hMc, hReg, fun t ht => ?_⟩
  let tI : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2⟩
  have hSub : Ioc 0 t ⊆ Ioc 0 (T : ℝ) := Ioc_subset_Ioc_right ht.2
  have hBounds (s : ℝ) (hs : s ∈ Ioc 0 t) :
      (∀ x, ‖u s x‖ ≤ X tI * s ^ (-(κ / 2))) ∧
      (∀ i j x, ‖covD S.bracket (B s) i (fun y => u s y j) x‖ ≤ X tI * s ^ (-((1 + κ) / 2))) ∧
      ∀ l i j x, ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
        X tI * s ^ (-((2 + κ) / 2)) := by
    let z : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.trans ht.2⟩
    exact roughBackgroundPerturbation_bounds_of_weightedCovariantJets S hs.1 (B s) (u s)
      (A z) (D z) (H z) (fun x => (hJets z hs.1 x).1)
      (fun x => (hJets z hs.1 x).2.1) (fun x => (hJets z hs.1 x).2.2)
      (hXle tI s ⟨hs.1.le, hs.2⟩)
  exact hTime (T := t) (hXpos tI)
    (fun s hs => hB2 s (hSub hs)) (fun s hs => (hReg s (hSub hs)).2.1)
    (fun j => (hFc j).mono hSub)
    (fun s hs => (hBounds s hs).1) (fun s hs => (hBounds s hs).2.1)
    (fun s hs => (hBounds s hs).2.2) t ⟨ht.1, le_rfl⟩

/-- The running force bounds use a constant chosen before the time interval,
background, and initial data. -/
theorem exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds_uniform
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∃ T : Ioc (0 : ℝ) T₀,
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)),
          let M := X ⟨t, ht.1.le, ht.2⟩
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
  obtain ⟨C, hC, hMain⟩ :=
    exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds_of_mild_uniform S hκ hκ'
  refine ⟨C, hC, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv
  obtain ⟨T, U, f, J, _W, hU₀, hU, hMild, _⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ' hT₀ hT₁ hB hu₀
  obtain ⟨u, W, G, JG, A, D, H, X, _, h⟩ :=
    hMain hT₀ hT₁ hB hq hu₀ hv T U f J hU₀ hU hMild
  exact ⟨T, u, W, G, JG, A, D, H, X, h⟩

/-- The actual rough remainder force bounds use the running jet norm on each shorter time
interval. -/
theorem exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds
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
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)),
          let M := X ⟨t, ht.1.le, ht.2⟩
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
  obtain ⟨C, hC, hForce⟩ :=
    exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds_uniform S hκ hκ'
  exact ⟨C, hC, hForce hT₀ hT₁ hB hq hu₀ hv⟩


end YangMillsGlobal

end
