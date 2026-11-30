/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundForceGraph

/-! # The covariant remainder of the rough background mild solution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Pointwise Topology

namespace YangMillsGlobal

section BackgroundDifference

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem unweight_apply_weight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (v : E) {s p q : ℝ} (hs : 0 < s) :
    s ^ (-(p + q)) • (s ^ p • A (s ^ q • v)) = A v := by
  rw [map_smul, smul_smul, smul_smul, ← Real.rpow_add hs, ← Real.rpow_add hs,
    show -(p + q) + p + q = 0 by ring, Real.rpow_zero, one_smul]

/-- The covariant remainder construction for an arbitrary actual flat-mild first-jet history
`(U, f, J)` on `[0, T]`: the trace `W`, the force graph and the Duhamel identity. -/
theorem exists_backgroundDeturck_roughRemainder_of_mild (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v)
    (T : Ioc (0 : ℝ) T₀)
    (U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)))
    (f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t))
    (hMild : ∀ s : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
      let z : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property.1.le, s.property.2⟩
      ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x = backgroundFlatForcing S (B s) (J z).1.1 x ∧
      (J z).1.1 x = heatFlow s u₀ x +
        (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f s).1.1 x) :
    ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ P : Fin 2 → C(Ioc (0 : ℝ) (T : ℝ), torusC1Submodule (OneFormVal 𝔤)),
        (∀ s : ℝ, u s = (J (projIcc 0 (T : ℝ) T.property.1.le s)).1.1) ∧
        (∀ i (s : Ioc (0 : ℝ) (T : ℝ)), (P i s).1.1 =
          torusFirstJetPartialCLM i (J (projIcc 0 (T : ℝ) T.property.1.le s))) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc 0 (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y) := by
  let E := OneFormVal 𝔤
  have hT : 0 ≤ (T : ℝ) := T.property.1.le
  have hT' : (T : ℝ) ≤ 1 := T.property.2.trans hT₁
  let γ := κ / 2
  let β := γ + 1 / 2
  let b := κ + 1 / 2
  have hb : b < 1 := by dsimp only [b]; linarith only [hκ']
  have hγ₀ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hβ₀ : 0 ≤ β := by dsimp only [β]; positivity
  have hb' : b = γ + β := by dsimp only [b, γ, β]; ring
  let I := Icc (0 : ℝ) (T : ℝ)
  let j (s : ℝ) := J (projIcc 0 (T : ℝ) hT s)
  let u (s : ℝ) := (j s).1.1
  let F := roughHeatUnweight hT b f
  have hJc := continuous_roughMildFirstJet U J hU
  have hJ (s : Ioc (0 : ℝ) (T : ℝ)) (x : Torus2) :
      (J ⟨s, s.property.1.le, s.property.2⟩).1.1 x =
        heatFlow s u₀ x + (roughFlatJetDuhamel hT b f s).1.1 x := (hMild s x).2
  obtain ⟨R, hR₀, hR⟩ := exists_roughFlatDuhamel_valuePath hT hT' hb f
  obtain ⟨W, hTrace, hTrace₀, hRepR⟩ :=
    exists_contNegHolderOn_flatHeatTrace_add_correction hκ hT hT' hu₀ R hR₀
  have hRep (t : Ioc (0 : ℝ) (T : ℝ)) :
      IsRepresentedBy (W t) (J ⟨t, t.property.1.le, t.property.2⟩).1.1 := by
    have hEq : (J ⟨t, t.property.1.le, t.property.2⟩).1.1 =
        (fun x => heatFlow t u₀ x + R ⟨t, t.property.1.le, t.property.2⟩ x) := by
      funext x
      rw [hJ t x, hR]
    rw [hEq]
    exact hRepR t
  have hF (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      F s x = backgroundFlatForcing S (B s) (u s) x := by
    have hs' := Ioc_subset_Icc_self hs
    change (s ^ (-b) • IccExtend hT f s) x = backgroundFlatForcing S (B s) (j s).1.1 x
    rw [IccExtend_of_mem hT f hs']
    dsimp only [j]
    rw [projIcc_of_mem hT hs']
    exact (hMild ⟨s, hs⟩ x).1
  obtain ⟨A, Q, hA, hQ, hAQ⟩ :=
    exists_backgroundDriftPotentialFirstJets S hT hT₀ T.property.2 hB J hJc
  have hDrift (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) :
      F s = (∑ k, torusFieldApply (A k s).1.1 (torusFirstJetPartialCLM k (j s))) + (Q s).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [hF s hs x, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, (hAQ s hs x).2]
    apply congrArg (fun y : E => y + backgroundPotentialField S (B s) (u s) x)
    apply Finset.sum_congr rfl
    intro k _
    change backgroundDriftField S (B s) (u s) k x (torusPartial k (u s) x) =
      (A k s).1.1 x (torusFirstJetPartialCLM k (j s) x)
    rw [(hAQ s hs x).1 k, torusFirstJetPartialCLM_apply]
  obtain ⟨P, hP⟩ := exists_roughMildFirstJetPartials_positive hκ hT hT' hb hu₀ f J
    hJc hJ A Q hA hQ hDrift
  obtain ⟨Δ, _, hU₂, hLap, hTime⟩ :=
    exists_roughMildFirstJet_classical hκ hT hT' hb hu₀ f J hJ P hP
  have hBsl := hB.1.mono (Set.prod_mono (Icc_subset_Icc_right T.property.2) Subset.rfl)
  let act := S.bracket.toContinuousBilinearMap
  have hDr (k : Fin 2) := (contDiffOn_covLapCurvFirstOrder_lift act hBsl k).of_le
    (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hPot := contDiffOn_covLapCurvZerothOrder_lift S act T.property.1 (m := 1)
    (hBsl.of_le (by simp))
  let D (k : Fin 2) := torusC1SlabValue (torusC1SlabOfContDiffOn T.property.1
    (f := fun s => covLapCurvFirstOrder act (B s) k) (hDr k))
  let d := torusC1SlabValue (torusC1SlabOfContDiffOn T.property.1
    (f := fun s => covLapCurvZerothOrder S act (B s)) hPot)
  let Z (k : Fin 2) (s : I) : C(Torus2, E) := ⟨fun x => (U s).2 x (Pi.single k 1),
    (ContinuousLinearMap.apply ℝ E (Pi.single k 1)).continuous.comp (U s).2.continuous⟩
  have hZ (k : Fin 2) : Continuous (Z k) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)).continuous.comp
        (continuous_eval.comp ((U.continuous.snd.comp continuous_fst).prodMk continuous_snd)))
  let l (s : I) : C(Torus2, E) := (∑ k, (s : ℝ) ^ γ • torusFieldApply (D k s) (Z k s)) +
    (s : ℝ) ^ β • torusFieldApply (d s) (U s).1
  have hl : Continuous l := by
    apply Continuous.add
    · apply continuous_finsetSum
      intro k _
      exact ((Real.continuous_rpow_const hγ₀).comp continuous_subtype_val).smul
        (continuous_joint_torusFieldApply.comp ((D k).continuous.prodMk (hZ k)))
    · exact ((Real.continuous_rpow_const hβ₀).comp continuous_subtype_val).smul
        (continuous_joint_torusFieldApply.comp (d.continuous.prodMk U.continuous.fst))
  let L : C(I, C(Torus2, E)) := ⟨l, hl⟩
  let G := roughHeatUnweight hT b (f - L)
  have hG : ContinuousOn G (Ioc 0 (T : ℝ)) :=
    (continuousOn_id.rpow_const (fun _ (hs : _ ∈ Ioc 0 (T : ℝ)) => Or.inl hs.1.ne')).smul
      ((f - L).continuous.Icc_extend' (h := hT)).continuousOn
  have hGI : IntervalIntegrable (fun s => ‖G s‖) volume 0 (T : ℝ) := by
    have hMajor : IntervalIntegrable (fun s : ℝ => ‖f - L‖ * s ^ (-b)) volume 0 (T : ℝ) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -b) (by linarith only [hb])).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.1.le] at hMajor ⊢
    apply hMajor.mono' ((hG.norm.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    refine Eventually.of_forall fun s hs => ?_
    change ‖‖s ^ (-b) • IccExtend hT (f - L) s‖‖ ≤ ‖f - L‖ * s ^ (-b)
    rw [Real.norm_of_nonneg (norm_nonneg _), IccExtend_of_mem hT (f - L) (Ioo_subset_Icc_self hs),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm ‖f - L‖]
    exact mul_le_mul_of_nonneg_left ((f - L).norm_coe_le_norm _) (Real.rpow_nonneg hs.1.le _)
  have hLower (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      Δ s x + (s ^ (-b) • L ⟨s, Ioc_subset_Icc_self hs⟩) x =
        covLapCurv S S.bracket (B s) (u s) x := by
    let z : I := ⟨s, Ioc_subset_Icc_self hs⟩
    have hz : j s = J z := congrArg J (projIcc_of_mem hT z.property)
    have hD (k : Fin 2) : D k z x = covLapCurvFirstOrder act (B s) k x := by
      dsimp only [D]
      rw [torusC1SlabValue_apply]
      exact torusC1SlabOfContDiffOn_apply _
        (f := fun s => covLapCurvFirstOrder act (B s) k) (hDr k) z x
    have hd : d z x = covLapCurvZerothOrder S act (B s) x := by
      dsimp only [d]
      rw [torusC1SlabValue_apply]
      exact torusC1SlabOfContDiffOn_apply _
        (f := fun s => covLapCurvZerothOrder S act (B s)) hPot z x
    have hEval (k : Fin 2) : Z k z x = s ^ β • torusPartial k (u s) x := by
      change (U z).2 x (Pi.single k 1) = _
      rw [hU z]
      change s ^ β • (J z).1.2 x (Pi.single k 1) = _
      rw [← hz, ← torusPartial_eq_torusC1Submodule_snd]
    have hV : (U z).1 x = s ^ γ • u s x := by
      rw [hU z]
      change s ^ γ • (J z).1.1 x = _
      rw [← hz]
    have hSum : (s ^ (-b) • L z) x =
        (∑ k, D k z x (torusPartial k (u s) x)) + d z x (u s x) := by
      change (s ^ (-b) • l z) x = _
      simp only [l, smul_add, Finset.smul_sum, ContinuousMap.add_apply, ContinuousMap.sum_apply,
        ContinuousMap.smul_apply]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        change s ^ (-b) • (s ^ γ • D k z x (Z k z x)) = _
        rw [hEval, hb', unweight_apply_weight _ _ hs.1]
      · change s ^ (-b) • (s ^ β • d z x ((U z).1 x)) = _
        rw [hV, hb', add_comm γ β, unweight_apply_weight _ _ hs.1]
    rw [hLap s hs, hSum, hd]
    simp only [hD]
    have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = S.bracket := by
      ext X Y
      exact S.bracket.toContinuousBilinearMap_apply X Y
    have h := covLapCurv_eq_sum_torusPartial_add S act
      (contDiff_torusLift_slice (hBsl.of_le (by simp)) z.property) (hU₂ s hs) x
    rw [hAct, Finset.sum_add_distrib, add_assoc] at h
    exact h.symm
  have hGdef (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      G s x = F s x - (s ^ (-b) • L ⟨s, Ioc_subset_Icc_self hs⟩) x := by
    have hs' := Ioc_subset_Icc_self hs
    change (s ^ (-b) • IccExtend hT (f - L) s) x = (s ^ (-b) • IccExtend hT f s) x - _
    rw [IccExtend_of_mem hT (f - L) hs', IccExtend_of_mem hT f hs', ContinuousMap.sub_apply,
      smul_sub, ContinuousMap.sub_apply]
  have hGval (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      G s x = backgroundDeturckForce S (B s) (u s) x := by
    rw [hGdef s hs, hF s hs]
    have h := flatLap_add_backgroundFlatForcing_eq S
      (contDiff_torusLift_slice (hBsl.of_le (by simp)) (Ioc_subset_Icc_self hs))
      (hU₂ s hs) x
    rw [← hLower s hs, hLap s hs] at h
    change flatLap (u s) x + _ = flatLap (u s) x + _ + _ at h
    rw [add_assoc] at h
    exact sub_eq_iff_eq_add.mpr ((add_left_cancel h).trans (add_comm _ _))
  have hEq (s : ℝ) (hs : s ∈ Ioo 0 (T : ℝ)) : ∃ P' : C(Torus2, E),
      HasDerivAt u (P' + G s) s ∧ ∀ x, P' x = covLapCurv S S.bracket (B s) (u s) x := by
    have hs' := Ioo_subset_Ioc_self hs
    refine ⟨Δ s + F s - G s, ?_, ?_⟩
    · rw [sub_add_cancel]
      exact (hTime s hs').hasDerivAt (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self)
    · intro x
      rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, hGdef s hs' x,
        add_sub_assoc, sub_sub_cancel, hLower s hs' x]
  have hRep' (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) : IsRepresentedBy (W s) (u s) := by
    dsimp only [u, j]
    rw [projIcc_of_mem hT (Ioc_subset_Icc_self hs)]
    exact hRep ⟨s, hs⟩
  obtain ⟨JG, hJG, hM⟩ := exists_roughMildBackgroundForceGraph_positive S hκ
    T.property.1 T.property.2 hT' hb hB hu₀ f J hJc hJ hF
  have hJG' (s : Ioc (0 : ℝ) (T : ℝ)) : (JG s).1.1 = G s :=
    ContinuousMap.ext fun x => (hJG s x).trans (hGval s s.property x).symm
  refine ⟨u, W, G, JG, P, fun _ => rfl, hP, hTrace, hTrace₀, hG, hGI, hJG', hGval, hM,
    fun s hs => ⟨hRep' s hs, hU₂ s hs, ?_⟩⟩
  intro x
  have h := backgroundDeturck_remainder_eq_covariantDuhamel S hκ (by linarith only [hκ'])
    T.property.1 T.property.2 hB hq hv u G
    (fun r hr => (hTime r hr).continuousWithinAt) hG hGI W hTrace hTrace₀ hRep'
    hU₂ hEq hGval hs x
  rw [h]
  apply intervalIntegral.integral_congr_Ioo_of_le hs.1.le
  intro r hr
  have hr' : r ∈ Ioc (0 : ℝ) (T : ℝ) := ⟨hr.1, hr.2.le.trans hs.2⟩
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg (q r y s x) (hGval r hr' y).symm

/-- The actual covariant remainder with the weighted flat first jet and
continuous first-jet paths for the coordinate derivatives of the same perturbation. -/
theorem exists_backgroundDeturck_roughRemainder_withWeightedJet (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v) :
    ∃ T : Ioc (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)),
      ∃ f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)),
      ∃ J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤),
      ∃ P : Fin 2 → C(Ioc (0 : ℝ) (T : ℝ), torusC1Submodule (OneFormVal 𝔤)),
        U ⟨0, le_rfl, T.property.1.le⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t)) ∧
        (∀ s : ℝ, u s = (J (projIcc 0 (T : ℝ) T.property.1.le s)).1.1) ∧
        (∀ i (s : Ioc (0 : ℝ) (T : ℝ)), (P i s).1.1 =
          torusFirstJetPartialCLM i (J (projIcc 0 (T : ℝ) T.property.1.le s))) ∧
        (∀ s : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let z : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property.1.le, s.property.2⟩
          ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x = backgroundFlatForcing S (B s) (J z).1.1 x ∧
          (J z).1.1 x = heatFlow s u₀ x +
            (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f s).1.1 x) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc 0 (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        ∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y) := by
  obtain ⟨T, U, f, J, _, hU₀, hU, hMild, -, -, -⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ' hT₀ hT₁ hB hu₀
  obtain ⟨u, W, G, JG, P, hu, hP, hTrace, hTrace₀, hG, hGI, hJG, hGval, hM, hRem⟩ :=
    exists_backgroundDeturck_roughRemainder_of_mild S hκ hκ' hT₀ hT₁ hB hq hu₀ hv
      T U f J hU hMild
  exact ⟨T, u, W, G, JG, U, f, J, P, hU₀, hU, hu, hP, hMild, hTrace, hTrace₀,
    hG, hGI, hJG, hGval, hM, hRem⟩

/-- The covariant Duhamel remainder with its actual spatial force graph. -/
theorem exists_backgroundDeturck_roughRemainder_withForceGraph (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v) :
    ∃ T ∈ Ioc (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
        IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 T) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc 0 T, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y) := by
  obtain ⟨T, u, W, G, JG, _, _, _, _, _, _, _, _, _, hTrace, hTrace₀, hG, hGI,
      hJG, hGval, hM, hRemainder⟩ :=
    exists_backgroundDeturck_roughRemainder_withWeightedJet S hκ hκ' hT₀ hT₁ hB hq hu₀ hv
  exact ⟨T, T.property, u, W, G, JG, hTrace, hTrace₀, hG, hGI, hJG, hGval, hM, hRemainder⟩

/-- The nonlinear covariant Duhamel remainder for the constructed rough background. -/
theorem exists_backgroundDeturck_roughRemainder (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v) :
    ∃ T ∈ Ioc (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
        IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧
          ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (u t) ∧
            ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
              u t x - v t x = ∫ s in 0..t, ∫ y,
                q s y t x (backgroundDeturckForce S (B s) (u s) y) := by
  obtain ⟨T, hT, u, W, G, JG, hW, hW₀, _, _, _, hG, _, hR⟩ :=
    exists_backgroundDeturck_roughRemainder_withForceGraph S hκ hκ' hT₀ hT₁ hB hq hu₀ hv
  refine ⟨T, hT, u, W, hW, hW₀, fun t ht => ?_⟩
  obtain ⟨hRep, hCont, hEq⟩ := hR t ht
  refine ⟨hRep, hCont, fun x => ?_⟩
  rw [hEq x]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
  intro s hs
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg (q s y t x) (hG s ⟨hs.1, hs.2.le.trans ht.2⟩ y)

end BackgroundDifference

end YangMillsGlobal

end
