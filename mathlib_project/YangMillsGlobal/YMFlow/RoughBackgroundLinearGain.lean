/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity

import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Inhomogeneous positive-time first-jet gain -/

public section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance linearGainEndGroup :
    NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance linearGainEndSpace :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance linearGainDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance linearGainDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance linearGainDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance linearGainDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance linearGainJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance linearGainJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance linearGainFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance

noncomputable local instance linearGainFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance linearGainFieldsPathGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance linearGainFieldsPathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance linearGainValueSpace :
    NormedSpace ℝ C(Torus2, E) := inferInstance

noncomputable local instance linearGainValuePathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance

omit [CompleteSpace E] in
private theorem exists_slabJetLinearDrift {T M : ℝ} (hM : 0 ≤ M)
    (A : Fin 2 → C(Icc (0 : ℝ) T × Torus2, E →L[ℝ] E))
    (hA : ∀ j t x, ‖A j (t, x)‖ ≤ M) :
    ∃ N : C(Icc (0 : ℝ) T × TorusJetFields E, C(Torus2, E)),
      (∀ t, N (t, 0) = 0) ∧
      (∀ t u v, ‖N (t, u) - N (t, v)‖ ≤ (2 * M) * ‖u - v‖) ∧
      ∀ t z x, N (t, z) x = ∑ j, A j (t, x) (z.2 x (Pi.single j 1)) := by
  let I := Icc (0 : ℝ) T
  let Y := TorusJetFields E
  let D := (I × Y) × Torus2
  let e (j : Fin 2) : Fin 2 → ℝ := Pi.single j 1
  let φ (p : I × Y) (x : Torus2) := ∑ j, A j (p.1, x) (p.2.2 x (e j))
  have hTerm (j : Fin 2) : Continuous (fun p : D =>
      A j (p.1.1, p.2) (p.1.2.2 p.2 (e j))) := by
    have hA' : Continuous (fun p : D => A j (p.1.1, p.2)) :=
      (A j).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hG : Continuous (fun p : D => p.1.2.2 p.2) :=
      continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
    exact hA'.clm_apply (hG.clm_apply continuous_const)
  have hφ : Continuous (Function.uncurry φ) := by
    change Continuous (fun p : D => ∑ j, A j (p.1.1, p.2) (p.1.2.2 p.2 (e j)))
    simp only [Fin.sum_univ_two]
    exact (hTerm 0).add (hTerm 1)
  let N₀ (p : I × Y) : C(Torus2, E) :=
    ⟨φ p, hφ.comp (continuous_const.prodMk continuous_id)⟩
  let N : C(I × Y, C(Torus2, E)) :=
    ⟨N₀, ContinuousMap.continuous_of_continuous_uncurry N₀ hφ⟩
  have hEval (t : I) (z : Y) (x : Torus2) : N (t, z) x = ∑ j, A j (t, x) (z.2 x (e j)) := rfl
  refine ⟨N, ?_, ?_, hEval⟩
  · intro t
    apply ContinuousMap.ext
    intro x
    simp only [hEval, Prod.snd_zero, ContinuousMap.zero_apply, zero_apply, map_zero,
      Finset.sum_const_zero]
  · intro t u v
    have hSub : N (t, u) - N (t, v) = N (t, u - v) := by
      apply ContinuousMap.ext
      intro x
      simp only [ContinuousMap.sub_apply, hEval, Prod.snd_sub, sub_apply, map_sub,
        Finset.sum_sub_distrib]
    rw [hSub]
    generalize hZ : u - v = z
    apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg z))).2
    intro x
    have hTermNorm (j : Fin 2) : ‖A j (t, x) (z.2 x (e j))‖ ≤ M * ‖z‖ := by
      have hDir : ‖e j‖ = 1 := by
        change ‖(Pi.single j 1 : Fin 2 → ℝ)‖ = 1
        rw [Pi.norm_single, norm_one]
      have hEvalDir : ‖z.2 x (e j)‖ ≤ ‖z‖ :=
        ((z.2 x).le_opNorm (e j)).trans (by
          rw [hDir, mul_one]
          exact (z.2.norm_coe_le_norm x).trans (le_max_right ..))
      exact ((A j (t, x)).le_opNorm _).trans
        (mul_le_mul (hA j t x) hEvalDir (norm_nonneg _) hM)
    rw [hEval]
    calc
      _ ≤ ∑ j, ‖A j (t, x) (z.2 x (e j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, M * ‖z‖ := Finset.sum_le_sum fun j _ => hTermNorm j
      _ = _ := by simp only [Fin.sum_univ_two]; ring

private theorem exists_small_rpow_half {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, C * t ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, C * δ ^ (1 / 2 : ℝ) < 1 / 2 := by
    have hc := ((Real.continuous_rpow_const (show 0 ≤ (1 / 2 : ℝ) by norm_num)).const_mul C)
    have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at hl
    exact hl.eventually_lt_const (by norm_num)
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδI, hδ₀⟩ := (hI.and hδ).exists
  refine ⟨δ, hδI, fun t ht => ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)) hC).trans hδ₀.le

/-- The short-slab inhomogeneous drift equation has a weighted first-jet
mild solution from arbitrary continuous data. The source is only continuous
in the spatial value norm, and the admissible slab length depends on the
uniform bound on the drift, independently of the source and initial datum. -/
theorem exists_weightedLinearDriftMild_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (A : Fin 2 → C(Icc (0 : ℝ) T × Torus2, E →L[ℝ] E)),
      (∀ j t x, ‖A j (t, x)‖ ≤ M) →
      ∀ (g : C(Torus2, E)) (G : C(Icc (0 : ℝ) T, C(Torus2, E))),
      ∃ U : C(Icc (0 : ℝ) T, TorusJetFields E),
      ∃ f : C(Icc (0 : ℝ) T, C(Torus2, E)),
      ∃ J : Icc (0 : ℝ) T → torusC1Submodule E,
        U ⟨0, le_rfl, hT⟩ = (g, 0) ∧
        ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
          U t = roughJetWeight 0 t (J t) ∧
          J t = flatHeatSmoothing E t g + roughFlatJetDuhamel hT (1 / 2) f t ∧
          ∀ x, roughHeatUnweight hT (1 / 2) f t x =
            (∑ j, A j (t, x) (torusFirstJetPartialCLM j (J t) x)) + G t x := by
  obtain ⟨C, hC, hQ⟩ := exists_roughFlatJetDuhamelCLM (E := E)
    0 (1 / 2) le_rfl (by norm_num)
  obtain ⟨δ, hδ, hδsmall⟩ := exists_small_rpow_half (mul_nonneg (mul_nonneg zero_le_two hM) hC)
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ A hA g G
  have hT₁ := hTδ.trans hδ.2
  obtain ⟨Q, hQnorm, hQeq⟩ := hQ hT hT₁
  obtain ⟨N, hN₀, hNLip, hN⟩ := exists_slabJetLinearDrift hM A hA
  obtain ⟨a, ha₀, ha⟩ := exists_weighted_flatHeatFirstJet_of_continuous hT hT₁ g
  let I := Icc (0 : ℝ) T
  let W : C(I, C(Torus2, E)) :=
    ⟨fun t => (t : ℝ) ^ (1 / 2 : ℝ) • G t,
      ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).smul G.continuous⟩
  let a' := a + Q W
  have hSmall : ‖Q‖ * (2 * M) ≤ 1 / 2 := by
    have hP : 1 + (0 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hP] at hQnorm
    refine (mul_le_mul_of_nonneg_right hQnorm (mul_nonneg zero_le_two hM)).trans ?_
    rw [mul_comm _ (2 * M), ← mul_assoc]
    exact hδsmall T ⟨hT, hTδ⟩
  let R := 2 * ‖a'‖
  have hR : 0 ≤ R := mul_nonneg zero_le_two (norm_nonneg a')
  have hBall : ‖a'‖ + (‖Q‖ * (2 * M)) * R ≤ R := by
    calc
      _ ≤ ‖a'‖ + (1 / 2 : ℝ) * R :=
        add_le_add_right (mul_le_mul_of_nonneg_right hSmall hR) _
      _ = R := by dsimp only [R]; ring
  obtain ⟨U, ⟨_, hU⟩, _⟩ := existsUnique_slabMildPath_of_lipschitz hR
    (mul_nonneg zero_le_two hM) Q a' N hN₀ (fun t u v _ _ => hNLip t u v) hBall
      (hSmall.trans_lt (by norm_num))
  let f := N.comp ((ContinuousMap.id _).prodMk U) + W
  have hUEq : U = a + Q f := by
    conv_lhs => rw [hU]
    simp only [a', f, map_add]
    abel
  let J (t : I) := flatHeatSmoothing E t g + roughFlatJetDuhamel hT (1 / 2) f t
  refine ⟨U, f, J, ?_, ?_⟩
  · rw [hUEq]
    change a ⟨0, le_rfl, hT⟩ + Q f ⟨0, le_rfl, hT⟩ = _
    rw [ha₀, hQeq]
    have h0 : roughJetWeight 0 0 (roughFlatJetDuhamel hT (1 / 2) f 0) = 0 := by
      simp only [roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetWeight]
      exact Prod.ext (smul_zero _) (smul_zero _)
    rw [h0, add_zero]
  · intro t ht
    have hwt : U t = roughJetWeight 0 t (J t) := by
      conv_lhs => rw [hUEq]
      change a t + Q f t = _
      rw [ha t ht, hQeq]
      apply Prod.ext <;> change _ + _ = _ • (_ + _) <;> rw [smul_add] <;> rfl
    refine ⟨hwt, rfl, fun x => ?_⟩
    have hF : f t x = (t : ℝ) ^ (1 / 2 : ℝ) •
        ((∑ j, A j (t, x) (torusFirstJetPartialCLM j (J t) x)) + G t x) := by
      change N (t, U t) x + ((t : ℝ) ^ (1 / 2 : ℝ) • G t) x = _
      rw [hN, hwt, smul_add, Finset.smul_sum]
      simp only [roughJetWeight, zero_add, ContinuousMap.smul_apply, smul_apply, map_smul]
      rfl
    rw [roughHeatUnweight, IccExtend_val hT f t, ContinuousMap.smul_apply, hF, smul_smul,
      ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul]

omit [CompleteSpace E] in
private theorem continuous_pos_unweight_linearJet {T : ℝ}
    (U : C(Icc (0 : ℝ) T, TorusJetFields E)) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) → U t = roughJetWeight 0 t (J t)) :
    Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩) := by
  let I := Ioc (0 : ℝ) T
  let ρ (t : I) : Icc (0 : ℝ) T := ⟨t, t.property.1.le, t.property.2⟩
  have hρ : Continuous ρ := continuous_subtype_val.subtype_mk _
  have h := U.continuous.comp hρ
  have hW : Continuous (fun t : I => (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
    continuous_subtype_val.rpow_const fun t => Or.inl t.property.1.ne'
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (h.fst.prodMk (hW.smul h.snd)).congr
  intro t
  change ((U (ρ t)).1, (t : ℝ) ^ (-(1 / 2 : ℝ)) • (U (ρ t)).2) = (J (ρ t)).1
  rw [hJ (ρ t) t.property.1]
  have hρval : ((ρ t : Icc (0 : ℝ) T) : ℝ) = t := rfl
  simp only [roughJetWeight, hρval, Real.rpow_zero, one_smul, zero_add, smul_smul,
    ← Real.rpow_add t.property.1, neg_add_cancel]

private theorem flatHeatOperator_apply_drift {r : ℝ} (hr : 0 < r)
    (A : torusC1Submodule (E →L[ℝ] E)) (u : torusC1Submodule E) (j : Fin 2) :
    flatHeatOperator r (torusFieldApply A.1.1 (torusFirstJetPartialCLM j u)) =
      flatHeatEvolutionPartial j r (torusFieldApply A.1.1 u.1.1) -
      flatHeatOperator r (torusFieldApply (torusFirstJetPartialCLM j A) u.1.1) := by
  let v := torusFieldApply A.1.1 u.1.1
  have hA := contDiff_torusC1Value A
  have hu := contDiff_torusC1Value u
  have hv : ContDiff ℝ 1 (v ∘ torusProj) := hA.clm_apply hu
  have hPart : (⟨torusPartial j v, continuous_torusPartial hv j⟩ : C(Torus2, E)) =
      torusFieldApply A.1.1 (torusFirstJetPartialCLM j u) +
        torusFieldApply (torusFirstJetPartialCLM j A) u.1.1 := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hda := hA.differentiable (by norm_num) y
    have hdu := hu.differentiable (by norm_num) y
    have h := hda.hasFDerivAt.clm_apply hdu.hasFDerivAt
    change HasFDerivAt (v ∘ torusProj) _ y at h
    change torusPartial j v (torusProj y) = _
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
    simp only [ContinuousMap.add_apply, torusFieldApply, ContinuousMap.coe_mk, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    rw [torusFirstJetPartialCLM_apply, torusFirstJetPartialCLM_apply,
      torusPartial_torusProj hda, torusPartial_torusProj hdu]
  have hpos : (0 : ℝ) < Real.toNNReal r := by
    simpa only [Real.coe_toNNReal _ hr.le] using hr
  have h := flatHeatEvolution_torusPartial_eq j hpos v hv
  rw [hPart, map_add, Real.coe_toNNReal _ hr.le] at h
  change flatHeatOperator r (torusFieldApply A.1.1 (torusFirstJetPartialCLM j u)) +
    flatHeatOperator r (torusFieldApply (torusFirstJetPartialCLM j A) u.1.1) =
      flatHeatEvolutionPartial j r v at h
  rw [← h, add_sub_cancel_right]

/-- The inhomogeneous heat integrand, with the zeroth-order correction
for divergence form. -/
@[expose] noncomputable def inhomogeneousDriftIntegrand {T : ℝ} (hT : 0 ≤ T)
    (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
    (G u : C(Icc (0 : ℝ) T, C(Torus2, E))) (t s : ℝ) : C(Torus2, E) :=
  (∑ j, flatHeatEvolutionPartial j (t - s)
    (torusFieldApply (A j (projIcc 0 T hT s)).1.1 (u (projIcc 0 T hT s)))) +
  flatHeatOperator (t - s)
    (G (projIcc 0 T hT s) - ∑ j, torusFieldApply
      (torusFirstJetPartialCLM j (A j (projIcc 0 T hT s))) (u (projIcc 0 T hT s)))

/-- The inhomogeneous divergence mild integral for a first-order drift. -/
@[expose] noncomputable def inhomogeneousDriftDuhamel {T : ℝ} (hT : 0 ≤ T)
    (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
    (G u : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : ℝ) : C(Torus2, E) :=
  ∫ s in 0..t, inhomogeneousDriftIntegrand hT A G u t s

/-- There is a short-slab solution of the inhomogeneous divergence mild
equation whose spatial first-jet path is continuous at all positive times. -/
theorem exists_inhomogeneousDriftMild_with_positiveFirstJet_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E))),
      (∀ j t x, ‖(A j t).1.1 x‖ ≤ M) →
      ∀ (g : C(Torus2, E)) (G : C(Icc (0 : ℝ) T, C(Torus2, E))),
      ∃ u : C(Icc (0 : ℝ) T, C(Torus2, E)),
        (∀ t : Icc (0 : ℝ) T,
          u t = flatHeatOperator t g + inhomogeneousDriftDuhamel hT A G u t) ∧
        ∃ v : C(Ioc (0 : ℝ) T, torusC1Submodule E),
          ∀ t : Ioc (0 : ℝ) T, (v t).1.1 = u ⟨t, t.property.1.le, t.property.2⟩ := by
  obtain ⟨δ, hδ, hExist⟩ := exists_weightedLinearDriftMild_short (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ A hA g G
  let B (j : Fin 2) := torusC1SlabCoefficientValue (A j)
  have hB (j : Fin 2) (t : Icc (0 : ℝ) T) (x : Torus2) : B j (t, x) = (A j t).1.1 x :=
    torusC1SlabCoefficientValue_apply (A j) t x
  obtain ⟨U, f, J, hU₀, hU⟩ := hExist hT hTδ B (fun j t x => by rw [hB]; exact hA j t x) g G
  let I := Icc (0 : ℝ) T
  let u : C(I, C(Torus2, E)) := ⟨fun t => (U t).1, U.continuous.fst⟩
  have hVal (t : I) (ht : 0 < (t : ℝ)) : u t = (J t).1.1 := by
    change (U t).1 = _
    rw [(hU t ht).1, roughJetWeight, Real.rpow_zero, one_smul]
  have hForce (s : I) (hs : 0 < (s : ℝ)) : roughHeatUnweight hT (1 / 2) f s =
      (∑ j, torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM j (J s))) + G s := by
    apply ContinuousMap.ext
    intro x
    rw [(hU s hs).2.2 x]
    simp only [hB, ContinuousMap.add_apply, ContinuousMap.sum_apply, torusFieldApply,
      ContinuousMap.coe_mk]
  refine ⟨u, ?_, ⟨fun t => J ⟨t, t.property.1.le, t.property.2⟩,
    continuous_pos_unweight_linearJet U J (fun t ht => (hU t ht).1)⟩,
    fun t => (hVal ⟨t, t.property.1.le, t.property.2⟩ t.property.1).symm⟩
  intro t
  rcases t.property.1.eq_or_lt with ht₀ | ht
  · have e : t = ⟨0, le_rfl, hT⟩ := Subtype.ext ht₀.symm
    rw [e]
    change (U ⟨0, le_rfl, hT⟩).1 = flatHeatOperator 0 g + inhomogeneousDriftDuhamel hT A G u 0
    rw [hU₀, flatHeatOperator_zero, ContinuousLinearMap.id_apply,
      inhomogeneousDriftDuhamel, intervalIntegral.integral_same, add_zero]
  · rw [hVal t ht, (hU t ht).2.1]
    change (flatHeatSmoothing E t g).1.1 + (roughFlatJetDuhamel hT (1 / 2) f t).1.1 = _
    rw [flatHeatSmoothing_value ht, roughFlatJetDuhamel_value_eq_integral hT (hTδ.trans hδ.2)
      (by norm_num) f ⟨ht, t.property.2⟩]
    rw [inhomogeneousDriftDuhamel]
    apply congrArg (fun w : C(Torus2, E) => flatHeatOperator t g + w)
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro s hs
    let q : I := ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩
    have hq : projIcc 0 T hT s = q := projIcc_of_mem hT q.property
    have hd : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    simp only [inhomogeneousDriftIntegrand]
    rw [hForce q hs.1, hq, hVal q hs.1, map_add, map_sum]
    simp only [flatHeatOperator_apply_drift hd, Finset.sum_sub_distrib, map_sub, map_sum]
    abel

omit [CompleteSpace E] in
/-- Pointwise operator application is continuous in both fields in the
supremum norm. -/
theorem continuous_joint_torusFieldApply :
    Continuous (fun q : C(Torus2, E →L[ℝ] E) × C(Torus2, E) => torusFieldApply q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := (C(Torus2, E →L[ℝ] E) × C(Torus2, E)) × Torus2
  have hA : Continuous (fun p : X => p.1.1 p.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hu : Continuous (fun p : X => p.1.2 p.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact hA.clm_apply hu

omit [CompleteSpace E] in
private theorem norm_torusFieldApply_le_of_bound {M : ℝ} (hM : 0 ≤ M)
    (A : C(Torus2, E →L[ℝ] E)) (hA : ∀ x, ‖A x‖ ≤ M) (u : C(Torus2, E)) :
    ‖torusFieldApply A u‖ ≤ M * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg u))).2
  intro x
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul (hA x) (u.norm_coe_le_norm x) (norm_nonneg _) hM)

private theorem continuousOn_inhomogeneousDriftIntegrand {T t : ℝ} (hT : 0 ≤ T)
    (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
    (G u : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ContinuousOn (inhomogeneousDriftIntegrand hT A G u t) (Ioo 0 t) := by
  let J (j : Fin 2) := IccExtend hT (A j)
  let H := IccExtend hT G
  let W := IccExtend hT u
  have hJ (j : Fin 2) : Continuous (J j) := (A j).continuous.Icc_extend'
  have hH : Continuous H := G.continuous.Icc_extend'
  have hW : Continuous W := u.continuous.Icc_extend'
  have hB (j : Fin 2) : Continuous (fun s => torusFieldApply (J j s).1.1 (W s)) := by
    have h := (torusC1ValueCLM (E := E →L[ℝ] E)).continuous.comp (hJ j)
    exact continuous_joint_torusFieldApply.comp
      ((h.congr fun s => torusC1ValueCLM_apply (J j s)).prodMk hW)
  have hC (j : Fin 2) : Continuous (fun s => torusFieldApply
      (torusFirstJetPartialCLM j (J j s)) (W s)) :=
    continuous_joint_torusFieldApply.comp
      (((torusFirstJetPartialCLM j).continuous.comp (hJ j)).prodMk hW)
  have hC0 : Continuous (fun s => H s - ∑ j, torusFieldApply
      (torusFirstJetPartialCLM j (J j s)) (W s)) := by
    simp only [Fin.sum_univ_two]
    exact hH.sub ((hC 0).add (hC 1))
  have hLag0 : Continuous (fun s : ℝ => Real.toNNReal (t - s)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hF₀ : Continuous (fun s : ℝ => flatHeatOperator (t - s)
      (H s - ∑ j, torusFieldApply (torusFirstJetPartialCLM j (J j s)) (W s))) :=
    continuous_flatHeatEvolution_apply.comp (hLag0.prodMk hC0)
  have hF₁ (j : Fin 2) : ContinuousOn (fun s : ℝ => flatHeatEvolutionPartial j (t - s)
      (torusFieldApply (J j s).1.1 (W s))) (Ioo 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hLag : Continuous (fun s : Ioo (0 : ℝ) t => t - (s : ℝ)) :=
      continuous_const.sub continuous_subtype_val
    exact (continuous_flatHeatEvolutionPartial_apply j).comp
      ((hLag.subtype_mk (fun s => sub_pos.mpr s.property.2)).prodMk
        ((hB j).comp continuous_subtype_val))
  change ContinuousOn (fun s : ℝ =>
    (∑ j, flatHeatEvolutionPartial j (t - s) (torusFieldApply (J j s).1.1 (W s))) +
      flatHeatOperator (t - s)
        (H s - ∑ j, torusFieldApply (torusFirstJetPartialCLM j (J j s)) (W s))) (Ioo 0 t)
  simp only [Fin.sum_univ_two]
  exact ((hF₁ 0).add (hF₁ 1)).add (by simpa only [Fin.sum_univ_two] using hF₀.continuousOn)

private theorem exists_norm_inhomogeneousDriftDuhamel_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M T : ℝ}, 0 ≤ M → ∀ (hT : 0 ≤ T), T ≤ 1 →
      ∀ (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E))),
      (∀ j t x, ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M) →
      ∀ (G u : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : Icc (0 : ℝ) T),
        IntervalIntegrable (inhomogeneousDriftIntegrand hT A G u t) volume 0 t ∧
        ‖inhomogeneousDriftDuhamel hT A G u t‖ ≤ C * (M * ‖u‖ + ‖G‖) * t.val ^ (1 / 2 : ℝ) := by
  choose K hK hBound using fun j : Fin 2 => exists_norm_flatHeatEvolutionPartial_le (E := E) j
  let P := max (K 0) (K 1)
  have hP : 0 ≤ P := (hK 0).trans (le_max_left ..)
  have hPK (j : Fin 2) : K j ≤ P := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨B, hB, hBnd⟩ := exists_norm_volterraIntegral_le (a := (1 / 2 : ℝ)) (b := 0)
    (by norm_num) zero_lt_one
  let C := (2 * (P + 1)) * B
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg zero_le_two (add_nonneg hP zero_le_one)) hB
  refine ⟨C, hC, ?_⟩
  intro M T hM hT hT₁ A hA G u t
  rcases t.property.1.eq_or_lt with ht₀ | ht
  · rw [← ht₀]
    simp only [inhomogeneousDriftDuhamel, intervalIntegral.integral_same, norm_zero,
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, le_refl, and_true]
    exact IntervalIntegrable.refl
  let L := 2 * (P + 1) * (M * ‖u‖ + ‖G‖)
  have hc := continuousOn_inhomogeneousDriftIntegrand (t := (t : ℝ)) hT A G u
  have hb (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) :
      ‖inhomogeneousDriftIntegrand hT A G u t s‖ ≤
        L * (s ^ (-(0 : ℝ)) * ((t : ℝ) - s) ^ (-(1 / 2 : ℝ))) := by
    let q := projIcc 0 T hT s
    let d := (t : ℝ) - s
    have hd : 0 < d := sub_pos.mpr hs.2
    have hd₁ : d ≤ 1 := (sub_le_self _ hs.1.le).trans (t.property.2.trans hT₁)
    let w := d ^ (-(1 / 2 : ℝ))
    have hw : 1 ≤ w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by norm_num)
    have hDeriv (j : Fin 2) :
        ‖torusFieldApply (torusFirstJetPartialCLM j (A j q)) (u q)‖ ≤ M * ‖u‖ :=
      (norm_torusFieldApply_le_of_bound hM _ (fun x => (hA j q x).2) _).trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm q) hM)
    have hPart (j : Fin 2) : ‖flatHeatEvolutionPartial j d
        (torusFieldApply (A j q).1.1 (u q))‖ ≤ (P * w) * (M * ‖u‖) := by
      refine ((flatHeatEvolutionPartial (E := E) j d).le_opNorm
        (torusFieldApply (A j q).1.1 (u q))).trans ?_
      apply mul_le_mul
      · exact (hBound j d hd).trans (mul_le_mul_of_nonneg_right (hPK j) (zero_le_one.trans hw))
      · exact (norm_torusFieldApply_le_of_bound hM _ (fun x => (hA j q x).1) _).trans
          (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm q) hM)
      · exact norm_nonneg _
      · exact mul_nonneg hP (zero_le_one.trans hw)
    have hSum : ‖∑ j, torusFieldApply (torusFirstJetPartialCLM j (A j q)) (u q)‖ ≤
        2 * (M * ‖u‖) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fin.sum_univ_two, two_mul]
      exact add_le_add (hDeriv 0) (hDeriv 1)
    have h0 : ‖flatHeatOperator d
        (G q - ∑ j, torusFieldApply (torusFirstJetPartialCLM j (A j q)) (u q))‖ ≤
        ‖G‖ + 2 * (M * ‖u‖) :=
      ((flatHeatOperator (E := E) d).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one (E := E) d)).trans
          ((norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm q) hSum)))
    change ‖(∑ j, flatHeatEvolutionPartial j d (torusFieldApply (A j q).1.1 (u q))) +
      flatHeatOperator d (G q - ∑ j, torusFieldApply (torusFirstJetPartialCLM j (A j q)) (u q))‖ ≤ _
    have h1 : ‖∑ j, flatHeatEvolutionPartial j d (torusFieldApply (A j q).1.1 (u q))‖ ≤
        2 * ((P * w) * (M * ‖u‖)) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fin.sum_univ_two, two_mul]
      exact add_le_add (hPart 0) (hPart 1)
    rw [neg_zero, Real.rpow_zero, one_mul]
    change _ ≤ L * w
    calc
      _ ≤ 2 * ((P * w) * (M * ‖u‖)) + (‖G‖ + 2 * (M * ‖u‖)) :=
        (norm_add_le _ _).trans (add_le_add h1 h0)
      _ ≤ 2 * ((P * w) * (M * ‖u‖)) + w * (‖G‖ + 2 * (M * ‖u‖)) :=
        add_le_add_right
          (le_mul_of_one_le_left
            (add_nonneg (norm_nonneg G) (mul_nonneg zero_le_two (mul_nonneg hM (norm_nonneg u))))
            hw) _
      _ = (2 * (P + 1) * (M * ‖u‖) + 1 * ‖G‖) * w := by ring
      _ ≤ _ := by
        dsimp only [L]
        rw [mul_add (2 * (P + 1)) (M * ‖u‖) ‖G‖]
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hw)
        have hCoeff : (1 : ℝ) ≤ 2 * (P + 1) := by linarith only [hP]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg G))
  obtain ⟨hI, hNorm⟩ := hBnd ht hc hb
  refine ⟨hI, hNorm.trans_eq ?_⟩
  have he : (1 : ℝ) - 1 / 2 - 0 = 1 / 2 := by norm_num
  rw [he]
  dsimp only [L, C]
  ring

omit [CompleteSpace E] in
private theorem torusFieldApply_sub (A : C(Torus2, E →L[ℝ] E)) (u v : C(Torus2, E)) :
    torusFieldApply A (u - v) = torusFieldApply A u - torusFieldApply A v := by
  apply ContinuousMap.ext
  intro x
  simp only [torusFieldApply, ContinuousMap.coe_mk, ContinuousMap.sub_apply, map_sub]

private theorem inhomogeneousDriftIntegrand_sub {T : ℝ} (hT : 0 ≤ T)
    (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
    (G v w : C(Icc (0 : ℝ) T, C(Torus2, E))) (t s : ℝ) :
    inhomogeneousDriftIntegrand hT A G v t s - inhomogeneousDriftIntegrand hT A G w t s =
      inhomogeneousDriftIntegrand hT A 0 (v - w) t s := by
  simp only [inhomogeneousDriftIntegrand, ContinuousMap.sub_apply, ContinuousMap.zero_apply,
    torusFieldApply_sub, map_sub, Finset.sum_sub_distrib, zero_sub, map_neg]
  abel

/-- A continuous inhomogeneous divergence mild path is unique on a slab
whose length is small in terms of the drift and its spatial divergence. -/
theorem inhomogeneousDriftMild_unique_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E))),
      (∀ j t x, ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M) →
      ∀ (g : C(Torus2, E)) (G v w : C(Icc (0 : ℝ) T, C(Torus2, E))),
        (∀ t : Icc (0 : ℝ) T, v t = flatHeatOperator t g + inhomogeneousDriftDuhamel hT A G v t) →
        (∀ t : Icc (0 : ℝ) T, w t = flatHeatOperator t g + inhomogeneousDriftDuhamel hT A G w t) →
        v = w := by
  obtain ⟨C, hC, hNorm⟩ := exists_norm_inhomogeneousDriftDuhamel_le (E := E)
  obtain ⟨δ, hδ, hSmall⟩ := exists_small_rpow_half (mul_nonneg hC hM)
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ A hA g G v w hv hw
  have hT₁ : T ≤ 1 := hTδ.trans hδ.2
  let z := v - w
  have hEq (t : Icc (0 : ℝ) T) : z t = inhomogeneousDriftDuhamel hT A 0 z t := by
    change v t - w t = _
    rw [hv t, hw t, add_sub_add_left_eq_sub]
    simp only [inhomogeneousDriftDuhamel]
    rw [← intervalIntegral.integral_sub
      (hNorm hM hT hT₁ A hA G v t).1 (hNorm hM hT hT₁ A hA G w t).1]
    apply intervalIntegral.integral_congr
    intro s _
    exact inhomogeneousDriftIntegrand_sub hT A G v w t s
  have hZ : ‖z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg z))).2
    intro t
    rw [hEq t]
    calc
      _ ≤ C * (M * ‖z‖ + ‖(0 : C(Icc (0 : ℝ) T, C(Torus2, E)))‖) * t.val ^ (1 / 2 : ℝ) :=
        (hNorm hM hT hT₁ A hA 0 z t).2
      _ = (C * M * t.val ^ (1 / 2 : ℝ)) * ‖z‖ := by rw [norm_zero, add_zero]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hSmall t ⟨t.property.1, t.property.2.trans hTδ⟩)
        (norm_nonneg z)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [hZ]) (norm_nonneg z)))

/-- A continuous solution of the inhomogeneous divergence mild equation
gains a spatial first jet strictly after its initial time. The forcing is
continuous in the value norm, and the gain holds through the right face. -/
theorem exists_positiveFirstJet_of_inhomogeneousDriftMild_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E))),
      (∀ j t x, ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M) →
      ∀ (g : C(Torus2, E)) (G w : C(Icc (0 : ℝ) T, C(Torus2, E))),
        (∀ t : Icc (0 : ℝ) T, w t = flatHeatOperator t g + inhomogeneousDriftDuhamel hT A G w t) →
        ∃ v : C(Ioc (0 : ℝ) T, torusC1Submodule E),
          ∀ t : Ioc (0 : ℝ) T, (v t).1.1 = w ⟨t, t.property.1.le, t.property.2⟩ := by
  obtain ⟨δ₀, hδ₀, hExist⟩ :=
    exists_inhomogeneousDriftMild_with_positiveFirstJet_short (E := E) M hM
  obtain ⟨δ₁, hδ₁, hUnique⟩ := inhomogeneousDriftMild_unique_short (E := E) M hM
  refine ⟨min δ₀ δ₁, ⟨lt_min hδ₀.1 hδ₁.1, (min_le_left _ _).trans hδ₀.2⟩, ?_⟩
  intro T hT hTδ A hA g G w hw
  obtain ⟨u, hu, v, hv⟩ := hExist hT (hTδ.trans (min_le_left _ _)) A
    (fun j t x => (hA j t x).1) g G
  have he := hUnique hT (hTδ.trans (min_le_right _ _)) A hA g G u w hu hw
  rw [← he]
  exact ⟨v, hv⟩

end YangMillsGlobal

end
