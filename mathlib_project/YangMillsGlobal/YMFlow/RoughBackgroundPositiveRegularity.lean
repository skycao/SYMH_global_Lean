/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundClassical

import YangMillsGlobal.YMFlow.FlatHeat.MildSolution
import YangMillsGlobal.YMFlow.SlabCalculus
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Prelim.GeometricIdentities
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spatial differentiation of a restarted rough mild equation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance positiveRegJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance
noncomputable local instance positiveRegJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance : NormedAddCommGroup C(Torus2, E) := inferInstance
noncomputable local instance : NormedSpace ℝ C(Torus2, E) := inferInstance

noncomputable local instance :
    NormedAddCommGroup (C(Torus2, E) →L[ℝ] torusC1Submodule E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem intervalIntegrable_flatHeatSmoothing_apply {a b : ℝ} (hab : a ≤ b)
    (F : C(Icc a b, C(Torus2, E))) (r t : Icc a b) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => flatHeatSmoothing E ((t : ℝ) - s) (IccExtend hab F s))
      volume r t := by
  let K := flatHeatSmoothing E
  have hK : IntervalIntegrable K volume 0 ((t : ℝ) - r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hrt)).mpr
      (integrableOn_flatHeatSmoothing E _)
  have hKS : IntervalIntegrable (fun s => K ((t : ℝ) - s)) volume r t := by
    simpa only [sub_zero, sub_sub_cancel] using (hK.comp_sub_left (t : ℝ)).symm
  have hF : Continuous (IccExtend hab F) := F.continuous.Icc_extend'
  apply (hKS.norm.mul_const ‖F‖).mono_fun'
  · rw [uIoc_of_le (show (r : ℝ) ≤ (t : ℝ) from hrt), ← restrict_Ioo_eq_restrict_Ioc]
    have hCont := (continuousOn_flatHeatSmoothing E).comp
      (continuousOn_const.sub continuousOn_id :
        ContinuousOn (fun s : ℝ => (t : ℝ) - s) (Ioo (r : ℝ) (t : ℝ)))
      (fun _ hs => sub_pos.mpr hs.2)
    exact (hCont.clm_apply hF.continuousOn).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards with s
    exact (K ((t : ℝ) - s)).le_opNorm_of_le (F.norm_coe_le_norm (projIcc a b hab s))

private theorem firstJetPartial_flatHeatC1 (r : ℝ) (u : torusC1Submodule E)
    (i : Fin 2) : torusFirstJetPartialCLM i (flatHeatC1 r u) =
      flatHeatOperator r (torusFirstJetPartialCLM i u) := by
  apply ContinuousMap.ext
  intro x
  rw [torusFirstJetPartialCLM_apply, flatHeatC1_value,
    torusPartial_flatHeatOperator u.1.1 (contDiff_torusC1Value u) r i x]
  apply congrArg (fun v : C(Torus2, E) => flatHeatOperator r v x)
  apply ContinuousMap.ext
  intro y
  exact (torusFirstJetPartialCLM_apply u i y).symm

private theorem firstJetPartial_flatHeatSmoothing {r : ℝ} (hr : 0 < r)
    (g : C(Torus2, E)) (i : Fin 2) :
    torusFirstJetPartialCLM i (flatHeatSmoothing E r g) = flatHeatEvolutionPartial i r g := by
  apply ContinuousMap.ext
  intro x
  rw [torusFirstJetPartialCLM_apply, flatHeatSmoothing_value hr]
  have hpos : (0 : ℝ) < Real.toNNReal r := by
    simpa only [Real.coe_toNNReal _ hr.le] using hr
  simpa only [flatHeatOperator, Real.coe_toNNReal _ hr.le] using
    (flatHeatEvolutionPartial_eq_torusPartial i hpos g x).symm

/-- A closed-slab flat heat restart in value lifts to the first-jet graph. -/
theorem firstJet_eq_flatHeatC1_add_integral_of_value_restart {a b : ℝ} (hab : a ≤ b)
    (J : C(Icc a b, torusC1Submodule E)) (F : C(Icc a b, C(Torus2, E)))
    (r t : Icc a b) (hrt : r ≤ t)
    (hJ : (J t).1.1 = flatHeatOperator ((t : ℝ) - r) (J r).1.1 +
      ∫ s in (r : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hab F s)) :
    J t = flatHeatC1 ((t : ℝ) - r) (J r) +
      ∫ s in (r : ℝ)..(t : ℝ), flatHeatSmoothing E ((t : ℝ) - s) (IccExtend hab F s) := by
  apply torusC1ValueCLM_injective (E := E)
  rw [map_add, ← (torusC1ValueCLM (E := E)).intervalIntegral_comp_comm
    (intervalIntegrable_flatHeatSmoothing_apply hab F r t hrt)]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value, hJ]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hrt (fun s hs =>
    (flatHeatSmoothing_value (sub_pos.mpr hs.2) _).symm)

/-- The derivative of the restarted flat equation has the divergence-form
drift applied to the differentiated unknown. The residual force is expressed
entirely in the original first jet and the first jets of the coefficients. -/
theorem firstJetPartial_flatHeat_value_restart_divergence {a b : ℝ} (hab : a ≤ b)
    (J : C(Icc a b, torusC1Submodule E)) (F : C(Icc a b, C(Torus2, E)))
    (A : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (Q : C(Icc a b, torusC1Submodule E))
    (hF : ∀ s : Icc a b, F s = (∑ j, torusFieldApply (A j s).1.1
      (torusFirstJetPartialCLM j (J s))) + (Q s).1.1)
    (r t : Icc a b) (hrt : r ≤ t)
    (hJ : (J t).1.1 = flatHeatOperator ((t : ℝ) - r) (J r).1.1 +
      ∫ s in (r : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hab F s))
    (i : Fin 2) :
    torusFirstJetPartialCLM i (J t) = flatHeatOperator ((t : ℝ) - r)
      (torusFirstJetPartialCLM i (J r)) + ∫ s in (r : ℝ)..(t : ℝ),
        (∑ j, flatHeatEvolutionPartial j ((t : ℝ) - s)
          (torusFieldApply (IccExtend hab (A j) s).1.1
            (torusFirstJetPartialCLM i (IccExtend hab J s)))) +
        flatHeatOperator ((t : ℝ) - s)
          ((∑ j, (torusFieldApply (torusFirstJetPartialCLM i (IccExtend hab (A j) s))
              (torusFirstJetPartialCLM j (IccExtend hab J s)) -
            torusFieldApply (torusFirstJetPartialCLM j (IccExtend hab (A j) s))
              (torusFirstJetPartialCLM i (IccExtend hab J s)))) +
            torusFirstJetPartialCLM i (IccExtend hab Q s)) := by
  have hRest := firstJet_eq_flatHeatC1_add_integral_of_value_restart hab J F r t hrt hJ
  have hInt := intervalIntegrable_flatHeatSmoothing_apply hab F r t hrt
  conv_lhs => rw [hRest, map_add, firstJetPartial_flatHeatC1,
    ← (torusFirstJetPartialCLM (E := E) i).intervalIntegral_comp_comm hInt]
  apply congrArg (fun v : C(Torus2, E) => flatHeatOperator ((t : ℝ) - r)
    (torusFirstJetPartialCLM i (J r)) + v)
  apply intervalIntegral.integral_congr_Ioo_of_le hrt
  intro s hs
  let σ : Icc a b := ⟨s, r.property.1.trans hs.1.le, hs.2.le.trans t.property.2⟩
  have hσ : projIcc a b hab s = σ := projIcc_of_mem hab σ.property
  simp only [Set.IccExtend, Function.comp_apply, hσ]
  let d := (t : ℝ) - s
  have hd : 0 < d := sub_pos.mpr hs.2
  have hpos : (0 : ℝ) < Real.toNNReal d := by
    simpa only [Real.coe_toNNReal _ hd.le] using hd
  have hTransfer (j : Fin 2) :
      flatHeatEvolutionPartial i d (torusFieldApply (A j σ).1.1
        (torusFirstJetPartialCLM j (J σ))) =
        flatHeatEvolutionPartial j d (torusFieldApply (A j σ).1.1
          (torusFirstJetPartialCLM i (J σ))) +
          flatHeatOperator d (torusFieldApply (torusFirstJetPartialCLM i (A j σ))
            (torusFirstJetPartialCLM j (J σ)) - torusFieldApply
              (torusFirstJetPartialCLM j (A j σ)) (torusFirstJetPartialCLM i (J σ))) := by
    have hCoef := contDiff_torusC1Value (A j σ)
    have hPart (k : Fin 2) : (⟨torusPartial k (A j σ).1.1,
        continuous_torusPartial hCoef k⟩ : C(Torus2, E →L[ℝ] E)) =
        torusFirstJetPartialCLM k (A j σ) := by
      apply ContinuousMap.ext
      intro x
      exact (torusFirstJetPartialCLM_apply (A j σ) k x).symm
    simpa only [Real.coe_toNNReal _ hd.le, hPart, flatHeatOperator] using
      flatHeatEvolutionPartial_torusFieldApply_partial hpos (A j σ).1.1 hCoef (J σ) i j
  have hQ : flatHeatEvolutionPartial i d (Q σ).1.1 =
      flatHeatOperator d (torusFirstJetPartialCLM i (Q σ)) := by
    have hq := contDiff_torusC1Value (Q σ)
    have hPart : (⟨torusPartial i (Q σ).1.1, continuous_torusPartial hq i⟩ : C(Torus2, E)) =
        torusFirstJetPartialCLM i (Q σ) := by
      apply ContinuousMap.ext
      intro x
      exact (torusFirstJetPartialCLM_apply (Q σ) i x).symm
    simpa only [Real.coe_toNNReal _ hd.le, hPart, flatHeatOperator] using
      (flatHeatEvolution_torusPartial_eq i hpos (Q σ).1.1 hq).symm
  change torusFirstJetPartialCLM i (flatHeatSmoothing E d (F σ)) = _
  rw [firstJetPartial_flatHeatSmoothing hd, hF σ, map_add, map_sum, hQ]
  simp only [hTransfer, Finset.sum_add_distrib, map_add, map_sum]
  abel

/-- A short restarted flat mild path with continuous first-jet coefficients
gains an additional spatial graph derivative strictly after its starting
time, including the terminal time. -/
theorem exists_firstJetPartials_of_flatMild_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
        (F : C(Icc (0 : ℝ) T, C(Torus2, E)))
        (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
        (Q : C(Icc (0 : ℝ) T, torusC1Submodule E)),
        (∀ j t x, ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M) →
        (∀ s, F s = (∑ j, torusFieldApply (A j s).1.1
          (torusFirstJetPartialCLM j (J s))) + (Q s).1.1) →
        (∀ t : Icc (0 : ℝ) T,
          (J t).1.1 = flatHeatOperator t (J ⟨0, le_rfl, hT⟩).1.1 +
            ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hT F s)) →
        ∃ W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E),
          ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
            torusFirstJetPartialCLM i (J ⟨t, t.property.1.le, t.property.2⟩) := by
  obtain ⟨δ, hδ, hGain⟩ := exists_positiveFirstJet_of_inhomogeneousDriftMild_short (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ J F A Q hBound hF hMild
  let I := Icc (0 : ℝ) T
  let z : I := ⟨0, le_rfl, hT⟩
  let w (i : Fin 2) : C(I, C(Torus2, E)) :=
    ⟨fun s => torusFirstJetPartialCLM i (J s),
      (torusFirstJetPartialCLM i).continuous.comp J.continuous⟩
  let g (i : Fin 2) (s : I) :=
    (∑ j, torusFieldApply (torusFirstJetPartialCLM i (A j s)) (w j s)) +
      torusFirstJetPartialCLM i (Q s)
  have hg (i : Fin 2) : Continuous (g i) := by
    apply Continuous.add _ ((torusFirstJetPartialCLM i).continuous.comp Q.continuous)
    apply continuous_finsetSum
    intro j _
    exact continuous_joint_torusFieldApply.comp
      (((torusFirstJetPartialCLM i).continuous.comp (A j).continuous).prodMk (w j).continuous)
  let G (i : Fin 2) : C(I, C(Torus2, E)) := ⟨g i, hg i⟩
  have hEq (i : Fin 2) (t : I) : w i t =
      flatHeatOperator t (w i z) + inhomogeneousDriftDuhamel hT A (G i) (w i) t := by
    have hD := firstJetPartial_flatHeat_value_restart_divergence hT J F A Q hF z t t.property.1
      (by simpa only [z, sub_zero] using hMild t) i
    simp only [z, sub_zero] at hD
    change w i t = _ at hD
    rw [hD, inhomogeneousDriftDuhamel]
    apply congrArg (fun v : C(Torus2, E) => flatHeatOperator t (w i z) + v)
    apply intervalIntegral.integral_congr
    intro s _
    rw [inhomogeneousDriftIntegrand]
    dsimp only [Set.IccExtend, Function.comp_apply, G, g, w, ContinuousMap.coe_mk]
    rw [Finset.sum_sub_distrib]
    congr 1
    apply congrArg (flatHeatOperator ((t : ℝ) - s))
    abel
  have hJets (i : Fin 2) := hGain hT hTδ A hBound (w i z) (G i) (w i) (hEq i)
  choose W hW using hJets
  exact ⟨W, hW⟩

/-- If the force has a continuous first jet, differentiate the restarted
flat heat identity without transferring a derivative to the kernel. -/
theorem firstJetPartial_flatHeat_value_restart_of_forceJet {a b : ℝ} (hab : a ≤ b)
    (J P : C(Icc a b, torusC1Submodule E)) (r t : Icc a b) (hrt : r ≤ t)
    (hJ : (J t).1.1 = flatHeatOperator ((t : ℝ) - r) (J r).1.1 +
      ∫ s in (r : ℝ)..(t : ℝ),
        flatHeatOperator ((t : ℝ) - s) (IccExtend hab P s).1.1)
    (i : Fin 2) :
    torusFirstJetPartialCLM i (J t) = flatHeatOperator ((t : ℝ) - r)
      (torusFirstJetPartialCLM i (J r)) + ∫ s in (r : ℝ)..(t : ℝ),
        flatHeatOperator ((t : ℝ) - s) (torusFirstJetPartialCLM i (IccExtend hab P s)) := by
  let F : C(Icc a b, C(Torus2, E)) :=
    ⟨fun s => (P s).1.1, by
      simpa only [Function.comp_def, torusC1ValueCLM_apply] using
        (torusC1ValueCLM (E := E)).continuous.comp P.continuous⟩
  have hJ' : (J t).1.1 = flatHeatOperator ((t : ℝ) - r) (J r).1.1 +
      ∫ s in (r : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hab F s) := hJ
  have hRest := firstJet_eq_flatHeatC1_add_integral_of_value_restart hab J F r t hrt hJ'
  have hInt := intervalIntegrable_flatHeatSmoothing_apply hab F r t hrt
  conv_lhs => rw [hRest, map_add, firstJetPartial_flatHeatC1,
    ← (torusFirstJetPartialCLM (E := E) i).intervalIntegral_comp_comm hInt]
  apply congrArg (fun v : C(Torus2, E) => flatHeatOperator ((t : ℝ) - r)
    (torusFirstJetPartialCLM i (J r)) + v)
  apply intervalIntegral.integral_congr_Ioo_of_le hrt
  intro s hs
  let d := (t : ℝ) - s
  have hd : 0 < d := sub_pos.mpr hs.2
  let p := IccExtend hab P s
  change torusFirstJetPartialCLM i (flatHeatSmoothing E d p.1.1) =
    flatHeatOperator d (torusFirstJetPartialCLM i p)
  rw [firstJetPartial_flatHeatSmoothing hd]
  have hpos : (0 : ℝ) < Real.toNNReal d := by
    simpa only [Real.coe_toNNReal _ hd.le] using hd
  have hp := contDiff_torusC1Value p
  have hPart : (⟨torusPartial i p.1.1, continuous_torusPartial hp i⟩ : C(Torus2, E)) =
      torusFirstJetPartialCLM i p := by
    apply ContinuousMap.ext
    intro x
    exact (torusFirstJetPartialCLM_apply p i x).symm
  simpa only [Real.coe_toNNReal _ hd.le, hPart, flatHeatOperator] using
    (flatHeatEvolution_torusPartial_eq i hpos p.1.1 hp).symm

omit [CompleteSpace E] in
/-- Continuous graph-valued slices and the continuous norm velocity give
joint first derivatives through both ends of the lifted slab. -/
theorem contDiffOn_one_of_firstJet_slab_of_velocity {a b : ℝ} (hab : a < b)
    (J : C(Icc a b, torusC1Submodule E)) {u W : ℝ → C(Torus2, E)}
    (hJ : ∀ t : Icc a b, (J t).1.1 = u t) (hW : ContinuousOn W (Icc a b))
    (hVel : ∀ t ∈ Ioo a b, HasDerivAt u (W t) t) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  let X := Fin 2 → ℝ
  let I := Icc a b
  let D := I ×ˢ (univ : Set X)
  let j := IccExtend hab.le J
  let L := (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
  let V (p : ℝ × X) := L (W p.1 (torusProj p.2))
  let Dₓ (p : ℝ × X) := (j p.1).1.2 (torusProj p.2)
  have hj : Continuous j := J.continuous.Icc_extend'
  have hπ : Continuous (fun p : ℝ × X => torusProj p.2) :=
    torusProj_isOpenQuotientMap.continuous.comp continuous_snd
  have hC : ContinuousOn (fun p : ℝ × X => u p.1 (torusProj p.2)) D := by
    have h' : Continuous (fun p : ℝ × X => (j p.1).1.1 (torusProj p.2)) :=
      ((continuous_fst.comp (continuous_subtype_val.comp hj)).comp continuous_fst).eval hπ
    apply h'.continuousOn.congr
    intro p hp
    change u p.1 (torusProj p.2) = (j p.1).1.1 (torusProj p.2)
    rw [show j p.1 = J ⟨p.1, hp.1⟩ from IccExtend_of_mem hab.le J hp.1]
    exact congrArg (fun f : C(Torus2, E) => f (torusProj p.2)) (hJ ⟨p.1, hp.1⟩).symm
  have hV : ContinuousOn V D := by
    apply L.continuous.comp_continuousOn
    have hMaps : MapsTo (Prod.fst : ℝ × X → ℝ) D I := fun _ hp => hp.1
    exact (hW.comp continuous_fst.continuousOn hMaps).eval hπ.continuousOn
  have hDₓ : Continuous Dₓ :=
    ((continuous_snd.comp (continuous_subtype_val.comp hj)).comp continuous_fst).eval hπ
  have hTime (p : ℝ × X) (hp : p.1 ∈ Ioo a b) :
      HasFDerivAt (fun t => u t (torusProj p.2)) (V p) p.1 := by
    have h := (ContinuousMap.evalCLM ℝ (M := E) (torusProj p.2)).hasFDerivAt.comp_hasDerivAt p.1
      (hVel p.1 hp)
    change HasDerivAt (fun t => u t (torusProj p.2)) (W p.1 (torusProj p.2)) p.1 at h
    exact h.hasFDerivAt
  have hSpace (p : ℝ × X) (hp : p.1 ∈ Ioo a b) :
      HasFDerivAt (fun x => u p.1 (torusProj x)) (Dₓ p) p.2 := by
    have hp' := Ioo_subset_Icc_self hp
    change HasFDerivAt (fun x => u p.1 (torusProj x)) ((j p.1).1.2 (torusProj p.2)) p.2
    rw [show j p.1 = J ⟨p.1, hp'⟩ from IccExtend_of_mem hab.le J hp']
    have hD := (J ⟨p.1, hp'⟩).2 p.2
    rw [hJ] at hD
    exact hD
  simpa only [zero_add, Nat.cast_one] using
    contDiffOn_slab_succ_of_partials hab 0 hC (contDiffOn_zero.mpr hV)
      (contDiffOn_zero.mpr hDₓ.continuousOn) hTime hSpace

/-- The actual rough heat restart gains joint first derivatives on every
positive closed slab, including the original terminal face. -/
theorem contDiffOn_roughMildFirstJet_positive_slab {κ b T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hW : ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT t)))
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c ≤ T) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      (J (projIcc 0 T hT p.1)).1.1 (torusProj p.2)) (Icc a c ×ˢ univ) := by
  obtain ⟨Δ, hΔ, _, _, hD⟩ :=
    exists_roughMildFirstJet_classical hκ hT hT₁ hb hu₀ f J hJ W hW
  have hSub : Icc a c ⊆ Ioc (0 : ℝ) T := fun _ ht =>
    ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  let e (t : Icc a c) : Ioc (0 : ℝ) T := ⟨t, hSub t.property⟩
  let J' : C(Icc a c, torusC1Submodule E) :=
    ⟨fun t => J ⟨e t, (e t).property.1.le, (e t).property.2⟩,
      hJc.comp (continuous_subtype_val.subtype_mk _)⟩
  have hF : ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (ht : _ ∈ Ioc 0 T) => Or.inl ht.1.ne')).smul
      (f.continuous.Icc_extend' (h := hT)).continuousOn
  refine contDiffOn_one_of_firstJet_slab_of_velocity hac J'
    (u := fun s => (J (projIcc 0 T hT s)).1.1)
    (W := fun s => Δ s + roughHeatUnweight hT b f s) ?_ ((hΔ.add hF).mono hSub) ?_
  · intro t
    rw [projIcc_of_mem hT (Ioc_subset_Icc_self (hSub t.property))]
    rfl
  · intro t ht
    have ht' := hSub (Ioo_subset_Icc_self ht)
    exact (hD t ht').hasDerivAt (Ioc_mem_nhds ht'.1 (ht.2.trans_le hc))

section GraphComposition

variable {P X Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem continuous_jetEval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.1 q.2) :=
  ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd

private theorem continuous_jetDerivativeEval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.2 q.2) :=
  ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd

private theorem continuous_jetFamily_of_eval {f : P → torusC1Submodule X}
    (hv : Continuous (fun q : P × Torus2 => (f q.1).1.1 q.2))
    (hd : Continuous (fun q : P × Torus2 => (f q.1).1.2 q.2)) :
    Continuous f := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.1) hv).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.2) hd)

private noncomputable def composeTorusJet {f : X → Y} (hf : ContDiff ℝ 1 f)
    (u : torusC1Submodule X) : torusC1Submodule Y :=
  torusFirstJet (fun x => f (u.1.1 x)) (hf.comp (contDiff_torusC1Value u))

private theorem composeTorusJet_derivative {f : X → Y} (hf : ContDiff ℝ 1 f)
    (u : torusC1Submodule X) (x : Torus2) :
    (composeTorusJet hf u).1.2 x = (fderiv ℝ f (u.1.1 x)).comp (u.1.2 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h := (hf.differentiable (by simp) (u.1.1 (torusProj y))).hasFDerivAt.comp y (u.2 y)
  exact ((composeTorusJet hf u).2 y).unique h

private theorem continuous_composeTorusJet {f : X → Y} (hf : ContDiff ℝ 1 f) :
    Continuous (composeTorusJet hf) := by
  apply continuous_jetFamily_of_eval
  · exact hf.continuous.comp continuous_jetEval
  · have h := ((contDiff_one_iff_fderiv.mp hf).2.comp
        (continuous_jetEval (X := X))).clm_comp (continuous_jetDerivativeEval (X := X))
    exact h.congr fun q => (composeTorusJet_derivative hf q.1 q.2).symm

private noncomputable def prodTorusJet (u : torusC1Submodule X) (v : torusC1Submodule Y) :
    torusC1Submodule (X × Y) :=
  torusFirstJet (fun x => (u.1.1 x, v.1.1 x))
    ((contDiff_torusC1Value u).prodMk (contDiff_torusC1Value v))

private theorem prodTorusJet_derivative (u : torusC1Submodule X) (v : torusC1Submodule Y)
    (x : Torus2) : (prodTorusJet u v).1.2 x = (u.1.2 x).prod (v.1.2 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact ((prodTorusJet u v).2 y).unique ((u.2 y).prodMk (v.2 y))

private theorem continuous_prodTorusJet :
    Continuous (fun p : torusC1Submodule X × torusC1Submodule Y => prodTorusJet p.1 p.2) := by
  apply continuous_jetFamily_of_eval
  · exact (continuous_jetEval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_jetEval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · let L := ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := Fin 2 → ℝ) (F := X) (G := Y)
    have h := L.continuous.comp ((continuous_jetDerivativeEval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_jetDerivativeEval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    exact h.congr fun q => (prodTorusJet_derivative q.1.1 q.1.2 q.2).symm

/-- A smooth pointwise composition sends two levels of continuous spatial
first jets to two levels. The derivative family is the actual chain rule. -/
theorem exists_composedTorusJetPartials {f : X → Y} (hf : ContDiff ℝ 2 f)
    (J : C(P, torusC1Submodule X)) (W : Fin 2 → C(P, torusC1Submodule X))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ U : C(P, torusC1Submodule Y), ∃ V : Fin 2 → C(P, torusC1Submodule Y),
      (∀ t x, (U t).1.1 x = f ((J t).1.1 x)) ∧
      ∀ i t, (V i t).1.1 = torusFirstJetPartialCLM i (U t) := by
  let f' (p : X × X) := fderiv ℝ f p.1 p.2
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 1 f' :=
    ((hf.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_apply contDiff_snd
  let U : C(P, torusC1Submodule Y) :=
    ⟨fun t => composeTorusJet hf₁ (J t), (continuous_composeTorusJet hf₁).comp J.continuous⟩
  let V (i : Fin 2) : C(P, torusC1Submodule Y) :=
    ⟨fun t => composeTorusJet hf' (prodTorusJet (J t) (W i t)),
      (continuous_composeTorusJet hf').comp (continuous_prodTorusJet.comp
        (J.continuous.prodMk (W i).continuous))⟩
  refine ⟨U, V, fun _ _ => rfl, ?_⟩
  intro i t
  apply ContinuousMap.ext
  intro x
  change fderiv ℝ f ((J t).1.1 x) ((W i t).1.1 x) =
    torusFirstJetPartialCLM i (composeTorusJet hf₁ (J t)) x
  rw [hW]
  simp only [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd,
    composeTorusJet_derivative, ContinuousLinearMap.comp_apply]

end GraphComposition

private noncomputable def torusFirstJetFieldApply
    (A : torusC1Submodule (E →L[ℝ] E)) (u : torusC1Submodule E) : torusC1Submodule E :=
  composeTorusJet (f := fun p : (E →L[ℝ] E) × E => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd) (prodTorusJet A u)

omit [CompleteSpace E] in
private theorem continuous_torusFirstJetFieldApply :
    Continuous (fun p : torusC1Submodule (E →L[ℝ] E) × torusC1Submodule E =>
      torusFirstJetFieldApply p.1 p.2) :=
  (continuous_composeTorusJet _).comp continuous_prodTorusJet

omit [CompleteSpace E] in
private theorem torusFirstJetFieldApply_value
    (A : torusC1Submodule (E →L[ℝ] E)) (u : torusC1Submodule E) :
    (torusFirstJetFieldApply A u).1.1 = torusFieldApply A.1.1 u.1.1 := by
  apply ContinuousMap.ext
  intro x
  rfl

omit [CompleteSpace E] in
private theorem firstJetPartial_torusFirstJetFieldApply
    (A : torusC1Submodule (E →L[ℝ] E)) (u : torusC1Submodule E) (i : Fin 2) :
    torusFirstJetPartialCLM i (torusFirstJetFieldApply A u) =
      torusFieldApply (torusFirstJetPartialCLM i A) u.1.1 +
        torusFieldApply A.1.1 (torusFirstJetPartialCLM i u) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hD := (A.2 ξ).clm_apply (u.2 ξ)
  have hEq := ((torusFirstJetFieldApply A u).2 ξ).unique hD
  simp only [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd,
    ContinuousMap.add_apply, torusFieldApply]
  rw [hEq]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

omit [CompleteSpace E] in
private theorem firstJetPartial_comm (J : torusC1Submodule E)
    (W : Fin 2 → torusC1Submodule E) (hW : ∀ i, (W i).1.1 = torusFirstJetPartialCLM i J)
    (i j : Fin 2) :
    torusFirstJetPartialCLM i (W j) = torusFirstJetPartialCLM j (W i) := by
  apply ContinuousMap.ext
  intro x
  have hV (k : Fin 2) : ((W k).1.1 : Torus2 → E) = torusPartial k J.1.1 := by
    funext y
    rw [hW, torusFirstJetPartialCLM_apply]
  simpa only [torusFirstJetPartialCLM_apply, hV] using
    torusPartial_commute_lift (contDiff_two_of_torusFirstJet_partials J W hW) i j x

/-- The spatial derivative of a restarted mild path with known second jets
satisfies the differentiated mild equation. The terms outside the drift
contain only first derivatives of the original path and coefficients. -/
theorem exists_firstJetNondivergence_of_flatMild {T : ℝ} (hT : 0 ≤ T)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
    (W : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule E))
    (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
    (Q : C(Icc (0 : ℝ) T, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t))
    (hMild : ∀ t : Icc (0 : ℝ) T, (J t).1.1 = flatHeatOperator t (J ⟨0, le_rfl, hT⟩).1.1 +
      ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s)
        ((∑ j, torusFieldApply (IccExtend hT (A j) s).1.1
          (IccExtend hT (W j) s).1.1) + (IccExtend hT Q s).1.1)) :
    ∃ D : Fin 2 → C(Icc (0 : ℝ) T, C(Torus2, E)),
      (∀ i s, D i s =
        (∑ j, torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM j (W i s))) +
          ((∑ j, torusFieldApply (torusFirstJetPartialCLM i (A j s)) (W j s).1.1) +
            torusFirstJetPartialCLM i (Q s))) ∧
      ∀ i (t : Icc (0 : ℝ) T), (W i t).1.1 = flatHeatOperator t (W i ⟨0, le_rfl, hT⟩).1.1 +
        ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hT (D i) s) := by
  let I := Icc (0 : ℝ) T
  let z : I := ⟨0, le_rfl, hT⟩
  let F₀ (s : I) := (∑ j, torusFirstJetFieldApply (A j s) (W j s)) + Q s
  have hF₀ : Continuous F₀ := by
    apply Continuous.add _ Q.continuous
    exact continuous_finsetSum _ fun j _ =>
      continuous_torusFirstJetFieldApply.comp ((A j).continuous.prodMk (W j).continuous)
  let F : C(I, torusC1Submodule E) := ⟨F₀, hF₀⟩
  have hF (s : I) : (F s).1.1 =
      (∑ j, torusFieldApply (A j s).1.1 (W j s).1.1) + (Q s).1.1 := by
    rw [← torusC1ValueCLM_apply]
    change torusC1ValueCLM (F₀ s) = _
    simp only [F₀, map_add, map_sum, torusC1ValueCLM_apply, torusFirstJetFieldApply_value]
  let D (i : Fin 2) : C(I, C(Torus2, E)) :=
    ⟨fun s => torusFirstJetPartialCLM i (F s),
      (torusFirstJetPartialCLM i).continuous.comp F.continuous⟩
  refine ⟨D, ?_, ?_⟩
  · intro i s
    change torusFirstJetPartialCLM i (F₀ s) = _
    simp only [F₀, map_add, map_sum, firstJetPartial_torusFirstJetFieldApply,
      Finset.sum_add_distrib]
    simp only [firstJetPartial_comm (J s) (fun k => W k s) (fun k => hW k s) i]
    abel
  · intro i t
    have hValue : (J t).1.1 = flatHeatOperator t (J z).1.1 +
        ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hT F s).1.1 := by
      rw [hMild]
      apply congrArg (fun v : C(Torus2, E) => flatHeatOperator t (J z).1.1 + v)
      apply intervalIntegral.integral_congr
      intro s _
      exact congrArg (flatHeatOperator ((t : ℝ) - s)) (hF (projIcc 0 T hT s)).symm
    simp only [hW]
    have h := firstJetPartial_flatHeat_value_restart_of_forceJet hT J F z t t.property.1
      (by simpa only [z, sub_zero] using hValue) i
    simpa only [z, sub_zero, Set.IccExtend, Function.comp_def, D, ContinuousMap.coe_mk] using h

/-- A second application of the positive-time graph gain. The graph of
the original force and its differentiated coefficient terms are built
from the known first and second spatial jets. -/
theorem exists_secondJetPartials_of_flatMild_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ δ →
      ∀ (J : C(Icc (0 : ℝ) T, torusC1Submodule E))
        (W : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule E))
        (A : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
        (Q : C(Icc (0 : ℝ) T, torusC1Submodule E))
        (DA : Fin 2 → Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (E →L[ℝ] E)))
        (DQ : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule E)),
        (∀ j t x, ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M) →
        (∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) →
        (∀ i j t, (DA i j t).1.1 = torusFirstJetPartialCLM i (A j t)) →
        (∀ i t, (DQ i t).1.1 = torusFirstJetPartialCLM i (Q t)) →
        (∀ t : Icc (0 : ℝ) T, (J t).1.1 = flatHeatOperator t (J ⟨0, le_rfl, hT⟩).1.1 +
          ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s)
            ((∑ j, torusFieldApply (IccExtend hT (A j) s).1.1
              (IccExtend hT (W j) s).1.1) + (IccExtend hT Q s).1.1)) →
        ∃ Z : Fin 2 → Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E),
          ∀ i j (t : Ioc (0 : ℝ) T), (Z i j t).1.1 =
            torusFirstJetPartialCLM j (W i ⟨t, t.property.1.le, t.property.2⟩) := by
  obtain ⟨δ, hδ, hGain⟩ := exists_firstJetPartials_of_flatMild_short (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTδ J W A Q DA DQ hBound hW hDA hDQ hMild
  let I := Icc (0 : ℝ) T
  obtain ⟨D, hD, hRest⟩ := exists_firstJetNondivergence_of_flatMild hT J W A Q hW hMild
  let G₀ (i : Fin 2) (s : I) := (∑ j, torusFirstJetFieldApply (DA i j s) (W j s)) + DQ i s
  have hG₀ (i : Fin 2) : Continuous (G₀ i) := by
    apply Continuous.add _ (DQ i).continuous
    exact continuous_finsetSum _ fun j _ =>
      continuous_torusFirstJetFieldApply.comp ((DA i j).continuous.prodMk (W j).continuous)
  let G (i : Fin 2) : C(I, torusC1Submodule E) := ⟨G₀ i, hG₀ i⟩
  have hForce (i : Fin 2) (s : I) : D i s =
      (∑ j, torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM j (W i s))) + (G i s).1.1 := by
    rw [hD]
    rw [← torusC1ValueCLM_apply]
    change _ = _ + torusC1ValueCLM (G₀ i s)
    simp only [G₀, map_add, map_sum, torusC1ValueCLM_apply, torusFirstJetFieldApply_value, hDA, hDQ]
  have hOut (i : Fin 2) :=
    hGain hT hTδ (W i) (D i) A (G i) hBound (hForce i) (hRest i)
  choose Z hZ using hOut
  exact ⟨Z, hZ⟩

omit [CompleteSpace E] in
/-- Two successive positive spatial graph gains give a third continuous
spatial derivative of the same torus field. -/
theorem contDiff_three_of_torusFirstJet_partials (u : torusC1Submodule E)
    (v : Fin 2 → torusC1Submodule E) (w : Fin 2 → Fin 2 → torusC1Submodule E)
    (hv : ∀ i, (v i).1.1 = torusFirstJetPartialCLM i u)
    (hw : ∀ i j, (w i j).1.1 = torusFirstJetPartialCLM j (v i)) :
    ContDiff ℝ 3 (u.1.1 ∘ torusProj) := by
  have h₀ := (contDiff_torusC1Value u).differentiable (by norm_num)
  have hV (j : Fin 2) : ContDiff ℝ 2 (torusPartial j u.1.1 ∘ torusProj) := by
    have heq : torusPartial j u.1.1 = ((v j).1.1 : Torus2 → E) := by
      funext x
      rw [hv j, torusFirstJetPartialCLM_apply]
    rw [heq]
    exact contDiff_two_of_torusFirstJet_partials (v j) (w j) (hw j)
  have hForm : fderiv ℝ (u.1.1 ∘ torusProj) = torusSpatialDerivative u.1.1 ∘ torusProj :=
    funext fun x => (torusSpatialDerivative_torusProj (h₀ x)).symm
  have hD : ContDiff ℝ 2 (fderiv ℝ (u.1.1 ∘ torusProj)) := by
    rw [hForm]
    change ContDiff ℝ 2 (fun x : Fin 2 → ℝ => ∑ j : Fin 2,
      (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (torusPartial j u.1.1 (torusProj x)))
    exact ContDiff.sum fun j _ =>
      ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).contDiff.comp (hV j)
  have h : ContDiff ℝ (2 + 1) (u.1.1 ∘ torusProj) :=
    contDiff_succ_iff_fderiv.mpr ⟨h₀, by simp, hD⟩
  rw [show (2 + 1 : ℕ∞ω) = 3 by norm_num] at h
  exact h

section BackgroundForceTwo

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Three spatial derivatives of the actual perturbation give two spatial
derivatives of the nonlinear covariant force in the Hessian equation. -/
theorem contDiff_two_backgroundDeturckForce (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 3 (u ∘ torusProj)) :
    ContDiff ℝ 2 (backgroundDeturckForce S B u ∘ torusProj) := by
  let U (i : Fin 2) (x : Torus2) := u x i
  let D (j i : Fin 2) := covD S.bracket B j (U i)
  have hU (i : Fin 2) : ContDiff ℝ 3 (U i ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hu
  have hV (i : Fin 2) : ContDiff ℝ 2 (U i ∘ torusProj) := (hU i).of_le (by norm_num)
  have hD (j i : Fin 2) : ContDiff ℝ 2 (D j i ∘ torusProj) :=
    contDiff_covD_comp_torusProj S.bracket hB (by norm_num; exact hU i) j
  have hBr {f g : Torus2 → 𝔤}
      (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) :
      ContDiff ℝ 2 ((fun x => S.bracket (f x) (g x)) ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  apply contDiff_piLp'
  intro i
  change ContDiff ℝ 2 (fun y : Fin 2 → ℝ => ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket (U j (torusProj y)) (D j i (torusProj y)) -
      S.bracket (U j (torusProj y)) (D i j (torusProj y)) +
      S.bracket (U j (torusProj y)) (S.bracket (U j (torusProj y)) (U i (torusProj y)))))
  exact ContDiff.sum fun j _ => (((hBr (hV j) (hD j i)).const_smul (2 : ℝ)).sub
    (hBr (hV j) (hD i j))).add (hBr (hV j) (hBr (hV j) (hV i)))

end BackgroundForceTwo

end YangMillsGlobal

end
