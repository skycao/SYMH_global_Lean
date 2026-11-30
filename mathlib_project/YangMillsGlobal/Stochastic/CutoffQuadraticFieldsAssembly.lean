/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticSolNormThree

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Frozen.Params.Lambda1Of
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffDerivativeEntryAlgebra
import YangMillsGlobal.Stochastic.CutoffQuadraticWeightedMean
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Assembly of the three quadratic cutoff fields -/

public section

open Filter Set MeasureTheory
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Field" E => (ℝ → Torus2 → E)

private noncomputable def cutoffQuadraticBandForcing (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m N₁ N₂ : ℕ) : Field Y :=
  fun s y => Q ((I.D ϰ ω m).ansatz.linear N₁ s y)
    (covD (yAct S) (I.B s) k ((I.D ϰ ω m).ansatz.linear N₂ s) y)

private noncomputable def cutoffQuadraticFullForcing (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m : ℕ) : Field Y :=
  fun s y => Q (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)

private noncomputable abbrev quadraticBandDuhamel (I : Inputs S χ Ω) (M : ℕ) :=
  dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)

private noncomputable def centeredQuadraticBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m M N₁ N₂ : ℕ) : Field Y :=
  fun t x => quadraticBandDuhamel I M (cutoffQuadraticBandForcing I ϰ Q k ω m N₁ N₂) t x -
    ∫ ξ, quadraticBandDuhamel I M (cutoffQuadraticBandForcing I ϰ Q k ξ m N₁ N₂) t x ∂I.P

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem connOfCoordinates_apply (F : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) (u v : Y) :
    derivativeConnOfCoordinates F u v = yInl (WithLp.toLp 2 fun i => F i u v) := by
  simp [derivativeConnOfCoordinates, TensorProduct.curry_apply]
  rfl

private theorem connQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeConnQ S k u v = yInl (WithLp.toLp 2 fun i =>
      (2 : ℝ) • S.bracket (u.fst k) (v.fst i) -
        if i = k then ∑ j : Fin 2, S.bracket (u.fst j) (v.fst j) else 0) := by
  rw [derivativeConnQ, connOfCoordinates_apply]
  congr 2
  funext i
  by_cases h : i = k <;>
    simp [h, derivativeBracketSlots, derivativeCoordinate, derivativeConnSlot]

private theorem currentQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeHiggsCurrentQ S k u v =
      yInl (WithLp.toLp 2 fun i => if i = k then bil S (u.snd ⊗ₜ[ℝ] v.snd) else 0) := by
  rw [derivativeHiggsCurrentQ, connOfCoordinates_apply]
  congr 2
  funext i
  by_cases h : i = k <;> simp [h, derivativeBilSlots, TensorProduct.curry_apply]
  rfl

private theorem mixedQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeMixedQ S k u v = yInr ((2 : ℝ) • S.ρStar (u.fst k) v.snd) := rfl

private theorem sum_connQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeConnQ S k u (v k)) =
      yInl (WithLp.toLp 2 fun i : Fin 2 => ∑ k : Fin 2,
        ((2 : ℝ) • S.bracket (u.fst k) ((v k).fst i) -
          S.bracket (u.fst k) ((v i).fst k))) := by
  simp only [connQ_apply, ← map_sum, ← WithLp.toLp_sum]
  congr 2
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two]

private theorem sum_currentQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeHiggsCurrentQ S k u (v k)) =
      yInl (WithLp.toLp 2 fun i : Fin 2 => bil S (u.snd ⊗ₜ[ℝ] (v i).snd)) := by
  simp only [currentQ_apply, ← map_sum, ← WithLp.toLp_sum]
  congr 2
  funext i
  fin_cases i <;> simp

private theorem sum_mixedQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeMixedQ S k u (v k)) =
      yInr ((2 : ℝ) • ∑ k, S.ρStar (u.fst k) (v k).snd) := by
  simp only [mixedQ_apply, Finset.smul_sum, map_sum]

private theorem duhamel_inl (I : Inputs S χ Ω) (j : ℕ) (t : ℝ) (x : Torus2)
    (f : ℝ → Torus2 → Conn) :
    dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => yInl (f s y)) t x =
      yInl (dyadicDuhamel I.q χ ((2 : ℝ) ^ j) f t x) := by
  simp only [dyadicDuhamel]
  let L := yInl (𝔤 := 𝔤) (V := V)
  obtain ⟨K, _, hn⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
    (show Function.Injective L from fun _ _ he => congrArg WithLp.fst he)
  rw [← L.integral_comp_comm' hn (fun z : ℝ × Torus2 =>
    dyadicKernel I.q χ ((2 : ℝ) ^ j) t x z.1 z.2 (f z.1 z.2))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [L, dyadicKernel, yKernel, yEndSum, yInl]

private theorem duhamel_inr (I : Inputs S χ Ω) (j : ℕ) (t : ℝ) (x : Torus2)
    (f : ℝ → Torus2 → V) :
    dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => yInr (f s y)) t x =
      yInr (dyadicDuhamel I.p χ ((2 : ℝ) ^ j) f t x) := by
  simp only [dyadicDuhamel]
  let L := yInr (𝔤 := 𝔤) (V := V)
  obtain ⟨K, _, hn⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
    (show Function.Injective L from fun _ _ he => congrArg WithLp.snd he)
  rw [← L.integral_comp_comm' hn (fun z : ℝ × Torus2 =>
    dyadicKernel I.p χ ((2 : ℝ) ^ j) t x z.1 z.2 (f z.1 z.2))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [L, dyadicKernel, yKernel, yEndSum, yInr]

private theorem capped_linear_sum (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ)
    (t : ℝ) (x : Torus2) :
    I.L ω m t x = ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
  unfold Inputs.L cutoffLinearSum linSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m + 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, cutoffEnhancedAnsatz, hj']
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem xStructure_covD_finset_sum (A : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (B : Torus2 → OneFormVal 𝔤) {ι : Type*} (s : Finset ι) (f : ι → Torus2 → Y)
    (h : ∀ k ∈ s, Differentiable ℝ (fun ξ => f k (torusProj ξ))) (i : Fin 2) (x : Torus2) :
    covD A B i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, covD A B i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covD, torusPartial]
  | insert k s hk ih =>
      have hs : ∀ l ∈ s, Differentiable ℝ (fun ξ => f l (torusProj ξ)) :=
        fun l hl => h l (Finset.mem_insert_of_mem hl)
      have hd : Differentiable ℝ (fun ξ => ∑ l ∈ s, f l (torusProj ξ)) := by
        have heq : (fun ξ => ∑ l ∈ s, f l (torusProj ξ)) =
            ∑ l ∈ s, (fun ξ => f l (torusProj ξ)) :=
          funext fun ξ => (Finset.sum_apply ξ s (fun l q => f l (torusProj q))).symm
        rw [heq]
        exact Differentiable.sum hs
      simp only [Finset.sum_insert hk]
      rw [covD_add_of_differentiable A B (u := f k) (v := fun y => ∑ l ∈ s, f l y)
        (h k (Finset.mem_insert_self _ _)) hd i x, ih hs]

private noncomputable abbrev quadraticInputScales (T : ℝ) (m : ℕ) :=
  (cappedScales T (m + 1)).product (cappedScales T (m + 1))

private theorem cutoffQuadratic_forcing_sum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, ∀ m (k : Fin 2) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), ∀ s ∈ Ioc 0 I.T, ∀ y,
      cutoffQuadraticFullForcing I Q k ω m s y =
        ∑ i ∈ quadraticInputScales I.T m, cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 s y := by
  obtain ⟨_, _, hs⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hs] with ω hω m k Q s hs y
  let L := (I.D ϰ ω m).ansatz.linear
  let a := cappedScales I.T (m + 1)
  have he : I.L ω m s = fun y => ∑ j ∈ a, L j s y :=
    funext (capped_linear_sum I ϰ ω m s)
  have hDiff (j : ℕ) (_ : j ∈ a) : Differentiable ℝ (fun ξ => L j s (torusProj ξ)) :=
    (contDiff_torus_slice (hω m j).1 hs).differentiable (by simp)
  unfold cutoffQuadraticFullForcing
  rw [he, xStructure_covD_finset_sum _ _ a (fun j => L j s) hDiff]
  change Q (∑ j ∈ a, L j s y) (∑ j ∈ a, covD (yAct S) (I.B s) k (L j s) y) =
    ∑ i ∈ a.product a, cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 s y
  simp only [cutoffQuadraticBandForcing, map_sum, LinearMap.sum_apply, L]
  exact (Finset.sum_product_right a a (fun i =>
    cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 s y)).symm

private abbrev QuadraticClosedSlab (T : ℝ) := Icc (0 : ℝ) T × Torus2

private noncomputable abbrev quadraticClosedSlabMeasure (T : ℝ) :
    Measure (QuadraticClosedSlab T) :=
  ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)).prod volume

private theorem map_quadraticClosedSlabMeasure (T : ℝ) :
    MeasurePreserving (Prod.map (Subtype.val : Icc (0 : ℝ) T → ℝ) (id : Torus2 → Torus2))
      (quadraticClosedSlabMeasure T) (schauderCylinder T) := by
  refine ⟨measurable_subtype_coe.prodMap measurable_id, ?_⟩
  rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    map_comap_subtype_coe measurableSet_Icc, Measure.map_id,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T) (μ := volume))]

private theorem quadratic_forcing_mean_dyadic (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T)
    (g : Ω → Field Y) (M : ℕ)
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) {A : ℝ}
    (hA : ∀ s ∈ Ioo 0 t, ∀ y, ‖dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x s y‖ ≤ A)
    (f : QuadraticClosedSlab I.T × Ω → Y) (hf : StronglyMeasurable f)
    (hfi : Integrable f ((quadraticClosedSlabMeasure I.T).prod I.P))
    (hfω : ∀ z, Integrable (fun ω => f (z, ω)) I.P)
    (he : ∀ᵐ ω ∂I.P, ∀ z : QuadraticClosedSlab I.T, 0 < (z.1 : ℝ) →
      f (z, ω) = g ω z.1 z.2) :
    Integrable (fun ω => quadraticBandDuhamel I M (g ω)
      t x) I.P ∧
    (∫ ω, quadraticBandDuhamel I M (g ω) t x ∂I.P) =
      quadraticBandDuhamel I M (fun s y =>
        ∫ ω, g ω s y ∂I.P) t x ∧
    IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
        (∫ ω, g ω z.1 z.2 ∂I.P)) (Ioo 0 t ×ˢ univ) := by
  classical
  let D := QuadraticClosedSlab I.T
  let μ := quadraticClosedSlabMeasure I.T
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) I.T → ℝ)) :=
    ⟨by
      rw [Measure.comap_apply _ Subtype.val_injective
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image'
        _ MeasurableSet.univ, image_univ, Subtype.range_coe]
      exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (quadraticClosedSlabMeasure I.T))
  let j := Prod.map (Subtype.val : Icc (0 : ℝ) I.T → ℝ) (id : Torus2 → Torus2)
  have hj : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have hp := map_quadraticClosedSlabMeasure I.T
  let E := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
  have hE : MeasurableSet E := measurableSet_Ioo.prod MeasurableSet.univ
  let R (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
  let K : D → Y →L[ℝ] Y := (j ⁻¹' E).indicator (R ∘ j)
  have hKc : ContinuousOn (R ∘ j) (j ⁻¹' E) := by
    have h := continuousOn_cutoffQuadraticTerminalRow (N := (2 : ℝ) ^ M)
      (yAct S) I.B (yKernel I.q I.p) hχ hK hB []
    have hjc : Continuous (j : D → ℝ × Torus2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo (fun z : D => (j z, (t, x))) (j ⁻¹' E)
        ((Ioi 0 ×ˢ (univ : Set Torus2)) ×ˢ (Ioc 0 I.T ×ˢ univ)) :=
      fun z hz => ⟨⟨hz.1.1, mem_univ _⟩, ht, mem_univ x⟩
    exact h.comp (hjc.prodMk continuous_const).continuousOn hm
  have hKm : StronglyMeasurable K := (hKc.measurable_piecewise
    (continuousOn_const (c := (0 : Y →L[ℝ] Y))) (hE.preimage hj.measurable)).stronglyMeasurable
  have hKb (z : D) : ‖K z‖ ≤ max A 0 := by
    by_cases hz : j z ∈ E
    · rw [show K z = R (j z) from indicator_of_mem hz _]
      exact (hA _ hz.1 _).trans (le_max_left _ _)
    · rw [show K z = 0 from indicator_of_notMem hz _, ContinuousLinearMap.opNorm_zero]
      exact le_max_right _ _
  let L (p : D × Ω) := K p.1 (f p)
  have hL : Integrable L (μ.prod I.P) := by
    refine (hfi.norm.const_mul (max A 0)).mono' ?_ (ae_of_all _ fun p =>
      ((K p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hKb p.1) (norm_nonneg _)))
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hKm.comp_measurable measurable_fst).prodMk hf).aestronglyMeasurable)
  have hm : (schauderCylinder I.T).restrict E = (volume : Measure (ℝ × Torus2)).restrict E := by
    rw [show schauderCylinder I.T = volume.restrict (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from
      Measure.restrict_prod_eq_prod_univ (Ioc 0 I.T), Measure.restrict_restrict hE,
      inter_eq_left.mpr (prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) le_rfl)]
  have hEq (g : Field Y) : (fun z : D => K z (g z.1 z.2)) =
        (E.indicator (fun s => R s (g s.1 s.2))) ∘ j := by
    funext z
    by_cases hz : j z ∈ E
    · rw [show K z = R (j z) from indicator_of_mem hz _]
      simp only [Function.comp_apply, indicator_of_mem hz]
      rfl
    · rw [show K z = 0 from indicator_of_notMem hz _, zero_apply]
      simp only [Function.comp_apply, indicator_of_notMem hz]
  have hEqFun (g : Field Y) :
      (∫ z : D, K z (g z.1 z.2) ∂μ) = quadraticBandDuhamel I M g t x := by
    rw [hEq g]
    change (∫ z : D, (E.indicator (fun s => R s (g s.1 s.2))) (j z) ∂μ) = _
    rw [← hj.integral_map, hp.map_eq, integral_indicator hE, hm]
    rfl
  have he' : (fun ω => ∫ z, L (z, ω) ∂μ) =ᵐ[I.P]
      fun ω => quadraticBandDuhamel I M (g ω) t x := by
    filter_upwards [he] with ω hω
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (hEqFun (g ω))
    by_cases hz : j z ∈ E
    · exact congrArg (K z) (hω z hz.1.1)
    · change K z (f (z, ω)) = _
      rw [show K z = 0 from indicator_of_notMem hz _, zero_apply, zero_apply]
  have hmean (z : D) : (∫ ω, L (z, ω) ∂I.P) = K z (∫ ω, g ω z.1 z.2 ∂I.P) := by
    change (∫ ω, K z (f (z, ω)) ∂I.P) = _
    by_cases hz : j z ∈ E
    · rw [(K z).integral_comp_comm (hfω z), integral_congr_ae (he.mono fun ω h => h z hz.1.1)]
    · rw [show K z = 0 from indicator_of_notMem hz _, zero_apply]
      simp only [zero_apply, integral_zero]
  refine ⟨hL.integral_prod_right.congr he', ?_, ?_⟩
  · rw [← integral_congr_ae he']
    have hL' : Integrable (Function.uncurry fun (ω : Ω) (z : D) => L (z, ω)) (I.P.prod μ) :=
      hL.swap
    rw [integral_integral_swap hL', ← hEqFun]
    exact integral_congr_ae (ae_of_all _ hmean)
  · have hi := hL.integral_prod_left.congr (ae_of_all μ hmean)
    rw [hEq (fun s y => ∫ ω, g ω s y ∂I.P)] at hi
    change Integrable (fun z => R z (∫ ω, g ω z.1 z.2 ∂I.P)) (volume.restrict E)
    rw [← hm]
    exact (integrable_indicator_iff hE).1 ((hp.integrable_comp_emb hj).1 hi)

private theorem quadraticBandRaw_dyadic_integrable (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m M N₁ N₂ : ℕ)
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2)
    (h : Integrable (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
        (cutoffQuadraticBandForcing I ϰ Q k ω m N₁ N₂ z.1 z.2)) (schauderCylinder I.T)) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
        (cutoffQuadraticBandForcing I ϰ Q k ω m N₁ N₂ z.1 z.2)) (Ioo 0 t ×ˢ univ) := by
  apply h.mono_measure
  rw [show schauderCylinder I.T = volume.restrict (Ioc 0 I.T ×ˢ (univ : Set Torus2)) from
    Measure.restrict_prod_eq_prod_univ _]
  exact Measure.restrict_mono_set _ (prod_mono
    (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) le_rfl)

private theorem quadraticBandDuhamel_sum (I : Inputs S χ Ω) (M : ℕ)
    {a : Type*} (s : Finset a) (f : a → Field Y) (t : ℝ) (x : Torus2)
    (h : ∀ i ∈ s, IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2 (f i z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    quadraticBandDuhamel I M (fun r y => ∑ i ∈ s, f i r y) t x =
      ∑ i ∈ s, quadraticBandDuhamel I M (f i) t x := by
  simp only [dyadicDuhamel, map_sum]
  exact integral_finsetSum s h

private theorem quadratic_full_sum_lifts (I : Inputs S χ Ω) (ϰ : ℝ)
    (ω : Ω) (m M : ℕ) (t : ℝ) (x : Torus2)
    (h : ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, ∀ k : Fin 2, IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
        (cutoffQuadraticFullForcing I Q k ω m z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    (∑ k, quadraticBandDuhamel I M (cutoffQuadraticFullForcing I (derivativeConnQ S k) k ω m)
      t x) = yInl ((I.D ϰ ω m).ansatz.quadraticConn M t x) ∧
    (∑ k, quadraticBandDuhamel I M
      (cutoffQuadraticFullForcing I (derivativeHiggsCurrentQ S k) k ω m) t x) =
        yInl ((I.D ϰ ω m).ansatz.quadraticHiggsCurrent M t x) ∧
    (∑ k, quadraticBandDuhamel I M (cutoffQuadraticFullForcing I (derivativeMixedQ S k) k ω m)
      t x) = yInr ((I.D ϰ ω m).ansatz.quadraticMixed M t x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← quadraticBandDuhamel_sum I M Finset.univ _ t x (fun k _ => h _ k)]
    simp_rw [cutoffQuadraticFullForcing, sum_connQ]
    exact duhamel_inl I M t x _
  · rw [← quadraticBandDuhamel_sum I M Finset.univ _ t x (fun k _ => h _ k)]
    simp_rw [cutoffQuadraticFullForcing, sum_currentQ]
    exact duhamel_inl I M t x _
  · rw [← quadraticBandDuhamel_sum I M Finset.univ _ t x (fun k _ => h _ k)]
    simp_rw [cutoffQuadraticFullForcing, sum_mixedQ]
    exact duhamel_inr I M t x _

private theorem quadratic_recombine_one (I : Inputs S χ Ω) [IsProbabilityMeasure I.P] {ϰ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hB : LiftSmooth I.T I.B)
    (hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m M : ℕ)
    (hSum : ∀ᵐ ω ∂I.P, ∀ s ∈ Ioc 0 I.T, ∀ y,
      cutoffQuadraticFullForcing I Q k ω m s y =
        ∑ i ∈ quadraticInputScales I.T m, cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 s y)
    (hRows : ∀ᵐ ω ∂I.P, ∀ i : ℕ × ℕ, ∀ t ∈ Ioc 0 I.T, ∀ x,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        t x z.1 z.2 (cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 z.1 z.2)) (Ioo 0 t ×ˢ univ))
    (hBound : ∃ A : ℝ, ∀ t ∈ Ioc 0 I.T, ∀ x s, s ∈ Ioo 0 t → ∀ y,
      ‖dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x s y‖ ≤ A)
    (hF : ∀ i : ℕ × ℕ, ∃ f : QuadraticClosedSlab I.T × Ω → Y,
      StronglyMeasurable f ∧ Integrable f ((quadraticClosedSlabMeasure I.T).prod I.P) ∧
      (∀ z, Integrable (fun ω => f (z, ω)) I.P) ∧
      ∀ᵐ ω ∂I.P, ∀ z : QuadraticClosedSlab I.T,
        f (z, ω) = cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 z.1 z.2) :
    ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x,
      let F := cutoffQuadraticFullForcing I Q k ω m
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        t x z.1 z.2 (F z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      Integrable (fun ξ => quadraticBandDuhamel I M (cutoffQuadraticFullForcing I Q k ξ m)
        t x) I.P ∧
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        t x z.1 z.2 (cutoffQuadraticForcingMean I Q k m z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      (∀ i : ℕ × ℕ, Integrable (fun ξ => quadraticBandDuhamel I M
        (cutoffQuadraticBandForcing I ϰ Q k ξ m i.1 i.2) t x) I.P) ∧
      quadraticBandDuhamel I M F t x =
        (∑ i ∈ quadraticInputScales I.T m, centeredQuadraticBand I ϰ Q k ω m M i.1 i.2 t x) +
          quadraticBandDuhamel I M (cutoffQuadraticForcingMean I Q k m) t x := by
  classical
  obtain ⟨A, hA⟩ := hBound
  choose f hfm hfi hfp hfe using hF
  let b := quadraticInputScales I.T m
  let g := ∑ i ∈ b, f i
  have hgm : StronglyMeasurable g := Finset.stronglyMeasurable_sum _ (fun i _ => hfm i)
  have hgi : Integrable g ((quadraticClosedSlabMeasure I.T).prod I.P) := by
    rw [show g = fun p => ∑ i ∈ b, f i p from funext fun p => Finset.sum_apply ..]
    exact integrable_finsetSum _ (fun i _ => hfi i)
  have hgp (z) : Integrable (fun ω => g (z, ω)) I.P := by
    change Integrable (fun ω => (∑ i ∈ b, f i) (z, ω)) I.P
    simp only [Finset.sum_apply]
    exact integrable_finsetSum _ (fun i _ => hfp i z)
  have hge : ∀ᵐ ω ∂I.P, ∀ z : QuadraticClosedSlab I.T, 0 < (z.1 : ℝ) →
      g (z, ω) = cutoffQuadraticFullForcing I Q k ω m z.1 z.2 := by
    filter_upwards [hSum, ae_all_iff.2 hfe] with ω hω hE z hz
    rw [hω z.1 ⟨hz, z.1.2.2⟩, show g (z, ω) = ∑ i ∈ b, f i (z, ω) from Finset.sum_apply ..]
    exact Finset.sum_congr rfl fun i _ => hE i z
  let F := cutoffQuadraticFullForcing I Q k
  let U (ω : Ω) (i : ℕ × ℕ) := cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2
  have hr : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
        t x z.1 z.2 (F ω m z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      quadraticBandDuhamel I M (F ω m) t x =
        ∑ i ∈ b, quadraticBandDuhamel I M (U ω i) t x := by
    filter_upwards [hSum, hRows] with ω hω hrow t ht x
    let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
    have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
    let R (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
    have hlocal : ∀ᵐ z ∂(volume.restrict D), R z (F ω m z.1 z.2) =
        ∑ i ∈ b, R z (U ω i z.1 z.2) := by
      filter_upwards [ae_restrict_mem hD] with z hz
      dsimp [F, U]
      rw [hω z.1 ⟨hz.1.1, hz.1.2.le.trans ht.2⟩ z.2, map_sum]
    have hi : Integrable (fun z => ∑ i ∈ b, R z (U ω i z.1 z.2)) (volume.restrict D) :=
      integrable_finsetSum _ (fun i _ => hrow i t ht x)
    refine ⟨hi.congr (Filter.EventuallyEq.symm hlocal), ?_⟩
    change (∫ z, R z (F ω m z.1 z.2) ∂volume.restrict D) = _
    rw [integral_congr_ae hlocal, integral_finsetSum b (fun i _ => hrow i t ht x)]
    rfl
  filter_upwards [hr] with ω hω t ht x
  have hFull := quadratic_forcing_mean_dyadic I hχ hB hK (fun ω => F ω m)
    M ht x (hA t ht x) g hgm hgi hgp hge
  have hMean := hFull.2.1
  change (∫ ξ, quadraticBandDuhamel I M (F ξ m) t x ∂I.P) =
    quadraticBandDuhamel I M (cutoffQuadraticForcingMean I Q k m) t x at hMean
  have hMean' (i : ℕ × ℕ) := (quadratic_forcing_mean_dyadic I hχ hB hK (fun ω => U ω i)
    M ht x (hA t ht x) (f i) (hfm i) (hfi i) (hfp i) ((hfe i).mono fun _ h z _ => h z)).1
  refine ⟨(hω t ht x).1, hFull.1, hFull.2.2, hMean', ?_⟩
  rw [integral_congr_ae (hr.mono fun ξ h => (h t ht x).2)] at hMean
  rw [integral_finsetSum b (fun i _ => hMean' i)] at hMean
  rw [(hω t ht x).2, ← hMean]
  simp only [centeredQuadraticBand, U]
  rw [Finset.sum_sub_distrib, sub_add_cancel]

private theorem quadratic_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (h : I.Admissible C₀ ϰ T₀) (hT : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := h
  exact ⟨a, b, ⟨c, d.trans hT⟩, e⟩

private theorem eventually_quadratic_recombine (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ _ =>
      ∀ᵐ ω ∂I.P, ∀ (m M : ℕ) (k : Fin 2), ∀ t ∈ Ioc 0 I.T, ∀ x,
        let F := cutoffQuadraticFullForcing I Q k ω m
        IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          t x z.1 z.2 (F z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
        Integrable (fun ξ => quadraticBandDuhamel I M (cutoffQuadraticFullForcing I Q k ξ m)
          t x) I.P ∧
        IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
          t x z.1 z.2 (cutoffQuadraticForcingMean I Q k m z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
        (∀ i : ℕ × ℕ, Integrable (fun ξ => quadraticBandDuhamel I M
          (cutoffQuadraticBandForcing I ϰ Q k ξ m i.1 i.2) t x) I.P) ∧
        quadraticBandDuhamel I M F t x =
          (∑ i ∈ quadraticInputScales I.T m, centeredQuadraticBand I ϰ Q k ω m M i.1 i.2 t x) +
            quadraticBandDuhamel I M (cutoffQuadraticForcingMean I Q k m) t x) := by
  have hF := eventually_cutoffQuadratic_bandForcing_version S hχ
  have hJ := eventually_cutoffQuadraticDuhamel_band_words13 S hχ
  unfold UniformBound at hF hJ ⊢
  filter_upwards [hF, hJ, eventually_cutoffQuadraticTerminalRow_bound S hχ] with C₀ hF hJ hR
  obtain ⟨A, c, hA, hc, hR⟩ := hR
  filter_upwards [hF, hJ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with ϰ hF hJ hϰ hϰ₁
  obtain ⟨T₁, hT₁, _, _, hF⟩ := hF
  obtain ⟨T₂, hT₂, _, _, hJ⟩ := hJ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ (show 0 < ϰ from hϰ).le hϰ₁ (by decide)
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, 1, one_pos, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  have hI₁ := quadratic_admissible_mono I hI (min_le_left _ _)
  have hI₂ := quadratic_admissible_mono I hI (min_le_right _ _)
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  have hK := isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  refine ae_all_iff.2 (fun m => ae_all_iff.2 (fun M => ae_all_iff.2 fun k => ?_))
  apply quadratic_recombine_one I hχ hB hK Q k m M
  · exact (cutoffQuadratic_forcing_sum I hχ hT₁.2 hκ hκ₁ hI₁).mono fun _ h => h m k Q
  · filter_upwards [hJ I hI₂] with ω he i t ht x
    exact quadraticBandRaw_dyadic_integrable I ϰ Q k ω m M i.1 i.2 ht x
      ((he m M i.1 i.2 k Q).2 [] (by decide) t ht x).1
  · let N := (2 : ℝ) ^ M
    let D := A * I.T ^ (-deltaLossOf ϰ) * N ^ (2 : ℕ)
    have hD : 0 ≤ D := mul_nonneg
      (mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)) (sq_nonneg _)
    refine ⟨D, fun t ht x s hs y => ?_⟩
    have he := hR I hT₁.2 hI₁ M [] (by decide) hs.1 ht x y
    change ‖dyadicKernel (yKernel I.q I.p) χ N t x s y‖ ≤ D * _ at he
    refine he.trans (mul_le_of_le_one_right hD ?_)
    by_cases hh : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem hh]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem hh]
      exact zero_le_one
  · intro i
    obtain ⟨f, hm, hi, _, hp, he⟩ := hF I hI₁ m i.1 i.2 k Q
    exact ⟨f, hm, hi, hp, he⟩

/-- Internal. The full forcing and its mean give integrable Duhamel rows, and the
band Duhamels are integrable in the sample variable before centering. -/
theorem cutoffQuadraticDuhamel_integrable (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ _ =>
      ∀ᵐ ω ∂I.P, ∀ m M : ℕ, ∀ k : Fin 2, ∀ t ∈ Ioc 0 I.T, ∀ x,
        let F (ξ : _) (s : ℝ) (y : Torus2) :=
          Q (I.L ξ m s y) (covD (yAct S) (I.B s) k (I.L ξ m s) y)
        let K (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
        let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
        IntegrableOn (fun z => K z (F ω z.1 z.2)) D ∧
        Integrable (fun ξ => dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) (F ξ) t x) I.P ∧
        IntegrableOn (fun z => K z (cutoffQuadraticForcingMean I Q k m z.1 z.2)) D ∧
        ∀ N₁ N₂ : ℕ,
          let U (ξ : _) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ M)
            (fun s y => Q ((I.D ϰ ξ m).ansatz.linear N₁ s y)
              (covD (yAct S) (I.B s) k ((I.D ϰ ξ m).ansatz.linear N₂ s) y)) t x
          Integrable U I.P ∧ AEStronglyMeasurable (fun ξ => U ξ - ∫ η, U η ∂I.P) I.P) := by
  have h := eventually_quadratic_recombine S hχ Q
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI
  filter_upwards [h I hI] with ω hw m M k t ht x
  have hd := hw m M k t ht x
  refine ⟨hd.1, hd.2.1, hd.2.2.1, fun N₁ N₂ => ?_⟩
  have hi := hd.2.2.2.1 (N₁, N₂)
  exact ⟨hi, hi.aestronglyMeasurable.sub aestronglyMeasurable_const⟩

private noncomputable def quadraticWindowBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m : ℕ) (i : ℕ × ℕ × ℕ) : Field Y :=
  if lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.1 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.2 then
    centeredQuadraticBand I ϰ Q k ω m i.1 i.2.1 i.2.2 else 0

private theorem centeredQuadraticBand_zero_plateau (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (i : ℕ × ℕ × ℕ) :
    let cap := max i.2.1 i.2.2
    (∀ ω m, m + 2 ≤ cap → quadraticWindowBand I ϰ Q k ω m i = 0) ∧
    (∀ ω m, cap + 3 ≤ m →
      quadraticWindowBand I ϰ Q k ω m i = quadraticWindowBand I ϰ Q k ω (cap + 3) i) := by
  intro cap
  have hZero (ω : Ω) (m : ℕ) (hm : m + 2 ≤ cap) :
      quadraticBandDuhamel I i.1 (cutoffQuadraticBandForcing I ϰ Q k ω m i.2.1 i.2.2) = 0 :=
    (cutoffQuadraticDuhamel_band_cutoff I hχ hρ ϰ Q k i.1 i.2.1 i.2.2 ω).1 m hm
  have hPlateau (ω : Ω) (m : ℕ) (hm : cap + 3 ≤ m) :
      quadraticBandDuhamel I i.1 (cutoffQuadraticBandForcing I ϰ Q k ω m i.2.1 i.2.2) =
        quadraticBandDuhamel I i.1
          (cutoffQuadraticBandForcing I ϰ Q k ω (cap + 3) i.2.1 i.2.2) :=
    (cutoffQuadraticDuhamel_band_cutoff I hχ hρ ϰ Q k i.1 i.2.1 i.2.2 ω).2 m hm
  constructor
  · intro ω m hm
    by_cases h : lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.1 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.2
    · rw [quadraticWindowBand, ite_eq_left h]
      funext t x
      simp only [centeredQuadraticBand, fun ξ => hZero ξ m hm, Pi.zero_apply, integral_zero,
        sub_zero]
    · exact ite_eq_right h
  · intro ω m hm
    by_cases h : lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.1 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.2
    · simp only [quadraticWindowBand, ite_eq_left h]
      funext t x
      dsimp only [centeredQuadraticBand]
      rw [hPlateau ω m hm, show (fun ξ =>
          quadraticBandDuhamel I i.1 (cutoffQuadraticBandForcing I ϰ Q k ξ m i.2.1 i.2.2) t x) =
        (fun ξ => quadraticBandDuhamel I i.1
          (cutoffQuadraticBandForcing I ϰ Q k ξ (cap + 3) i.2.1 i.2.2) t x) from
        funext fun ξ => congrFun (congrFun (hPlateau ξ m hm) t) x]
    · simp only [quadraticWindowBand, ite_eq_right h]

private noncomputable def centeredQuadraticSum (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m j : ℕ) : Field Y :=
  ∑ i ∈ quadraticInputScales I.T m, centeredQuadraticBand I ϰ Q k ω m j i.1 i.2

private theorem centeredQuadraticSum_eq_window (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m n j : ℕ) (hmn : m ≤ n) :
    centeredQuadraticSum I ϰ Q k ω m j =
      ∑ i ∈ (Finset.range (n + 2)).product (Finset.range (n + 2)),
        quadraticWindowBand I ϰ Q k ω m (j, i.1, i.2) := by
  classical
  let b := quadraticInputScales I.T m
  let r := (Finset.range (n + 2)).product (Finset.range (n + 2))
  have hb (i : ℕ × ℕ) :
      i ∈ b ↔ (i.1 < m + 2 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.1) ∧
        (i.2 < m + 2 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2) := by
    change i ∈ (cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1)) ↔ _
    rw [Finset.mem_product]
    simp only [cappedScales, Finset.mem_filter, Finset.mem_range]
  have hbr : b ⊆ r := fun i hi => Finset.mem_product.2
    ⟨Finset.mem_range.2 (by have := (hb i).1 hi |>.1.1; omega),
      Finset.mem_range.2 (by have := (hb i).1 hi |>.2.1; omega)⟩
  calc
    _ = ∑ i ∈ b, quadraticWindowBand I ϰ Q k ω m (j, i.1, i.2) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (ite_eq_left ⟨((hb i).1 hi).1.2, ((hb i).1 hi).2.2⟩).symm
    _ = _ := by
      apply Finset.sum_subset hbr
      intro i _ hi
      by_cases he : lowDyadicScale I.T ≤ (2 : ℝ) ^ i.1 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2
      · have hz : m + 2 ≤ max i.1 i.2 := by
          by_contra! hn
          exact hi ((hb i).2 ⟨⟨(le_max_left _ _).trans_lt hn, he.1⟩,
            ⟨(le_max_right _ _).trans_lt hn, he.2⟩⟩)
        exact (centeredQuadraticBand_zero_plateau I hχ hρ ϰ Q k (j, i.1, i.2)).1 ω m hz
      · exact ite_eq_right he

private noncomputable abbrev quadraticEnvelopeNorm (I : Inputs S χ Ω) (ϰ : ℝ)
    (U : (ℕ × ℕ × ℕ) → Field Y) :=
  ∑' i, solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ i.1) (U i)

private theorem centeredQuadraticSum_norm_le (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2)
    (ω : Ω) (m : ℕ) :
    solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 (centeredQuadraticSum I ϰ Q k ω m) ≤
      quadraticEnvelopeNorm I ϰ (quadraticWindowBand I ϰ Q k ω m) := by
  apply (solNorm_le_iff _ _ _).2
  intro j _
  rw [centeredQuadraticSum_eq_window I hχ hρ ϰ Q k ω m m j le_rfl]
  let r := (Finset.range (m + 2)).product (Finset.range (m + 2))
  refine (solBlockNorm_sum_le _ _ _ r _).trans ?_
  rw [quadraticEnvelopeNorm, tsum_prod']
  let f (j' : ℕ) := ∑' i : ℕ × ℕ,
    solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ j')
      (quadraticWindowBand I ϰ Q k ω m (j', i.1, i.2))
  exact (show _ ≤ f j from sum_le_tsum r).trans (le_tsum f j)

private theorem centeredQuadraticSum_diff_norm_le (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (ω : Ω) (m n : ℕ) :
    solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0
        (centeredQuadraticSum I ϰ Q k ω m - centeredQuadraticSum I ϰ Q k ω n) ≤
      quadraticEnvelopeNorm I ϰ
        (quadraticWindowBand I ϰ Q k ω m - quadraticWindowBand I ϰ Q k ω n) := by
  apply (solNorm_le_iff _ _ _).2
  intro j _
  change solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ j)
    (centeredQuadraticSum I ϰ Q k ω m j - centeredQuadraticSum I ϰ Q k ω n j) ≤ _
  rw [centeredQuadraticSum_eq_window I hχ hρ ϰ Q k ω m (max m n) j (le_max_left _ _),
    centeredQuadraticSum_eq_window I hχ hρ ϰ Q k ω n (max m n) j (le_max_right _ _),
    ← Finset.sum_sub_distrib]
  let r := (Finset.range (max m n + 2)).product (Finset.range (max m n + 2))
  refine (solBlockNorm_sum_le _ _ _ r _).trans ?_
  rw [quadraticEnvelopeNorm, tsum_prod']
  let f (j' : ℕ) := ∑' i : ℕ × ℕ,
    solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ j')
      (quadraticWindowBand I ϰ Q k ω m (j', i.1, i.2) -
        quadraticWindowBand I ϰ Q k ω n (j', i.1, i.2))
  exact (show _ ≤ f j from sum_le_tsum r).trans (le_tsum f j)

private theorem cutoffQuadratic_centered_envelope_control (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ k : Fin 2, Control I.P (fun ω m => quadraticWindowBand I ϰ Q k ω m)
        (quadraticEnvelopeNorm I ϰ) 2 (rawScale I.T ϰ C 2)) := by
  let h := cutoffQuadratic_centeredBand_solBlockNorm.{u} S hχ Q
  change UniformBound S χ _ at h
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h, self_mem_nhdsWithin] with ϰ h hϰ
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  let b (i : ℕ × ℕ × ℕ) :=
    ENNReal.ofReal (((2 : ℝ) ^ max i.1 (max i.2.1 i.2.2)) ^ (-kappaOf ϰ))
  have hb : (∑' i, b i) < ⊤ := cutoffQuadratic_normalizedBand_tsum_lt_top (pow_pos hϰ _)
  let C' := 5 * C * (∑' i, b i).toReal + 1
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨T₀, hT₀, C', hC', ?_⟩
  intro Ω _ I hI k
  let : IsProbabilityMeasure I.P := hI.1
  let U := fun ω m => quadraticWindowBand I ϰ Q k ω m
  let N := quadraticEnvelopeNorm I ϰ
  let B (i : ℕ × ℕ × ℕ) := solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ i.1)
  let A := C * I.T ^ (-lambda1Of ϰ)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hB (i : ℕ × ℕ × ℕ) (m : ℕ) :
      AEMeasurable (fun ω => B i (U ω m i)) I.P ∧ ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => B i (U ω m i)) (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal (A * p) * b i := by
    by_cases hi : lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.1 ∧ lowDyadicScale I.T ≤ (2 : ℝ) ^ i.2.2
    · have he := h I hI m i.1 i.2.1 i.2.2 k
      have hfun : (fun ω => B i (U ω m i)) =
          (fun ω => solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ i.1)
            (centeredQuadraticBand I ϰ Q k ω m i.1 i.2.1 i.2.2)) := by
        funext ω
        simp only [U, B, quadraticWindowBand, ite_eq_left hi]
      rw [hfun]
      refine ⟨he.1, fun p hp => ?_⟩
      have hh : ENNReal.ofReal (A * p) * b i =
          ENNReal.ofReal (C * p * I.T ^ (-lambda1Of ϰ) *
            ((2 : ℝ) ^ max i.1 (max i.2.1 i.2.2)) ^ (-kappaOf ϰ)) := by
        dsimp only [b]
        rw [← ENNReal.ofReal_mul (mul_nonneg hA (by linarith : 0 ≤ p))]
        congr 1
        dsimp [A]
        ring
      rw [hh]
      exact he.2 p hp
    · have he : (fun ω => B i (U ω m i)) = 0 := by
        funext ω
        simp only [U, quadraticWindowBand, ite_eq_right hi, B, solBlockNorm_zero, Pi.zero_apply]
      rw [he]
      refine ⟨aemeasurable_const, fun p _ => ?_⟩
      rw [eLpNorm_zero]
      exact zero_le
  have hl := cutoffQuadratic_control_of_summable_cutoffBands U N U B
    (fun i => max i.2.1 i.2.2) b hb hA
    (fun m => AEMeasurable.tsum fun i => (hB i m).1) (fun i m => (hB i m).1)
    (fun _ => solBlockNorm_zero _ _ _)
    (fun i v w => solBlockNorm_sub_le _ _ _ v w)
    (fun i m hm ω => (centeredQuadraticBand_zero_plateau I hχ hI.2.2.2.1 ϰ Q k i).1 ω m hm)
    (fun i m hm ω => (centeredQuadraticBand_zero_plateau I hχ hI.2.2.2.1 ϰ Q k i).2 ω m hm)
    (fun i m p hp => (hB i m).2 p hp)
    (ae_of_all _ fun _ _ => le_rfl) (ae_of_all _ fun _ _ => le_rfl)
  refine ⟨⟨hl.1.1, fun p hp => (hl.1.2 p hp).trans ?_⟩, hl.2⟩
  apply ENNReal.ofReal_le_ofReal
  simp only [rawScale, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_div_cancel_right₀
    _ (by norm_num : (2 : ℝ) ≠ 0), div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  calc
    _ = (5 * C * (∑' i, b i).toReal) * (I.T ^ (-lambda1Of ϰ) * p) := by dsimp [A]; ring
    _ ≤ C' * (I.T ^ (-lambda1Of ϰ) * p) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) (by linarith))
    _ = _ := by ring

private theorem quadratic_rawScale_two (T ϰ C : ℝ) :
    rawScale T ϰ C 2 = C * T ^ (-lambda1Of ϰ) := by
  unfold rawScale
  congr 2
  push_cast
  ring

private theorem quadratic_solNorm_congr (I : Inputs S χ Ω) (α : ℝ)
    {f g : ℕ → Field Y} (h : ∀ j t, t ∈ Ioc 0 I.T → ∀ x, f j t x = g j t x) :
    solNorm (yAct S) I.B I.T α 0 f = solNorm (yAct S) I.B I.T α 0 g := by
  unfold solNorm
  refine iSup_congr fun j => iSup_congr fun _ => ?_
  exact solBlockNorm_congr_Ioc _ _ _ (fun t ht => funext (h j t ht))

private theorem quadratic_moment_add {P : Measure Ω} {F G : Ω → ℝ≥0∞} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : Moment P F 2 A) (hG : Moment P G 2 B) :
    Moment P (fun ω => F ω + G ω) 2 (A + B) := by
  refine ⟨hF.1.add hG.1, fun p hp => ?_⟩
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  refine (eLpNorm_add_le (f := F) (g := G) hp').trans
    ((add_le_add (hF.2 p hp) (hG.2 p hp)).trans_eq ?_)
  have h := Real.rpow_nonneg (show 0 ≤ p by linarith) (((2 : ℕ) : ℝ) / 2)
  rw [← ENNReal.ofReal_add (mul_nonneg hA h) (mul_nonneg hB h), add_mul]

private theorem cutoffQuadratic_full_envelope (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hMean : RemainingWeightedMean.{u} S χ Q) :
    UniformBound.{u} S χ (fun I ϰ C =>
      let α := 1 - 2 * kappaOf ϰ
      let N := solNorm (yAct S) I.B I.T α 0
      ∀ k : Fin 2,
        let X ω m j := quadraticBandDuhamel I j (cutoffQuadraticFullForcing I Q k ω m)
        ∃ Z : _ → ℝ≥0∞, Moment I.P Z 2 (rawScale I.T ϰ C 2) ∧
          (∀ᵐ ω ∂I.P, ∀ m, N (X ω m) ≤ Z ω) ∧
          ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ => N (X ω mm.1 - X ω mm.2)) atTop (𝓝 0)) := by
  have hBand := cutoffQuadratic_centered_envelope_control S hχ Q
  have hRe := eventually_quadratic_recombine S hχ Q
  have hMd := cutoffQuadratic_mean_solNorm_le S hχ Q hMean
  have hMc := cutoffQuadratic_mean_solNorm_cauchy S hχ Q hMean
  unfold UniformBound at hBand hRe hMd hMc ⊢
  filter_upwards [hBand, hRe, hMd, hMc] with C₀ b r d c
  filter_upwards [b, r, d, c] with ϰ b r d c
  obtain ⟨Tb, hTb, Cb, hCb, b⟩ := b
  obtain ⟨Tr, hTr, _, _, r⟩ := r
  obtain ⟨Td, hTd, Cd, hCd, d⟩ := d
  obtain ⟨Tc, hTc, _, _, c⟩ := c
  let T₀ := min (min Tb Tr) (min Td Tc)
  have h₁ : T₀ ≤ Tb := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : T₀ ≤ Tr := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : T₀ ≤ Td := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : T₀ ≤ Tc := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T₀, ⟨lt_min (lt_min hTb.1 hTr.1) (lt_min hTd.1 hTc.1), h₁.trans hTb.2⟩,
    Cb + Cd, add_pos hCb hCd, ?_⟩
  intro Ω _ I hI α N k X
  let : IsProbabilityMeasure I.P := hI.1
  have hIb := quadratic_admissible_mono I hI h₁
  have hIr := quadratic_admissible_mono I hI h₂
  have hId := quadratic_admissible_mono I hI h₃
  have hIc := quadratic_admissible_mono I hI h₄
  let E (ω : Ω) := ⨆ m, quadraticEnvelopeNorm I ϰ (quadraticWindowBand I ϰ Q k ω m)
  let F ω m := centeredQuadraticSum I ϰ Q k ω m
  let G m j := quadraticBandDuhamel I j (cutoffQuadraticForcingMean I Q k m)
  let A := rawScale I.T ϰ Cd 2
  let Z ω := E ω + ENNReal.ofReal A
  have hA : 0 ≤ A := by
    change 0 ≤ rawScale I.T ϰ Cd 2
    rw [quadratic_rawScale_two]
    exact mul_nonneg hCd.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hA' : 0 ≤ rawScale I.T ϰ Cb 2 := by
    rw [quadratic_rawScale_two]
    exact mul_nonneg hCb.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hGa : Moment I.P (fun _ : Ω => ENNReal.ofReal A) 2 A := by
    refine ⟨aemeasurable_const, fun p hp => ?_⟩
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne' (NeZero.ne _)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
    apply ENNReal.ofReal_le_ofReal
    norm_num
    exact le_mul_of_one_le_right hA (by linarith)
  have hZ := quadratic_moment_add hA' hA (b I hIb k).1 hGa
  have hEq : ∀ᵐ ω ∂I.P, ∀ m j t, t ∈ Ioc 0 I.T → ∀ x,
      X ω m j t x = (F ω m + G m) j t x := by
    filter_upwards [r I hIr] with ω hw m j t ht x
    simpa only [X, F, G, Pi.add_apply, centeredQuadraticSum, Finset.sum_apply]
      using (hw m j k t ht x).2.2.2.2
  refine ⟨Z, ?_, ?_, ?_⟩
  · have he : rawScale I.T ϰ Cb 2 + A = rawScale I.T ϰ (Cb + Cd) 2 := by
      simp only [A, quadratic_rawScale_two, add_mul]
    exact he ▸ hZ
  · filter_upwards [hEq] with ω hw m
    have he := quadratic_solNorm_congr I α (hw m)
    apply he.trans_le
    apply (solNorm_add_le _ _ _ _).trans
    refine add_le_add ((centeredQuadraticSum_norm_le I hχ hI.2.2.2.1 ϰ Q k ω m).trans ?_)
      (d I hId k m)
    exact le_iSup (fun m => quadraticEnvelopeNorm I ϰ (quadraticWindowBand I ϰ Q k ω m)) m
  · filter_upwards [hEq, (b I hIb k).2.2] with ω hw hb
    have hMean := c I hIc k
    have hBound (mm : ℕ × ℕ) :
        N (X ω mm.1 - X ω mm.2) ≤
          quadraticEnvelopeNorm I ϰ
            (quadraticWindowBand I ϰ Q k ω mm.1 - quadraticWindowBand I ϰ Q k ω mm.2) +
          N (G mm.1 - G mm.2) := by
      have he : N (X ω mm.1 - X ω mm.2) =
          N ((F ω mm.1 - F ω mm.2) + (G mm.1 - G mm.2)) := by
        apply quadratic_solNorm_congr
        intro j t ht x
        simp only [Pi.sub_apply, Pi.add_apply, hw mm.1 j t ht x, hw mm.2 j t ht x]
        abel
      rw [he]
      exact (solNorm_add_le _ _ _ _).trans (add_le_add
        (centeredQuadraticSum_diff_norm_le I hχ hI.2.2.2.1 ϰ Q k ω mm.1 mm.2) le_rfl)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hb.add hMean) (.of_forall fun _ => zero_le)
      (.of_forall hBound)

private theorem eventually_quadratic_full_lifts (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{u} S χ (fun I ϰ _ =>
      ∀ᵐ ω ∂I.P, ∀ m M : ℕ, ∀ t ∈ Ioc 0 I.T, ∀ x,
        (∑ k, quadraticBandDuhamel I M (cutoffQuadraticFullForcing I (derivativeConnQ S k) k ω m)
          t x) = yInl ((I.D ϰ ω m).ansatz.quadraticConn M t x) ∧
        (∑ k, quadraticBandDuhamel I M
          (cutoffQuadraticFullForcing I (derivativeHiggsCurrentQ S k) k ω m) t x) =
            yInl ((I.D ϰ ω m).ansatz.quadraticHiggsCurrent M t x) ∧
        (∑ k, quadraticBandDuhamel I M
          (cutoffQuadraticFullForcing I (derivativeMixedQ S k) k ω m) t x) =
            yInr ((I.D ϰ ω m).ansatz.quadraticMixed M t x)) := by
  have hJ := eventually_cutoffQuadraticDuhamel_band_words13 S hχ
  unfold UniformBound at hJ ⊢
  filter_upwards [hJ] with C₀ hJ
  filter_upwards [hJ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with ϰ hJ hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, hJ⟩ := hJ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ (show 0 < ϰ from hϰ).le hϰ₁ (by decide)
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI
  filter_upwards [hJ I hI, cutoffQuadratic_forcing_sum I hχ hT₀.2 hκ hκ₁ hI] with ω hR hS
  intro m M t ht x
  apply quadratic_full_sum_lifts I ϰ ω m M t x
  intro Q k
  let b := quadraticInputScales I.T m
  let E := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
  let R (z : ℝ × Torus2) := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ M) t x z.1 z.2
  have hi : IntegrableOn (fun z => ∑ i ∈ b, R z
      (cutoffQuadraticBandForcing I ϰ Q k ω m i.1 i.2 z.1 z.2)) E :=
    integrable_finsetSum _ (fun i _ => quadraticBandRaw_dyadic_integrable I ϰ Q k ω m M i.1 i.2
      ht x ((hR m M i.1 i.2 k Q).2 [] (by decide) t ht x).1)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
    MeasurableSet E)] with z hz
  rw [hS m k Q z.1 ⟨hz.1.1, hz.1.2.le.trans ht.2⟩ z.2]
  exact (map_sum (R z) _ _).symm

private theorem quadraticUniformBound_family {a : Type*} [Finite a] [Nonempty a]
    {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    (P : a → (∀ {Ω : Type u} [MeasurableSpace Ω], Inputs S χ Ω → ℝ → ℝ → Prop))
    (h : ∀ i, UniformBound.{u} S χ (P i)) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C : a → ℝ, (∀ i, 0 < C i) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → ∀ i, P i I ϰ (C i) := by
  classical
  let : Fintype a := Fintype.ofFinite a
  have h' : ∀ᶠ C₀ : ℝ in atTop, ∀ i : a, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → P i I ϰ C := by
    simpa only [mem_univ, true_implies] using (Set.finite_univ.eventually_all.2 fun i _ => h i)
  filter_upwards [h'] with C₀ h₀
  have h₁ : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ∀ i : a,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ C > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ → P i I ϰ C := by
    simpa only [mem_univ, true_implies] using (Set.finite_univ.eventually_all.2 fun i _ => h₀ i)
  filter_upwards [h₁] with ϰ h₁
  choose T hT C hC H using h₁
  let T₀ := Finset.univ.inf' Finset.univ_nonempty T
  have hle (i : a) : T₀ ≤ T i := Finset.inf'_le _ (Finset.mem_univ _)
  let i₀ : a := Classical.arbitrary a
  refine ⟨T₀, ⟨(Finset.lt_inf'_iff _).2 fun i _ => (hT i).1, (hle i₀).trans (hT i₀).2⟩,
    C, hC, ?_⟩
  intro Ω _ I hI i
  exact H i I (quadratic_admissible_mono I hI (hle i))

private theorem quadratic_sector_control (I : Inputs S χ Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (e : E →L[ℝ] Y) (ϰ C₀ C₁ C : ℝ)
    (hT : 0 ≤ I.T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC : C₀ + C₁ ≤ C)
    (U : Ω → ℕ → ℕ → Field E) (X₀ X₁ : Ω → ℕ → ℕ → Field Y)
    (hMeas : ∀ m, AEMeasurable
      (fun ω => solNorm act I.B I.T (1 - 2 * kappaOf ϰ) 0 (U ω m)) I.P)
    (hIso : ∀ j (f : Field E),
      solBlockNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ j) (fun t x => e (f t x)) =
        solBlockNorm act I.B I.T (1 - 2 * kappaOf ϰ) 0 ((2 : ℝ) ^ j) f)
    (he : ∀ᵐ ω ∂I.P, ∀ m j t, t ∈ Ioc 0 I.T → ∀ x,
      e (U ω m j t x) = X₀ ω m j t x + X₁ ω m j t x)
    (h₀ : ∃ Z : Ω → ℝ≥0∞, Moment I.P Z 2 (rawScale I.T ϰ C₀ 2) ∧
      (∀ᵐ ω ∂I.P, ∀ m, solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 (X₀ ω m) ≤ Z ω) ∧
      ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
        solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 (X₀ ω mm.1 - X₀ ω mm.2)) atTop (𝓝 0))
    (h₁ : ∃ Z : Ω → ℝ≥0∞, Moment I.P Z 2 (rawScale I.T ϰ C₁ 2) ∧
      (∀ᵐ ω ∂I.P, ∀ m, solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 (X₁ ω m) ≤ Z ω) ∧
      ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
        solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 (X₁ ω mm.1 - X₁ ω mm.2)) atTop (𝓝 0)) :
    Control I.P U (solNorm act I.B I.T (1 - 2 * kappaOf ϰ) 0) 2 (rawScale I.T ϰ C 2) := by
  obtain ⟨Z₀, hM₀, hDom₀, hLim₀⟩ := h₀
  obtain ⟨Z₁, hM₁, hDom₁, hLim₁⟩ := h₁
  let α := 1 - 2 * kappaOf ϰ
  let N := solNorm act I.B I.T α 0
  let N' := solNorm (yAct S) I.B I.T α 0
  have hEq (f : ℕ → Field E) : N f = N' (fun j t x => e (f j t x)) := by
    unfold N N' solNorm
    exact iSup_congr fun j => iSup_congr fun _ => (hIso j (f j)).symm
  have hSup : AEMeasurable (fun ω => ⨆ m, N (U ω m)) I.P := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · have hh : ∀ᵐ ω ∂I.P, (⨆ m, N (U ω m)) ≤ Z₀ ω + Z₁ ω := by
      filter_upwards [he, hDom₀, hDom₁] with ω hω hd₀ hd₁
      refine iSup_le fun m => ?_
      rw [hEq]
      change solNorm (yAct S) I.B I.T α 0 (fun j t x => e (U ω m j t x)) ≤ _
      rw [quadratic_solNorm_congr I α (hω m)]
      exact (solNorm_add_le _ _ _ _).trans (add_le_add (hd₀ m) (hd₁ m))
    have hscale := fun a : ℝ => quadratic_rawScale_two I.T ϰ a
    have ht := Real.rpow_nonneg hT (-lambda1Of ϰ)
    have hM := quadratic_moment_add (hscale C₀ ▸ mul_nonneg hC₀ ht)
      (hscale C₁ ▸ mul_nonneg hC₁ ht) hM₀ hM₁
    refine (eLpNorm_mono_enorm_ae (g := fun ω => Z₀ ω + Z₁ ω) hSup.aestronglyMeasurable
      (hh.mono fun _ h => by simpa only [enorm_eq_self] using h)).trans ((hM.2 p hp).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    simp only [hscale, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht)
      (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [he, hLim₀, hLim₁] with ω hω h0 h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h0.add h1) (.of_forall fun _ => zero_le) ?_
    refine .of_forall fun mm => ?_
    change N (U ω mm.1 - U ω mm.2) ≤ _
    rw [hEq]
    change solNorm (yAct S) I.B I.T α 0 (fun j t x => e ((U ω mm.1 - U ω mm.2) j t x)) ≤ _
    have hw : ∀ j t, t ∈ Ioc 0 I.T → ∀ x,
        e ((U ω mm.1 - U ω mm.2) j t x) =
          ((X₀ ω mm.1 - X₀ ω mm.2) + (X₁ ω mm.1 - X₁ ω mm.2)) j t x := by
      intro j t ht x
      simp only [Pi.sub_apply, map_sub, hω mm.1 j t ht x, hω mm.2 j t ht x, Pi.add_apply]
      abel
    rw [quadratic_solNorm_congr I α hw]
    exact solNorm_add_le _ _ _ _

/-- Internal. The weighted trace-zero expectation, together with the centered
band estimates, controls the three quadratic cutoff fields. -/
theorem cutoffQuadraticSolNorms_control_of_weightedMean (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    (hMean : ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      (∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i)) = 0 →
      RemainingWeightedMean.{u} S χ Q) :
    UniformBound.{u} S χ (fun I ϰ C =>
      let α := 1 - 2 * kappaOf ϰ
      let M := rawScale I.T ϰ C 2
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticConn)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticHiggsCurrent)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticMixed)
        (solNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) I.B I.T α 0) 2 M) := by
  let Q : Fin 3 → Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y := Fin.cases (derivativeConnQ S)
    (Fin.cases (derivativeHiggsCurrentQ S) (fun _ => derivativeMixedQ S))
  have hQ (i : Fin 3) (k : Fin 2) : RemainingWeightedMean.{u} S χ (Q i k) := by
    have hE := derivativeQ_equivariant S k
    have hT := derivativeQ_trace S k (stdOrthonormalBasis ℝ Y)
    fin_cases i
    · exact hMean _ hE.1 hT.1
    · exact hMean _ hE.2.1 hT.2.1
    · exact hMean _ hE.2.2 hT.2.2
  have hEnv := quadraticUniformBound_family (a := Fin 3 × Fin 2) _
    (fun i => cutoffQuadratic_full_envelope S hχ (Q i.1 i.2) (hQ i.1 i.2))
  have hMeas := cutoffQuadraticSolNorms_cutoffSup_measurable S hχ
  have hLift := eventually_quadratic_full_lifts S hχ
  unfold UniformBound at hMeas hLift ⊢
  filter_upwards [hEnv, hMeas, hLift] with C₀ hEnv hMeas hLift
  filter_upwards [hEnv, hMeas, hLift] with ϰ hEnv hMeas hLift
  obtain ⟨Te, hTe, C, hC, hEnv⟩ := hEnv
  obtain ⟨Tm, hTm, _, _, hMeas⟩ := hMeas
  obtain ⟨Tl, hTl, _, _, hLift⟩ := hLift
  let T₀ := min Te (min Tm Tl)
  have h₁ : T₀ ≤ Te := min_le_left _ _
  have h₂ : T₀ ≤ Tm := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : T₀ ≤ Tl := (min_le_right _ _).trans (min_le_right _ _)
  let A (i : Fin 3) := C (i, 0) + C (i, 1)
  have hA (i : Fin 3) : 0 < A i := add_pos (hC _) (hC _)
  let C' := A 0 + A 1 + A 2
  have hC' : 0 < C' := add_pos (add_pos (hA 0) (hA 1)) (hA 2)
  refine ⟨T₀, ⟨lt_min hTe.1 (lt_min hTm.1 hTl.1), h₁.trans hTe.2⟩, C', hC', ?_⟩
  intro Ω _ I hI α M
  have hIe := quadratic_admissible_mono I hI h₁
  have hIm := quadratic_admissible_mono I hI h₂
  have hIl := quadratic_admissible_mono I hI h₃
  let X (i : Fin 3) (k : Fin 2) (ω : Ω) (m j : ℕ) :=
    quadraticBandDuhamel I j (cutoffQuadraticFullForcing I (Q i k) k ω m)
  have hE (i : Fin 3) (k : Fin 2) := hEnv I hIe (i, k) k
  have hMe := (hMeas I hIm).1
  have hL := hLift I hIl
  have hAc (i : Fin 3) : A i ≤ C' := by
    have ha0 := (hA 0).le
    have ha1 := (hA 1).le
    have ha2 := (hA 2).le
    fin_cases i
    · change A 0 ≤ A 0 + A 1 + A 2
      linarith only [ha1, ha2]
    · change A 1 ≤ A 0 + A 1 + A 2
      linarith only [ha0, ha2]
    · change A 2 ≤ A 0 + A 1 + A 2
      linarith only [ha0, ha1]
  have hQ₀ : Q 0 = derivativeConnQ S := rfl
  have hQ₁ : Q 1 = derivativeHiggsCurrentQ S := rfl
  have hQ₂ : Q 2 = derivativeMixedQ S := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine quadratic_sector_control I (oneFormAct S.bracket) yInl ϰ
      (C (0, 0)) (C (0, 1)) C' hI.2.2.1.1.le (hC _).le (hC _).le (hAc 0)
      _ (X 0 0) (X 0 1) (fun m => (hMe m).1)
      (fun j f => solBlockNorm_yInl S I.B I.T α 0 ((2 : ℝ) ^ j) f) ?_ (hE 0 0) (hE 0 1)
    filter_upwards [hL] with ω hw m j t ht x
    simpa only [X, hQ₀, Fin.sum_univ_two] using ((hw m j t ht x).1).symm
  · refine quadratic_sector_control I (oneFormAct S.bracket) yInl ϰ
      (C (1, 0)) (C (1, 1)) C' hI.2.2.1.1.le (hC _).le (hC _).le (hAc 1)
      _ (X 1 0) (X 1 1) (fun m => (hMe m).2.1)
      (fun j f => solBlockNorm_yInl S I.B I.T α 0 ((2 : ℝ) ^ j) f) ?_ (hE 1 0) (hE 1 1)
    filter_upwards [hL] with ω hw m j t ht x
    simpa only [X, hQ₁, Fin.sum_univ_two] using ((hw m j t ht x).2.1).symm
  · refine quadratic_sector_control I ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) yInr ϰ
      (C (2, 0)) (C (2, 1)) C' hI.2.2.1.1.le (hC _).le (hC _).le (hAc 2)
      _ (X 2 0) (X 2 1) (fun m => (hMe m).2.2)
      (fun j f => solBlockNorm_yInr S I.B I.T α 0 ((2 : ℝ) ^ j) f) ?_ (hE 2 0) (hE 2 1)
    filter_upwards [hL] with ω hw m j t ht x
    simpa only [X, hQ₂, Fin.sum_univ_two] using ((hw m j t ht x).2.2).symm

/-- Internal (#106). The three quadratic Duhamel fields of the cutoff ansatz are controlled in
the solution norm with exponent `1 − 2κ` at chaos degree 2 (plan §9). -/
theorem cutoffQuadraticSolNorms_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      let α := 1 - 2 * kappaOf ϰ
      let M := rawScale I.T ϰ C 2
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticConn)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticHiggsCurrent)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticMixed)
        (solNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) I.B I.T α 0) 2 M) :=
  cutoffQuadraticSolNorms_control_of_weightedMean S _hχ
    (fun Q hQ hTrace => cutoffQuadraticWeightedMean_bound S _hχ Q hQ hTrace)

end YangMillsGlobal.Proofs.CutoffEnhancement
