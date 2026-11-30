/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeWickTwo
public import YangMillsGlobal.Stochastic.CutoffDerivativeWick

import YangMillsGlobal.LocalTheory.SolutionNorms
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Three-noise kernels of the actual centered derivative bands -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement
section Cutoff

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "ι" => Fin (Module.finrank ℝ Y)
local notation "Z" => ℝ × Torus2
local notation "D" => ι × Z
local notation "D₃" => D × D × D

/-- Internal. The three ordered slots use the same time-space and noise-coordinate measure. -/
@[expose] noncomputable def cutoffWickNoiseMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℝ) : Measure (Fin (Module.finrank ℝ E) × Z) :=
  Measure.count.prod ((volume : Measure Z).restrict (Ioc 0 T ×ˢ (univ : Set Torus2)))

private theorem isFiniteMeasure_noiseSlab (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℝ) : IsFiniteMeasure (cutoffWickNoiseMeasure E T) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ofReal_lt_top⟩
  rw [cutoffWickNoiseMeasure, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  infer_instance

/-- Internal. The actual scalar three-noise kernel before the source integral. -/
@[expose] noncomputable def cutoffDerivativeBandKernelSection (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (t : Z) (z : Z) (v : D₃) : ℝ :=
  let e := stdOrthonormalBasis ℝ Y
  ℓ (cutoffDerivativeSourceKernel I (i + 3) i none t z
      (Q (cutoffDerivativeSourceKernel I m p none z v.1.2 (e v.1.1))
        (cutoffDerivativeSourceKernel I m q (some k) z v.2.1.2 (e v.2.1.1))) ⊗ₜ[ℝ]
    cutoffDerivativeSourceKernel I m j (some l) t v.2.2.2 (e v.2.2.1))

/-- Internal. The actual scalar kernel of a centered cubic band in the three ordered slots. -/
@[expose] noncomputable def cutoffDerivativeBandTestKernel (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (t : Z) (v : D₃) : ℝ :=
  let e := stdOrthonormalBasis ℝ Y
  ℓ (cutoffDerivativeTwoNoiseKernel I Q k m i p q t.1 t.2 (e v.1.1) (e v.2.1.1)
      (v.1.2, v.2.1.2) ⊗ₜ[ℝ]
    cutoffDerivativeSourceKernel I m j (some l) t v.2.2.2 (e v.2.2.1))

private theorem stronglyMeasurable_bandKernelSection (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ) :
    StronglyMeasurable (fun u : Z × Z × D₃ =>
      cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ u.1 u.2.1 u.2.2) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let U := Z × Z × D₃
  let e := stdOrthonormalBasis ℝ Y
  have he : Measurable e := measurable_of_countable _
  have hV {f g : U → Z} {d : U → ι} (hf : Measurable f) (hg : Measurable g)
      (hd : Measurable d) (m b : ℕ) (w : Option (Fin 2)) :
      StronglyMeasurable (fun u => cutoffDerivativeSourceKernel I m b w (f u) (g u) (e (d u))) := by
    have h := (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m b w).comp_measurable
      (hf.prodMk hg)
    exact (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable (h.prodMk (he.comp hd).stronglyMeasurable)
  have ht : Measurable (fun u : U => u.1) := measurable_fst
  have hz : Measurable (fun u : U => u.2.1) := measurable_fst.comp measurable_snd
  have h₁ : Measurable (fun u : U => u.2.2.1) := measurable_fst.comp
    (measurable_snd.comp measurable_snd)
  have h₂ : Measurable (fun u : U => u.2.2.2.1) := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h₃ : Measurable (fun u : U => u.2.2.2.2) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hp := hV hz (measurable_snd.comp h₁) (measurable_fst.comp h₁) m p none
  have hq := hV hz (measurable_snd.comp h₂) (measurable_fst.comp h₂) m q (some k)
  have hj := hV ht (measurable_snd.comp h₃) (measurable_fst.comp h₃) m j (some l)
  have hQ := Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable (hp.prodMk hq)
  have hA := (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (i + 3) i
    none).comp_measurable (ht.prodMk hz)
  have hAQ := (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
    p.1 p.2)).comp_stronglyMeasurable (hA.prodMk hQ)
  exact ℓ.continuous.comp_stronglyMeasurable
    ((TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hAQ.prodMk hj))

private noncomputable def cutoffDerivativeBandSectionForcing (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i p q : ℕ) (t z : Z) (v : D₃) : Y :=
  let e := stdOrthonormalBasis ℝ Y
  cutoffDerivativeSourceKernel I (i + 3) i none t z
    (Q (cutoffDerivativeSourceKernel I m p none z v.1.2 (e v.1.1))
      (cutoffDerivativeSourceKernel I m q (some k) z v.2.1.2 (e v.2.1.1)))

private theorem cutoffDerivativeBandSectionForcing_bound (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i p q : ℕ) (t : Z)
    (M : ℕ → ℕ → Option (Fin 2) → ℝ)
    (hM : ∀ m b w z v, ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ M m b w) :
    ∃ B : ℝ, ∀ z v, ‖cutoffDerivativeBandSectionForcing I Q k m i p q t z v‖ ≤ B := by
  let e := stdOrthonormalBasis ℝ Y
  let P (z : Z) (v : D₃) := cutoffDerivativeSourceKernel I m p none z v.1.2 (e v.1.1)
  let N (z : Z) (v : D₃) := cutoffDerivativeSourceKernel I m q (some k) z v.2.1.2 (e v.2.1.1)
  let A (z : Z) := cutoffDerivativeSourceKernel I (i + 3) i none t z
  let J (z : Z) (v : D₃) := A z (Q (P z v) (N z v))
  obtain ⟨C, hC, hQ₀⟩ := exists_pos_bilinear_enorm_bound Q
  let B := M (i + 3) i none * (C * M m p none * M m q (some k))
  have hLeg (m b : ℕ) (w : Option (Fin 2)) (z v : Z) (a : ι) :
      ‖cutoffDerivativeSourceKernel I m b w z v (e a)‖ ≤ M m b w := by
    have hp := (cutoffDerivativeSourceKernel I m b w z v).le_opNorm (e a)
    rw [e.orthonormal.norm_eq_one, mul_one] at hp
    exact hp.trans (hM m b w z v)
  refine ⟨B, fun z v => ?_⟩
  have hQ : ‖Q (P z v) (N z v)‖ ≤ C * ‖P z v‖ * ‖N z v‖ := by
    apply (ofReal_le_ofReal_iff (by positivity)).1
    rw [ofReal_norm, ofReal_mul (by positivity), ofReal_mul hC.le, ofReal_norm, ofReal_norm]
    exact hQ₀ _ _
  have hp : ‖P z v‖ ≤ M m p none := hLeg m p none z v.1.2 v.1.1
  have hn : ‖N z v‖ ≤ M m q (some k) := hLeg m q (some k) z v.2.1.2 v.2.1.1
  have ha := hM (i + 3) i none t z
  have h1 := mul_le_mul_of_nonneg_left hp hC.le
  have h2 := mul_le_mul h1 hn (norm_nonneg _) (mul_nonneg hC.le ((norm_nonneg _).trans hp))
  exact ((A z).le_opNorm _).trans
    (mul_le_mul ha (hQ.trans h2) (norm_nonneg _) ((A z).opNorm_nonneg.trans ha))

private theorem stronglyMeasurable_bandSectionForcing_slice (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i p q : ℕ) (t : Z) (v : D₃) :
    StronglyMeasurable (fun z => cutoffDerivativeBandSectionForcing I Q k m i p q t z v) := by
  let e := stdOrthonormalBasis ℝ Y
  let A (z : Z) := cutoffDerivativeSourceKernel I (i + 3) i none t z
  have hm (m b : ℕ) (w : Option (Fin 2)) (u : Z) (a : ι) :
      StronglyMeasurable (fun z => cutoffDerivativeSourceKernel I m b w z u (e a)) := by
    have hh := (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m b w).comp_measurable
      (measurable_prodMk_right (y := u))
    exact (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable (hh.prodMk stronglyMeasurable_const)
  have hA : StronglyMeasurable A :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (i + 3) i none).comp_measurable
      (measurable_prodMk_left (x := t))
  have hQ := Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
    ((hm m p none v.1.2 v.1.1).prodMk (hm m q (some k) v.2.1.2 v.2.1.1))
  exact
    (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable (hA.prodMk hQ)

private theorem integral_bandKernelSection
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ) (t : Z) (ht : t.1 ∈ Ioc 0 I.T)
    (M : ℕ → ℕ → Option (Fin 2) → ℝ)
    (hM : ∀ m b w z v, ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ M m b w) :
    let μ := (volume : Measure Z).restrict (Ioo 0 t.1 ×ˢ (univ : Set Torus2))
    let τ := cutoffWickNoiseMeasure Y I.T
    let K (p' : Z × D₃) := cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ t p'.1 p'.2
    MemLp K 2 (μ.prod (τ.prod (τ.prod τ))) ∧
    ∀ v : D₃, (∫ z, K (z, v) ∂μ) = cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ t v := by
  intro μ τ K
  let : IsFiniteMeasure τ := isFiniteMeasure_noiseSlab Y I.T
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t.1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  let e := stdOrthonormalBasis ℝ Y
  let P (z : Z) (v : D₃) := cutoffDerivativeSourceKernel I m p none z v.1.2 (e v.1.1)
  let N (z : Z) (v : D₃) := cutoffDerivativeSourceKernel I m q (some k) z v.2.1.2 (e v.2.1.1)
  let W (v : D₃) := cutoffDerivativeSourceKernel I m j (some l) t v.2.2.2 (e v.2.2.1)
  let A (z : Z) := cutoffDerivativeSourceKernel I (i + 3) i none t z
  let J := cutoffDerivativeBandSectionForcing I Q k m i p q t
  obtain ⟨B, hJ⟩ := cutoffDerivativeBandSectionForcing_bound I Q k m i p q t M hM
  have hW (v : D₃) : ‖W v‖ ≤ M m j (some l) := by
    exact ((cutoffDerivativeSourceKernel I m j (some l) t v.2.2.2).le_opNorm _).trans
      (by rw [e.orthonormal.norm_eq_one, mul_one]; exact hM m j (some l) t v.2.2.2)
  have hKm : StronglyMeasurable K := by
    let f (v : Z × D₃) : Z × Z × D₃ := (t, v)
    have hf : Measurable f := measurable_prodMk_left
    change StronglyMeasurable ((fun u : Z × Z × D₃ =>
      cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ u.1 u.2.1 u.2.2) ∘ f)
    exact (stronglyMeasurable_bandKernelSection I hχ hI Q k l m i j p q ℓ).comp_measurable hf
  refine ⟨MemLp.of_bound hKm.aestronglyMeasurable (‖ℓ‖ * (B * M m j (some l))) ?_, ?_⟩
  · exact ae_of_all _ fun v => by
      change ‖ℓ (J v.1 v.2 ⊗ₜ[ℝ] W v.2)‖ ≤ _
      refine (ℓ.le_opNorm _).trans ?_
      rw [TensorProduct.norm_tmul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hJ v.1 v.2) (hW v.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hJ v.1 v.2))) (norm_nonneg _)
  · intro v
    let C' := ((TensorProduct.mk ℝ Y Y).flip (W v)).toContinuousLinearMap
    let L := ℓ.comp C'
    have hJm := stronglyMeasurable_bandSectionForcing_slice I hχ hI Q k m i p q t v
    have hJI : Integrable (fun z => J z v) μ :=
      Integrable.of_bound hJm.aestronglyMeasurable B (ae_of_all _ fun z => hJ z v)
    have he : (∫ z, J z v ∂μ) = cutoffDerivativeTwoNoiseKernel I Q k m i p q t.1 t.2
        (e v.1.1) (e v.2.1.1) (v.1.2, v.2.1.2) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod MeasurableSet.univ)]
        with z hz
      change A z (Q (P z v) (N z v)) =
        dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t.1 t.2 z.1 z.2 (Q (P z v) (N z v))
      have h : (t, z) ∈ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
        ⟨hz.1.1, hz.1.2, ht.2⟩
      simp only [A, cutoffDerivativeSourceKernel, indicator_of_mem h, Option.elim_none]
      rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl]
    change (∫ z, L (J z v) ∂μ) = L (cutoffDerivativeTwoNoiseKernel I Q k m i p q t.1 t.2
      (e v.1.1) (e v.2.1.1) (v.1.2, v.2.1.2))
    rw [L.integral_comp_comm hJI]
    exact congrArg L he

private noncomputable def bandNoiseLeg (I : Inputs S χ Ω) (k l : Fin 2)
    (m j p q : ℕ) (t z : Z) (r : Fin 3) (v : Z) : Y →L[ℝ] Y :=
  ![cutoffDerivativeSourceKernel I m p none z v,
    cutoffDerivativeSourceKernel I m q (some k) z v,
    cutoffDerivativeSourceKernel I m j (some l) t v] r

private noncomputable def bandNoiseCoordinate (I : Inputs S χ Ω) (k l : Fin 2)
    (m j p q : ℕ) (t z : Z) (a : ι) (r : Fin 3) (v : D) : ℝ :=
  let e := stdOrthonormalBasis ℝ Y
  inner ℝ (e a) (bandNoiseLeg I k l m j p q t z r v.2 (e v.1))

private theorem bandKernelSection_eq_sum (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ) (t z : Z)
    (ht : t.1 ≤ I.T) (hz : z.1 ∈ Ioo 0 t.1) (v : D₃) :
    let e := stdOrthonormalBasis ℝ Y
    let A := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
    cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ t z v =
      ∑ a : ι × ι × ι, ℓ (A t.1 t.2 z.1 z.2 (Q (e a.1) (e a.2.1)) ⊗ₜ[ℝ] e a.2.2) *
        tripleRowProduct (fun r => bandNoiseCoordinate I k l m j p q t z
          (![a.1, a.2.1, a.2.2] r) r) v := by
  classical
  intro e A
  let F := cutoffDerivativeSourceKernel I m p none z v.1.2 (e v.1.1)
  let G := cutoffDerivativeSourceKernel I m q (some k) z v.2.1.2 (e v.2.1.1)
  let H := cutoffDerivativeSourceKernel I m j (some l) t v.2.2.2 (e v.2.2.1)
  let B := Q.compr₂ ((TensorProduct.mk ℝ Y Y).comp (A t.1 t.2 z.1 z.2).toLinearMap)
  have hz' : (t, z) ∈ {p : Z × Z | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ I.T} :=
    ⟨hz.1, hz.2, ht⟩
  have hOp : cutoffDerivativeSourceKernel I (i + 3) i none t z = A t.1 t.2 z.1 z.2 := by
    simp only [cutoffDerivativeSourceKernel, indicator_of_mem hz', Option.elim_none, A]
    rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hρ le_rfl]
  have hEq : ℓ (B F G H) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ℓ (B (e a) (e b) (e c)) *
        (inner ℝ (e a) F * (inner ℝ (e b) G * inner ℝ (e c) H)) := by
    conv_lhs => rw [← e.sum_repr' F, ← e.sum_repr' G, ← e.sum_repr' H]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, smul_eq_mul]
    let T (a b c : ι) := ℓ (B (e a) (e b) (e c)) *
      (inner ℝ (e a) F * (inner ℝ (e b) G * inner ℝ (e c) H))
    calc
      _ = ∑ c, ∑ b, ∑ a, T a b c := by
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => by dsimp only [T]; ring
      _ = ∑ b, ∑ c, ∑ a, T a b c := Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ c, T a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold cutoffDerivativeBandKernelSection
  rw [hOp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact hEq

private theorem memLp_bandNoiseCoordinate (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (k l : Fin 2) (m j p q : ℕ) (t z : Z) (a : ι) (r : Fin 3) {M : ℝ}
    (hB : ∀ v, ‖bandNoiseLeg I k l m j p q t z r v‖ ≤ M) :
    MemLp (bandNoiseCoordinate I k l m j p q t z a r) 2 (cutoffWickNoiseMeasure Y I.T) := by
  let : IsFiniteMeasure (cutoffWickNoiseMeasure Y I.T) := isFiniteMeasure_noiseSlab Y I.T
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let e := stdOrthonormalBasis ℝ Y
  have hm (b : ℕ) (w : Option (Fin 2)) (u : Z) :
      StronglyMeasurable (fun v => cutoffDerivativeSourceKernel I m b w u v) :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m b w).comp_measurable
      measurable_prodMk_left
  have hK : StronglyMeasurable (bandNoiseLeg I k l m j p q t z r) := by
    fin_cases r
    · exact hm p none z
    · exact hm q (some k) z
    · exact hm j (some l) t
  have hE : StronglyMeasurable (fun v : D => e v.1) :=
    ((measurable_of_countable e).comp measurable_fst).stronglyMeasurable
  have hV : StronglyMeasurable (fun v : D => bandNoiseLeg I k l m j p q t z r v.2 (e v.1)) :=
    (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable ((hK.comp_measurable measurable_snd).prodMk hE)
  have hc : StronglyMeasurable (bandNoiseCoordinate I k l m j p q t z a r) := by
    change StronglyMeasurable (fun v : D =>
      inner ℝ (e a) (bandNoiseLeg I k l m j p q t z r v.2 (e v.1)))
    exact (innerSL ℝ (e a)).continuous.comp_stronglyMeasurable hV
  refine MemLp.of_bound hc.aestronglyMeasurable M (ae_of_all _ fun v => ?_)
  rw [bandNoiseCoordinate]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.norm_eq_one, one_mul]
  refine ((bandNoiseLeg I k l m j p q t z r v.2).le_opNorm (e v.1)).trans ?_
  rw [e.orthonormal.norm_eq_one, mul_one]
  exact hB _

private theorem bandRows_covariance (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) [IsProbabilityMeasure I.P]
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (s t a b : Z) (hs : s.1 ≤ I.T) (ht : t.1 ≤ I.T)
    (ha : a.1 ∈ Ioo 0 s.1) (hb : b.1 ∈ Ioo 0 t.1)
    (M : ℕ → ℕ → Option (Fin 2) → ℝ)
    (hM : ∀ m b w z v, ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ M m b w)
    {X Y' : Ω → ℝ}
    (hX : cutoffDerivativeBandSectionRows I hI.2.1 Q k l m i j p q ℓ s a X)
    (hY : cutoffDerivativeBandSectionRows I hI.2.1 Q k l m i j p q ℓ t b Y') :
    let τ := cutoffWickNoiseMeasure Y I.T
    (∫ ω, X ω * Y' ω ∂I.P) =
      ∑ σ : Fin 6, ∫ v : D₃, cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ s a v *
        cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ t b (cutoffWickNoisePerm σ v)
          ∂τ.prod (τ.prod τ) := by
  classical
  intro τ
  let : IsFiniteMeasure τ := isFiniteMeasure_noiseSlab Y I.T
  let e := stdOrthonormalBasis ℝ Y
  let J := ι × ι × ι
  let ν : Measure Z := volume
  let S' := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  have hS' : MeasurableSet S' := measurableSet_Ioc.prod MeasurableSet.univ
  let A := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
  let c (t z : Z) (v : J) :=
    ℓ (A t.1 t.2 z.1 z.2 (Q (e v.1) (e v.2.1)) ⊗ₜ[ℝ] e v.2.2)
  let r (v : J) : Fin 3 → ι := ![v.1, v.2.1, v.2.2]
  let F (t z : Z) (v : J) (u : Fin 3) := bandNoiseCoordinate I k l m j p q t z (r v u) u
  have hLP (t z : Z) (v : J) (u : Fin 3) : MemLp (F t z v u) 2 τ := by
    fin_cases u
    · exact memLp_bandNoiseCoordinate I hχ hI k l m j p q t z _ _ (hM m p none z)
    · exact memLp_bandNoiseCoordinate I hχ hI k l m j p q t z _ _ (hM m q (some k) z)
    · exact memLp_bandNoiseCoordinate I hχ hI k l m j p q t z _ _ (hM m j (some l) t)
  have hOutside (t z v : Z) (u : Fin 3) (hv : v ∉ S') :
      bandNoiseLeg I k l m j p q t z u v = 0 := by
    have hz' (u : Z) : ¬ (0 < v.1 ∧ v.1 < u.1 ∧ u.1 ≤ I.T) :=
      fun h => hv ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, mem_univ _⟩
    fin_cases u
    · exact cutoffDerivativeSourceKernel_eq_zero_of_notMem I m p none z v (hz' z)
    · exact cutoffDerivativeSourceKernel_eq_zero_of_notMem I m q (some k) z v (hz' z)
    · exact cutoffDerivativeSourceKernel_eq_zero_of_notMem I m j (some l) t v (hz' t)
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, hXe⟩ := hX
  obtain ⟨g₁, g₂, g₃, h₄, h₅, h₆, hYe⟩ := hY
  let f (v : J) : Fin 3 → cylindricalIntervalClosure Y := ![f₁ v.1, f₂ v.2.1, f₃ v.2.2]
  let g (v : J) : Fin 3 → cylindricalIntervalClosure Y := ![g₁ v.1, g₂ v.2.1, g₃ v.2.2]
  have hF (v : J) (u : Fin 3) : (f v u : Lp Y 2 ν) =ᵐ[ν] fun w =>
      (bandNoiseLeg I k l m j p q s a u w).adjoint (e (r v u)) := by
    fin_cases u
    · exact h₁ v.1
    · exact h₂ v.2.1
    · exact h₃ v.2.2
  have hG (v : J) (u : Fin 3) : (g v u : Lp Y 2 ν) =ᵐ[ν] fun w =>
      (bandNoiseLeg I k l m j p q t b u w).adjoint (e (r v u)) := by
    fin_cases u
    · exact h₄ v.1
    · exact h₅ v.2.1
    · exact h₆ v.2.2
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hPair (v : J) (u : Fin 3) (w : J) (u' : Fin 3) :
      inner ℝ (f v u) (g w u') = ∫ y, F s a v u y * F t b w u' y ∂τ := by
    change inner ℝ (f v u : Lp Y 2 ν) (g w u' : Lp Y 2 ν) = _
    have he₁ (d : D) : inner ℝ ((bandNoiseLeg I k l m j p q s a u d.2).adjoint
        (e (r v u))) (e d.1) = F s a v u d :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have he₂ (d : D) : inner ℝ ((bandNoiseLeg I k l m j p q t b u' d.2).adjoint
        (e (r w u'))) (e d.1) = F t b w u' d :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have hi := (hLP s a v u).integrable_mul (hLP t b w u')
    exact cutoffWick_inner_eq_count_coordinate_integral e (hF v u) (hG w u') hS'
      (fun z hz => by rw [hOutside s a z u hz, map_zero, zero_apply])
      (by
        simp only [he₁, he₂]
        change Integrable (F s a v u * F t b w u') τ
        exact hi)
      |>.trans (integral_congr_ae (ae_of_all _ fun d => congrArg₂ (· * ·) (he₁ d) (he₂ d)))
  let U : Lp ℝ 2 I.P := ∑ v, c s a v • wickCubicLp hI.2.1 (f v 0) (f v 1) (f v 2)
  let V : Lp ℝ 2 I.P := ∑ v, c t b v • wickCubicLp hI.2.1 (g v 0) (g v 1) (g v 2)
  have hU : X =ᵐ[I.P] U := hXe
  have hV : Y' =ᵐ[I.P] V := hYe
  calc
    _ = inner ℝ U V := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hU, hV] with ω h₁ h₂
      rw [RCLike.inner_apply, conj_trivial, ← h₁, ← h₂, mul_comm]
    _ = ∑ σ : Fin 6, ∫ v : D₃, (∑ j, c s a j * tripleRowProduct (F s a j) v) *
        (∑ j, c t b j * tripleRowProduct (F t b j) (cutoffWickNoisePerm σ v)) ∂τ.prod (τ.prod τ) :=
      cutoffWick_inner_sum_eq_integral_pairings hI.2.1 (c s a) (c t b) f g (F s a) (F t b)
        (hLP s a) (hLP t b) hPair
    _ = _ := by
      simp_rw [bandKernelSection_eq_sum I hχ hI.2.2.2.1 Q k l m i j p q ℓ s a hs ha,
        bandKernelSection_eq_sum I hχ hI.2.2.2.1 Q k l m i j p q ℓ t b ht hb]
      rfl

/-- Internal. The covariance of the actual tested band is the sum of the six
pairings of its integrated, ordered three-noise kernels. -/
theorem eventually_cutoffDerivativeWickBand_covariance (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ)
          {s t : ℝ}, s ∈ Ioc 0 I.T → t ∈ Ioc 0 I.T → ∀ U V : Lp ℝ 2 I.P,
          (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω s x)) =ᵐ[I.P] U →
          (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] V →
          let τ := cutoffWickNoiseMeasure Y I.T
          inner ℝ U V = ∑ σ : Fin 6, ∫ v : D₃,
            cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (s, x) v *
              cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (t, x) (cutoffWickNoisePerm σ v)
                ∂τ.prod (τ.prod τ) := by
  filter_upwards [eventually_exists_cutoffDerivative_bandSections S hχ Q,
    eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hSections hData
  obtain ⟨C, hC, hData⟩ := hData
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q x ℓ s t hs ht U V hU hV τ
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure τ := isFiniteMeasure_noiseSlab Y I.T
  let S' (r : ℝ) := Ioo 0 r ×ˢ (univ : Set Torus2)
  let μ (r : ℝ) := (volume : Measure Z).restrict (S' r)
  have hm (r : ℝ) : IsFiniteMeasure (μ r) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 r)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
    dsimp only [μ, S']
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  let : IsFiniteMeasure (μ s) := hm s
  let : IsFiniteMeasure (μ t) := hm t
  let M (_ b : ℕ) (w : Option (Fin 2)) :=
    C * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ b) ^ (w.elim 2 (fun _ => 3))
  have hM (m b : ℕ) (w : Option (Fin 2)) (z v : Z) :
      ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ M m b w := by
    refine (hData I hT₀ hI m b w z v).trans ?_
    have hMn : 0 ≤ M m b w :=
      mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hI.2.2.1.1.le _)) (by positivity)
    change M m b w *
      (Icc (1 / 16 : ℝ) 16).indicator (fun _ => 1) (((2 : ℝ) ^ b) ^ 2 * (z.1 - v.1)) ≤ _
    by_cases hx : ((2 : ℝ) ^ b) ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem hx, mul_one]
    · rw [indicator_of_notMem hx, mul_zero]
      exact hMn
  obtain ⟨X, U', _, hX, _, hUs, hUe, hx⟩ :=
    (hSections I hT₀ hκ hκ₁ hI k l m i j p q hs x).2 ℓ
  obtain ⟨Y', V', _, hY, _, hVs, hVe, hy⟩ :=
    (hSections I hT₀ hκ hκ₁ hI k l m i j p q ht x).2 ℓ
  have hu : U = U' := Lp.ext (hU.symm.trans hUe)
  have hv : V = V' := Lp.ext (hV.symm.trans hVe)
  rw [hu, hv]
  obtain ⟨hK, hk⟩ := integral_bandKernelSection I hχ hI Q k l m i j p q ℓ (s, x) hs M hM
  obtain ⟨hL, hl⟩ := integral_bandKernelSection I hχ hI Q k l m i j p q ℓ (t, x) ht M hM
  have hD (r : ℝ) : MeasurableSet (S' r) := measurableSet_Ioo.prod MeasurableSet.univ
  have hs' := (ae_restrict_mem (μ := volume) (hD s)).mono fun _ h => h.1
  have ht' := (ae_restrict_mem (μ := volume) (hD t)).mono fun _ h => h.1
  have e := cutoffWick_integral_kernel_covariance hX hY hK hL hUs hVs (τ := τ)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hx.and hs'),
        Measure.quasiMeasurePreserving_snd.ae (hy.and ht')] with z hz hw
      exact bandRows_covariance I hχ hI Q k l m i j p q ℓ (s, x) (t, x) z.1 z.2
        hs.2 ht.2 hz.2 hw.2 M hM hz.1 hw.1)
  simpa only [hk, hl] using e

private theorem bandTestKernel_eq_zero_of_future (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (t : Z) (v : D₃) (h : t.1 ≤ v.1.2.1 ∨ t.1 ≤ v.2.1.2.1 ∨ t.1 ≤ v.2.2.2.1) :
    cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ t v = 0 := by
  let e := stdOrthonormalBasis ℝ Y
  rcases h with h | h | h
  · have hz := cutoffDerivativeTwoNoiseKernel_eq_zero_of_past I Q k m i p q t.1 t.2
      (e v.1.1) (e v.2.1.1) (v.1.2, v.2.1.2) (Or.inl h)
    dsimp only [e] at hz
    simp [cutoffDerivativeBandTestKernel, hz]
  · have hz := cutoffDerivativeTwoNoiseKernel_eq_zero_of_past I Q k m i p q t.1 t.2
      (e v.1.1) (e v.2.1.1) (v.1.2, v.2.1.2) (Or.inr h)
    dsimp only [e] at hz
    simp [cutoffDerivativeBandTestKernel, hz]
  · simp [cutoffDerivativeBandTestKernel, cutoffDerivativeSourceKernel_eq_zero_of_notMem
      I m j (some l) t v.2.2.2 (fun h' => (not_lt_of_ge h) h'.2.1)]

/-- Internal. Actual tested cubic bands at time distance beyond the outer derivative
lag width have zero covariance. -/
theorem eventually_cutoffDerivativeWickBand_covariance_eq_zero (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ)
          {s t : ℝ}, s ∈ Ioc 0 I.T → t ∈ Ioc 0 I.T → ∀ U V : Lp ℝ 2 I.P,
          (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω s x)) =ᵐ[I.P] U →
          (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] V →
          16 * (((2 : ℝ) ^ j) ^ 2)⁻¹ < |t - s| → inner ℝ U V = 0 := by
  filter_upwards [eventually_cutoffDerivativeWickBand_covariance S hχ Q,
    eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hCov hData
  obtain ⟨C, _, hData⟩ := hData
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q x ℓ s t hs ht U V hU hV hgap
  let L := (2 : ℝ) ^ j
  have hL : 0 < L := by dsimp only [L]; positivity
  let τ := cutoffWickNoiseMeasure Y I.T
  have hPair (s t : ℝ) (hgap : 16 * (L ^ 2)⁻¹ < t - s) (σ : Fin 6) (v : D₃) :
      cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (s, x) v *
        cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (t, x) (cutoffWickNoisePerm σ v) =
          0 := by
    by_cases hv : s ≤ v.1.2.1 ∨ s ≤ v.2.1.2.1 ∨ s ≤ v.2.2.2.1
    · rw [bandTestKernel_eq_zero_of_future I Q k l m i j p q ℓ (s, x) v hv, zero_mul]
    · push Not at hv
      let w := cutoffWickNoisePerm σ v
      have hw : w.2.2.2.1 < s := by
        fin_cases σ
        · exact hv.2.2
        · exact hv.2.1
        · exact hv.2.2
        · exact hv.1
        · exact hv.2.1
        · exact hv.1
      have hLag : (16 : ℝ) < L ^ 2 * (t - w.2.2.2.1) := by
        rw [← div_eq_mul_inv] at hgap
        exact mul_comm (t - w.2.2.2.1) (L ^ 2) ▸
          (div_lt_iff₀ (sq_pos_of_pos hL)).mp (hgap.trans (sub_lt_sub_left hw t))
      have hOut := hData I hT₀ hI m j (some l) (t, x) w.2.2.2
      change ‖cutoffDerivativeSourceKernel I m j (some l) (t, x) w.2.2.2‖ ≤
        C * I.T ^ (-deltaLossOf ϰ) * L ^ 3 *
          (Icc (1 / 16 : ℝ) 16).indicator (fun _ => 1) (L ^ 2 * (t - w.2.2.2.1)) at hOut
      have hns : L ^ 2 * (t - w.2.2.2.1) ∉ Icc (1 / 16 : ℝ) 16 :=
        fun h => (not_le_of_gt hLag) h.2
      rw [indicator_of_notMem hns, mul_zero] at hOut
      let A := cutoffDerivativeSourceKernel I m j (some l) (t, x) w.2.2.2
      have hn : ‖A‖ = 0 := le_antisymm hOut (norm_nonneg A)
      have hz : A = 0 := by
        ext a
        have ha := A.le_opNorm a
        rw [hn, zero_mul] at ha
        exact norm_le_zero_iff.mp ha
      change cutoffDerivativeSourceKernel I m j (some l) (t, x) w.2.2.2 = 0 at hz
      change _ * cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (t, x) w = 0
      simp [cutoffDerivativeBandTestKernel, hz]
  have hOrd (s t : ℝ) (hs : s ∈ Ioc 0 I.T) (ht : t ∈ Ioc 0 I.T) (U V : Lp ℝ 2 I.P)
      (hu : (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω s x)) =ᵐ[I.P] U)
      (hv : (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] V)
      (hg : 16 * (L ^ 2)⁻¹ < t - s) : inner ℝ U V = 0 := by
    rw [hCov I hT₀ hκ hκ₁ hI k l m i j p q x ℓ hs ht U V hu hv]
    simp only [hPair s t hg, integral_zero, Finset.sum_const_zero]
  rcases le_total s t with hst | hts
  · exact hOrd s t hs ht U V hU hV (by simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hgap)
  · rw [real_inner_comm]
    exact hOrd t s ht hs V U hV hU (by
      simpa only [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)] using hgap)

/-- Internal. Testing the actual three-noise kernel and summing over its noise coordinates
preserves the deterministic (L^2) gain. -/
theorem eventually_cutoffDerivativeBandTestKernel_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (t : Z), t.1 ∈ Ioc 0 I.T → ∀ ℓ : Y₂ →L[ℝ] ℝ,
          let τ := cutoffWickNoiseMeasure Y I.T
          let K := cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ t
          let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
          StronglyMeasurable K ∧ eLpNorm K 2 (τ.prod (τ.prod τ)) ≤
            ofReal (C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ((2 : ℝ) ^ j / M)) := by
  filter_upwards [eventually_cutoffDerivativeThreeNoiseKernel_l2_le S hχ Q] with C₀ hData
  obtain ⟨C, hC, hData⟩ := hData
  let c : Measure ι := Measure.count
  let c₃ := c.prod (c.prod c)
  let mass := (c₃ univ) ^ (1 / 2 : ℝ)
  have hMass : mass ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top c₃ univ)
  let Cmass := mass.toReal + 1
  have hD : 0 < Cmass := by dsimp only [Cmass]; positivity
  refine ⟨Cmass * C, mul_pos hD hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI k l m i j p q t ht ℓ τ K M
  let μ : Measure Z := volume.restrict (Ioc 0 I.T ×ˢ (univ : Set Torus2))
  let μ₃ := μ.prod (μ.prod μ)
  let ν : Measure Z := volume
  let ν₃ := (ν.prod ν).prod ν
  let e := stdOrthonormalBasis ℝ Y
  let G (a : ι × ι × ι) (v : (Z × Z) × Z) :=
    cutoffDerivativeTwoNoiseKernel I Q k m i p q t.1 t.2 (e a.1) (e a.2.1) v.1 ⊗ₜ[ℝ]
      cutoffDerivativeSourceKernel I m j (some l) t v.2 (e a.2.2)
  let E : (Z × Z) × Z ≃ᵐ Z × Z × Z := MeasurableEquiv.prodAssoc
  let F (v : (ι × ι × ι) × (Z × Z × Z)) := ℓ (G v.1 (E.symm v.2))
  have hG (a : ι × ι × ι) : StronglyMeasurable (G a) := by
    have hA := (stronglyMeasurable_cutoffDerivativeTwoNoiseKernel I hχ hI Q k m i p q
      ht.2 t.2 (e a.1) (e a.2.1)).comp_measurable
        (measurable_fst : Measurable (Prod.fst : (Z × Z) × Z → Z × Z))
    have hB := (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j
      (some l)).comp_measurable ((measurable_const (a := t)).prodMk
        (measurable_snd : Measurable (Prod.snd : (Z × Z) × Z → Z)))
    have h := (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable (hB.prodMk (stronglyMeasurable_const (b := e a.2.2)))
    exact (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hA.prodMk h)
  have hF : Measurable F := measurable_from_prod_countable_right fun a =>
    (ℓ.continuous.comp_stronglyMeasurable ((hG a).comp_measurable E.symm.measurable)).measurable
  let T (v : D₃) := ((v.1.1, v.2.1.1, v.2.2.1), (v.1.2, v.2.1.2, v.2.2.2))
  have hT : MeasurePreserving T (τ.prod (τ.prod τ)) (c₃.prod μ₃) :=
    measurePreserving_cutoffWickTripleProd_transpose c μ
  have hEq : K = F ∘ T := rfl
  have hμ : μ ≤ ν := Measure.restrict_le_self
  have hμ₃ : (μ.prod μ).prod μ ≤ ν₃ := Measure.prod_mono (Measure.prod_mono hμ hμ) hμ
  let B := C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ((2 : ℝ) ^ j / M)
  have hFs (a : ι × ι × ι) :
      eLpNorm (fun v => F (a, v)) 2 μ₃ ≤ ofReal ‖ℓ‖ * ofReal B := by
    have hLp : eLpNorm (G a) 2 ((μ.prod μ).prod μ) ≤ ofReal B := by
      refine (eLpNorm_mono_measure (f := G a) hμ₃).trans ?_
      simpa only [G, B, e.orthonormal.norm_eq_one, mul_one] using
        hData I hT₀ hI k l m i j p q ht t.2 (e a.1) (e a.2.1) (e a.2.2)
    have hG' : StronglyMeasurable (fun v => G a (E.symm v)) :=
      (hG a).comp_measurable E.symm.measurable
    calc
      _ ≤ eLpNorm (fun v => ofReal ‖ℓ‖ * ‖G a (E.symm v)‖ₑ) 2 μ₃ := by
        apply eLpNorm_mono_enorm (ℓ.continuous.comp_stronglyMeasurable hG').aestronglyMeasurable
        intro v
        rw [enorm_eq_self, ofReal_norm ℓ]
        exact ℓ.le_opENorm _
      _ = ofReal ‖ℓ‖ * eLpNorm (G a) 2 ((μ.prod μ).prod μ) := by
        rw [eLpNorm_const_mul_ennreal hG'.enorm.aestronglyMeasurable,
          eLpNorm_enorm _ hG'.aestronglyMeasurable]
        change ofReal ‖ℓ‖ * eLpNorm (G a ∘ E.symm) 2 (μ.prod (μ.prod μ)) = _
        rw [eLpNorm_comp_measurePreserving (hG a).aestronglyMeasurable
            (MeasurePreserving.symm E (measurePreserving_prodAssoc μ μ μ))]
      _ ≤ _ := mul_le_mul_right hLp _
  refine ⟨hEq.symm ▸ hF.stronglyMeasurable.comp_measurable hT.measurable, ?_⟩
  rw [hEq, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hT]
  refine (cutoffWick_eLpNorm_two_prod_le hF hFs).trans ?_
  have hMass' : mass ≤ ofReal Cmass := by
    rw [← ENNReal.ofReal_toReal hMass]
    exact ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  apply (mul_le_mul_left hMass' _).trans
  change ofReal Cmass * (ofReal ‖ℓ‖ * ofReal B) ≤ _
  rw [← ofReal_mul (norm_nonneg ℓ), ← ofReal_mul hD.le]
  apply ofReal_le_ofReal
  exact le_of_eq (by dsimp only [B]; ring)

/-- Internal. The actual tested band has a closed third-chaos representative
with the sharp three-noise (L^2) bound. -/
theorem eventually_exists_cutoffDerivativeWickBand_l2 (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ)
          {t : ℝ}, t ∈ Ioc 0 I.T →
          letI : IsProbabilityMeasure I.P := hI.1
          let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
          ∃ U : Lp ℝ 2 I.P, U ∈ thirdChaos hI.2.1 ∧
            (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] U ∧
            ‖U‖ ≤ C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ((2 : ℝ) ^ j / M) := by
  filter_upwards [eventually_cutoffDerivativeBandTestKernel_l2_le S hχ Q,
    eventually_exists_cutoffDerivative_bandSections S hχ Q,
    eventually_cutoffDerivativeWickBand_covariance S hχ Q] with C₀ hData hSec hCov
  obtain ⟨C, hC, hData⟩ := hData
  refine ⟨Real.sqrt 6 * C, mul_pos (Real.sqrt_pos.2 (by norm_num)) hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q x ℓ t ht M
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure (cutoffWickNoiseMeasure Y I.T) := isFiniteMeasure_noiseSlab Y I.T
  obtain ⟨_, U, _, _, hU, _, he, _⟩ := (hSec I hT₀ hκ hκ₁ hI k l m i j p q ht x).2 ℓ
  obtain ⟨hm, hb⟩ := hData I hT₀ hI k l m i j p q (t, x) ht ℓ
  have hB : 0 ≤ C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ((2 : ℝ) ^ j / M) := by
    have hM : 0 < M := lt_max_of_lt_left (by positivity)
    positivity
  have hNorm := cutoffWick_norm_le_of_kernel_covariance
    (memLp_iff.2 (hb.trans_lt ofReal_lt_top) : MemLp _ 2 _)
    (hCov I hT₀ hκ hκ₁ hI k l m i j p q x ℓ ht ht U U he he)
  refine ⟨U, hU, he, hNorm.trans ?_⟩
  have hc := ENNReal.toReal_mono ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hB] at hc
  exact (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem measurable_bandKernel_time (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (x : Torus2) (N : ℕ → ℕ → Option (Fin 2) → ℝ)
    (hN : ∀ m b w z v, ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ N m b w) :
    Measurable (fun r : Ioc (0 : ℝ) I.T × D₃ =>
      cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (r.1, x) r.2) := by
  let A := Ioc (0 : ℝ) I.T
  let F (r : A × D₃) (z : Z) :=
    cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ (r.1, x) z r.2
  have hFm : StronglyMeasurable (fun p' : (A × D₃) × Z => F p'.1 p'.2) := by
    let g (p' : (A × D₃) × Z) : Z × Z × D₃ := ((p'.1.1, x), p'.2, p'.1.2)
    have hg : Measurable g := ((measurable_subtype_coe.comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_const).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    change StronglyMeasurable ((fun u : Z × Z × D₃ =>
      cutoffDerivativeBandKernelSection I Q k l m i j p q ℓ u.1 u.2.1 u.2.2) ∘ g)
    exact (stronglyMeasurable_bandKernelSection I hχ hI Q k l m i j p q ℓ).comp_measurable hg
  have hKF (r : A × D₃) : cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (r.1, x) r.2 =
      ∫ z, F r z ∂(volume : Measure Z) := by
    rw [← (integral_bandKernelSection I hχ hI Q k l m i j p q ℓ (r.1, x) r.1.2 N hN).2 r.2]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : ¬ (0 < z.1 ∧ z.1 < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ I.T) :=
      fun h => hz ⟨⟨h.1, h.2.1⟩, mem_univ _⟩
    simp [cutoffDerivativeBandKernelSection, cutoffDerivativeSourceKernel_eq_zero_of_notMem
      I (i + 3) i none ((r.1 : ℝ), x) z h]
  rw [funext hKF]
  exact hFm.integral_prod_right.measurable

/-- Internal. The actual tested cubic band has an integrable time family of
third-chaos representatives with the three-noise bound and outer lag support. -/
theorem eventually_exists_cutoffDerivativeWickBand_timeFamily (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ),
          letI : IsProbabilityMeasure I.P := hI.1
          let L := (2 : ℝ) ^ j
          let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
          ∃ U : ℝ → Lp ℝ 2 I.P, IntegrableOn U (Ioc 0 I.T) volume ∧
            (∀ t ∈ Ioc 0 I.T, U t ∈ thirdChaos hI.2.1 ∧
              (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] U t ∧
              ‖U t‖ ≤ C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)) ∧
            (∀ s ∈ Ioc 0 I.T, ∀ t ∈ Ioc 0 I.T, 16 * (L ^ 2)⁻¹ < |t - s| →
              inner ℝ (U s) (U t) = 0) := by
  classical
  filter_upwards [eventually_exists_cutoffDerivativeWickBand_l2 S hχ Q,
    eventually_cutoffDerivativeWickBand_covariance S hχ Q,
    eventually_cutoffDerivativeWickBand_covariance_eq_zero S hχ Q,
    eventually_cutoffDerivativeBandTestKernel_l2_le S hχ Q,
    eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hRep hCov hLag hK hOp
  obtain ⟨C, hC, hRep⟩ := hRep
  obtain ⟨_, _, hK⟩ := hK
  obtain ⟨C', hC', hOp⟩ := hOp
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q x ℓ L M
  let : IsProbabilityMeasure I.P := hI.1
  let A := Ioc (0 : ℝ) I.T
  let B := C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)
  choose U hU hEq hNorm using fun t : A =>
    hRep I hT₀ hκ hκ₁ hI k l m i j p q x ℓ t.2
  have hZero (s t : A) (hgap : 16 * (L ^ 2)⁻¹ < |(t : ℝ) - s|) :
      inner ℝ (U s) (U t) = 0 :=
    hLag I hT₀ hκ hκ₁ hI k l m i j p q x ℓ s.2 t.2 (U s) (U t) (hEq s) (hEq t) hgap
  let τ := cutoffWickNoiseMeasure Y I.T
  let : IsFiniteMeasure τ := isFiniteMeasure_noiseSlab Y I.T
  let τ₃ := τ.prod (τ.prod τ)
  let : IsFiniteMeasure τ₃ := inferInstanceAs (IsFiniteMeasure (τ.prod (τ.prod τ)))
  let K (p' : A × D₃) := cutoffDerivativeBandTestKernel I Q k l m i j p q ℓ (p'.1, x) p'.2
  let N (_ b : ℕ) (w : Option (Fin 2)) :=
    C' * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ b) ^ (w.elim 2 (fun _ => 3))
  have hN (m b : ℕ) (w : Option (Fin 2)) (z v : Z) :
      ‖cutoffDerivativeSourceKernel I m b w z v‖ ≤ N m b w := by
    refine (hOp I hT₀ hI m b w z v).trans ?_
    have hN₀ : 0 ≤ N m b w :=
      mul_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg hI.2.2.1.1.le _)) (by positivity)
    change N m b w *
      (Icc (1 / 16 : ℝ) 16).indicator (fun _ => 1) (((2 : ℝ) ^ b) ^ 2 * (z.1 - v.1)) ≤ _
    by_cases h : ((2 : ℝ) ^ b) ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem h, mul_one]
    · rw [indicator_of_notMem h, mul_zero]
      exact hN₀
  have hKm : Measurable K := measurable_bandKernel_time I hχ hI Q k l m i j p q ℓ x N hN
  have hKL (t : A) : MemLp (fun v => K (t, v)) 2 τ₃ :=
    memLp_iff.2 ((hK I hT₀ hI k l m i j p q (t, x) t.2 ℓ).2.trans_lt ofReal_lt_top)
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : SFinite τ₃ := inferInstance
  let : MeasurableSpace.CountablyGenerated Z := inferInstance
  let : MeasurableSpace.CountablyGenerated D := MeasurableSpace.instCountablyGeneratedProd
  let : MeasurableSpace.CountablyGenerated (D × D) := MeasurableSpace.instCountablyGeneratedProd
  let : MeasurableSpace.CountablyGenerated D₃ := MeasurableSpace.instCountablyGeneratedProd
  let : IsSeparable τ₃ := inferInstance
  have hKm' := cutoffWick_stronglyMeasurable_Lp_two_of_joint hKm hKL
  have hUm : StronglyMeasurable U := by
    refine cutoffWick_stronglyMeasurable_of_dist_le hKm' ((Real.sqrt 6).toNNReal) ?_
    intro s t
    have hC (s t : A) := hCov I hT₀ hκ hκ₁ hI k l m i j p q x ℓ
      s.2 t.2 (U s) (U t) (hEq s) (hEq t)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact cutoffWick_dist_le_of_kernel_covariance (hKL s) (hKL t)
      (hC s s) (hC s t) (hC t s) (hC t t)
  let U' (t : ℝ) : Lp ℝ 2 I.P := if ht : t ∈ A then U ⟨t, ht⟩ else 0
  have hU' : StronglyMeasurable U' := hUm.dite stronglyMeasurable_const measurableSet_Ioc
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ofReal_lt_top⟩
  refine ⟨U', Integrable.of_bound hU'.aestronglyMeasurable B ?_, ?_, ?_⟩
  · have he : ∀ᵐ t ∂(volume : Measure ℝ).restrict A, t ∈ A :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [he] with t ht
    rw [show U' t = U ⟨t, ht⟩ from dite_eq_left ht]
    exact hNorm ⟨t, ht⟩
  · intro t ht
    rw [show U' t = U ⟨t, ht⟩ from dite_eq_left ht]
    exact ⟨hU ⟨t, ht⟩, hEq ⟨t, ht⟩, hNorm ⟨t, ht⟩⟩
  · intro s hs t ht hgap
    rw [show U' s = U ⟨s, hs⟩ from dite_eq_left hs, show U' t = U ⟨t, ht⟩ from dite_eq_left ht]
    exact hZero ⟨s, hs⟩ ⟨t, ht⟩ hgap

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem ae_memLp_six_source_sections {F : Z × Ω → Y} {μ : Measure Z} [SFinite μ]
    {P : Measure Ω} [SFinite P] (hm : StronglyMeasurable F) (h : MemLp F 6 (μ.prod P)) :
    ∀ᵐ ω ∂P, MemLp (fun z => F (z, ω)) 6 μ := by
  have hi := (integrable_norm_rpow_iff (p := 6) hm.aestronglyMeasurable
    (by norm_num) (by simp)).2 h
  filter_upwards [hi.prod_left_ae] with ω hω
  exact (integrable_norm_rpow_iff (p := 6)
    (hm.comp_measurable (measurable_prodMk_right (y := ω))).aestronglyMeasurable
    (by norm_num) (by simp)).1 hω

/-- Internal. Joint sixth moments and pathwise sixth-integrable source sections
of a value band and its first derivative at finite cutoff. -/
theorem eventually_exists_cutoffDerivative_bandSource_six (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m j : ℕ) (k : Fin 2),
          let S' := Ioc 0 I.T ×ˢ (univ : Set Torus2)
          let μ := (volume : Measure Z).restrict S'
          ∃ X V : Z × Ω → Y, StronglyMeasurable X ∧ StronglyMeasurable V ∧
            MemLp X 6 (μ.prod I.P) ∧ MemLp V 6 (μ.prod I.P) ∧
            ∀ᵐ ω ∂I.P,
              MemLp (fun z => X (z, ω)) 6 μ ∧ MemLp (fun z => V (z, ω)) 6 μ ∧
              ∀ z ∈ S', X (z, ω) = (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
                V (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
  filter_upwards [eventually_cutoffDerivative_bandPoint_six S hχ] with C₀ hData
  obtain ⟨C, _, hData⟩ := hData
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m j k S' μ
  let : IsProbabilityMeasure I.P := hI.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 I.T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by
    dsimp only [μ, S']
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  obtain ⟨X, V, hx, hv, hEq⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j k
  have hD : MeasurableSet S' := measurableSet_Ioc.prod MeasurableSet.univ
  let B := ofReal (Real.sqrt ((6 + 2) * (Module.finrank ℝ Y : ℝ) *
    (C * (I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ j)) ^ 2)))
  have hX : MemLp X 6 (μ.prod I.P) := by
    apply memLp_six_prod_of_uniform hx (C := B) ofReal_lt_top
    filter_upwards [ae_restrict_mem hD] with z hz
    exact (eLpNorm_congr_ae (hEq.mono fun ω hω => (hω z hz.1).1)).le.trans
      (hData I hT₀ hκ hκ₁ hI m j z hz.1 none)
  have hV : MemLp V 6 (μ.prod I.P) := by
    apply memLp_six_prod_of_uniform hv (C := B) ofReal_lt_top
    filter_upwards [ae_restrict_mem hD] with z hz
    exact (eLpNorm_congr_ae (hEq.mono fun ω hω => (hω z hz.1).2)).le.trans
      (hData I hT₀ hκ hκ₁ hI m j z hz.1 (some k))
  refine ⟨X, V, hx, hv, hX, hV, ?_⟩
  filter_upwards [ae_memLp_six_source_sections hx hX, ae_memLp_six_source_sections hv hV, hEq]
    with ω h₁ h₂ he
  exact ⟨h₁, h₂, fun z hz => he z hz.1⟩

private theorem integrable_bandTrilinear {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {T : A → Y →L[ℝ] Y} (hT : StronglyMeasurable T) {B : ℝ} (hB : ∀ a, ‖T a‖ ≤ B)
    {X V L : A → Y} (hx : MemLp X 6 μ) (hv : MemLp V 6 μ) (hl : MemLp L 6 μ) :
    Integrable (fun a => T a (Q (X a) (V a)) ⊗ₜ[ℝ] L a) μ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let X' := hx.aestronglyMeasurable.mk X
  let V' := hv.aestronglyMeasurable.mk V
  let L' := hl.aestronglyMeasurable.mk L
  obtain ⟨hm, C, hb⟩ := tensorTri_bound_and_measurable T hT hB Q
  have hm' : StronglyMeasurable (fun a => T a (Q (X' a) (V' a)) ⊗ₜ[ℝ] L' a) :=
    hm.comp_measurable (measurable_id.prodMk
      (hx.aestronglyMeasurable.stronglyMeasurable_mk.measurable.prodMk
        (hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable.prodMk
          hl.aestronglyMeasurable.stronglyMeasurable_mk.measurable)))
  have h := memLp_two_of_triple_bound hm'
    (hx.ae_eq hx.aestronglyMeasurable.ae_eq_mk)
    (hv.ae_eq hv.aestronglyMeasurable.ae_eq_mk)
    (hl.ae_eq hl.aestronglyMeasurable.ae_eq_mk) (fun a => hb a (X' a) (V' a) (L' a))
  refine (h.integrable (by norm_num)).congr ?_
  filter_upwards [hx.aestronglyMeasurable.ae_eq_mk, hv.aestronglyMeasurable.ae_eq_mk,
    hl.aestronglyMeasurable.ae_eq_mk] with a h₁ h₂ h₃
  change T a (Q (X' a) (V' a)) ⊗ₜ[ℝ] L' a = T a (Q (X a) (V a)) ⊗ₜ[ℝ] L a
  change X a = X' a at h₁
  change V a = V' a at h₂
  change L a = L' a at h₃
  rw [← h₁, ← h₂, ← h₃]

private theorem cutoffWick_centered_finset_sum {A Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {P : Measure Ω}
    (s : Finset A) (F : Ω → Ω → Ω → H) (G : A → Ω → Ω → Ω → H) {E : Set Ω}
    (hE : ∀ᵐ ω ∂P, ω ∈ E) (hF : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E,
      F a b c = ∑ i ∈ s, G i a b c) {ω : Ω} (hω : ω ∈ E)
    (hI : ∀ i ∈ s, Integrable (fun η => G i η η ω) P ∧
      Integrable (fun η => G i η ω η) P ∧ Integrable (fun η => G i ω η η) P) :
    F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) - (∫ η, F ω η η ∂P) =
      ∑ i ∈ s, (G i ω ω ω - (∫ η, G i η η ω ∂P) - (∫ η, G i η ω η ∂P) -
        (∫ η, G i ω η η ∂P)) := by
  rw [hF ω hω ω hω ω hω,
    integral_congr_ae (hE.mono fun η hη => hF η hη η hη ω hω),
    integral_congr_ae (hE.mono fun η hη => hF η hη ω hω η hη),
    integral_congr_ae (hE.mono fun η hη => hF ω hω η hη η hη),
    integral_finsetSum s (fun i hi => (hI i hi).1),
    integral_finsetSum s (fun i hi => (hI i hi).2.1),
    integral_finsetSum s (fun i hi => (hI i hi).2.2)]
  simp only [Finset.sum_sub_distrib]

private theorem integral_bandTrilinear_sum {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {T : A → Y →L[ℝ] Y} (hT : StronglyMeasurable T) {B : ℝ} (hB : ∀ a, ‖T a‖ ≤ B)
    (s : Finset ℕ) (X V : ℕ → A → Y) (L : Y)
    (hx : ∀ i, MemLp (X i) 6 μ) (hv : ∀ i, MemLp (V i) 6 μ) :
    (∫ a, T a (Q (∑ i ∈ s, X i a) (∑ j ∈ s, V j a)) ⊗ₜ[ℝ] L ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, ∫ a, T a (Q (X i a) (V j a)) ⊗ₜ[ℝ] L ∂μ := by
  let F (i j : ℕ) (a : A) := T a (Q (X i a) (V j a)) ⊗ₜ[ℝ] L
  have hF (i j : ℕ) : Integrable (F i j) μ :=
    integrable_bandTrilinear Q hT hB (hx i) (hv j) (memLp_const L)
  calc
    _ = ∫ a, ∑ i ∈ s, ∑ j ∈ s, F i j a ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => by
        simp only [map_sum, LinearMap.sum_apply, TensorProduct.sum_tmul, F]
        exact Finset.sum_comm
    _ = ∑ i ∈ s, ∫ a, ∑ j ∈ s, F i j a ∂μ :=
      integral_finsetSum s (fun i _ => integrable_finsetSum s fun j _ => hF i j)
    _ = _ := Finset.sum_congr rfl fun i _ => integral_finsetSum s (fun j _ => hF i j)

private theorem cutoffDerivative_fullDuhamel_eq_bands
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (m i j : ℕ) (a b c : Ω) (t : ℝ) (x : Torus2) (s : Finset ℕ)
    (X V : ℕ → Z → Y) (T : Z → Y →L[ℝ] Y) (hT : StronglyMeasurable T)
    {B : ℝ} (hB : ∀ z, ‖T z‖ ≤ B) :
    let A := Ioo 0 t ×ˢ (univ : Set Torus2)
    let μ := (volume : Measure Z).restrict A
    (∀ z ∈ A, T z = dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2) →
    (∀ z ∈ A, I.L a m z.1 z.2 = ∑ p ∈ s, X p z ∧
      covD (yAct S) (I.B z.1) k (I.L b m z.1) z.2 = ∑ q ∈ s, V q z) →
    (∀ p, MemLp (X p) 6 μ) → (∀ q, MemLp (V q) 6 μ) →
    (∀ p z, z ∈ A → X p z = (I.D ϰ a m).ansatz.linear p z.1 z.2) →
    (∀ q z, z ∈ A → V q z = covD (yAct S) (I.B z.1) k ((I.D ϰ b m).ansatz.linear q z.1) z.2) →
    dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
      (fun r y => Q (I.L a m r y) (covD (yAct S) (I.B r) k (I.L b m r) y)) t x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear j t) x =
      ∑ p ∈ s, ∑ q ∈ s, cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x := by
  intro A μ hA hSum hXm hVm hXe hVe
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by
    dsimp only [μ, A]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  let L := covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear j t) x
  rw [dyadicDuhamel, integral_tmul_const]
  calc
    _ = ∫ z, T z (Q (∑ p ∈ s, X p z) (∑ q ∈ s, V q z)) ⊗ₜ[ℝ] L ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod MeasurableSet.univ)]
        with z hz
      rw [hA z hz, (hSum z hz).1, (hSum z hz).2]
    _ = ∑ p ∈ s, ∑ q ∈ s, ∫ z, T z (Q (X p z) (V q z)) ⊗ₜ[ℝ] L ∂μ :=
      integral_bandTrilinear_sum Q hT hB s X V L hXm hVm
    _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      (cutoffDerivativeTripleBand_eq_integral_of_sections I ϰ Q k l m i j p q a b c t x
        (X p) (V q) L T hA (hXe p) (hVe q) rfl).symm

private theorem integrable_cutoffWick_pathwise_copies {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) {T : A → Y →L[ℝ] Y} (hT : StronglyMeasurable T)
    {B : ℝ} (hB : ∀ a, ‖T a‖ ≤ B) {X V : A × Ω → Y} {W : Ω → Y}
    (hx : MemLp X 6 (μ.prod P)) (hv : MemLp V 6 (μ.prod P)) (hw : MemLp W 6 P)
    {F : Ω → Ω → Ω → Y₂} {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E)
    (hF : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, F a b c =
      ∫ z, T z (Q (X (z, a)) (V (z, b))) ⊗ₜ[ℝ] W c ∂μ)
    {ω : Ω} (hω : ω ∈ E) (hXω : MemLp (fun z => X (z, ω)) 6 μ)
    (hVω : MemLp (fun z => V (z, ω)) 6 μ) :
    Integrable (fun η => F η η ω) P ∧ Integrable (fun η => F η ω η) P ∧
      Integrable (fun η => F ω η η) P := by
  have hm := hT.comp_measurable (measurable_fst : Measurable (Prod.fst : A × Ω → A))
  have hh (a : A × Ω) : ‖T a.1‖ ≤ B := hB _
  have h₁ := integrable_bandTrilinear Q hm hh hx hv
    (memLp_const (W ω) : MemLp (fun _ : A × Ω => W ω) 6 (μ.prod P))
  have h₂ := integrable_bandTrilinear Q hm hh hx (hVω.comp_fst P) (hw.comp_snd μ)
  have h₃ := integrable_bandTrilinear Q hm hh (hXω.comp_fst P) hv (hw.comp_snd μ)
  exact ⟨h₁.integral_prod_right.congr (hE.mono fun η hη => (hF η hη η hη ω hω).symm),
    h₂.integral_prod_right.congr (hE.mono fun η hη => (hF η hη ω hω η hη).symm),
    h₃.integral_prod_right.congr (hE.mono fun η hη => (hF ω hω η hη η hη).symm)⟩

/-- Internal. The actual centered residual equals its finite four-band expansion
simultaneously at all positive terminal points. -/
theorem eventually_cutoffDerivativeWick_eq_band_sum (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ),
          let d := fun j : ℕ => (2 : ℝ) ^ j
          let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
            ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
          let A := ((Finset.range (2 * (m + 1) + 1)) ×ˢ (Finset.range (m + 2))).preimage
            (Subtype.val : R → ℕ × ℕ) Subtype.val_injective.injOn
          let B := cappedScales I.T (m + 1)
          ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
            derivativeTriple I ϰ Q k l m ω ω ω t x -
                contraction12 I ϰ Q k l ω m t x - contraction13 I ϰ Q k l ω m t x -
                contraction23 I ϰ Q k l ω m t x =
              ∑ v ∈ A, ∑ p ∈ B, ∑ q ∈ B,
                cutoffDerivativeWickBand I ϰ Q k l m v.1.1 v.1.2 p q ω t x := by
  classical
  filter_upwards [eventually_exists_cutoffDerivative_bandSource_six S hχ,
    eventually_cutoffDerivative_bandPoint_six S hχ,
    eventually_exists_cutoffDerivative_dyadicOperator S hχ] with C₀ hJoint hPt hOp
  obtain ⟨C, _, hPt⟩ := hPt
  obtain ⟨_, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m d A B
  let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
  let : IsProbabilityMeasure I.P := hI.1
  let S' := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Z).restrict S'
  choose X V hXm hVm hX hV hPath using fun (j : ℕ) (i : Fin 2) =>
    hJoint I hT₀ hκ hκ₁ hI m j i
  let E : Set Ω := {ω | (∀ j i, MemLp (fun z => X j i (z, ω)) 6 ν ∧
        MemLp (fun z => V j i (z, ω)) 6 ν ∧
        ∀ z ∈ S', X j i (z, ω) = (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
          V j i (z, ω) = covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2) ∧
      ∀ z ∈ S', ∀ i, I.L ω m z.1 z.2 = ∑ j ∈ B, (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
        covD (yAct S) (I.B z.1) i (I.L ω m z.1) z.2 =
          ∑ j ∈ B, covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2}
  have hE : ∀ᵐ ω ∂I.P, ω ∈ E := by
    filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (hPath j)),
      ae_cutoffDerivative_fullSum_eq I hχ hT₀ hκ hκ₁ hI] with ω hp h
    exact ⟨hp, fun z hz i => h m z.1 hz.1 z.2 i⟩
  filter_upwards [hE] with ω hω
  intro t ht x
  let Sₜ := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict Sₜ
  have hsub : Sₜ ⊆ S' := fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
  have hμν : μ ≤ ν := Measure.restrict_mono hsub le_rfl
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by
    dsimp only [μ, Sₜ]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  choose T hTm hTb hT using fun i : ℕ => hOp I hT₀ hI i ht x
  let F (a b c : Ω) := derivativeTriple I ϰ Q k l m a b c t x
  let G (v : R × ℕ × ℕ) (a b c : Ω) :=
    cutoffDerivativeTripleBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 a b c t x
  let s := A ×ˢ (B ×ˢ B)
  have hF : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, F a b c = ∑ v ∈ s, G v a b c := by
    intro a ha b hb c hc
    change derivativeTriple I ϰ Q k l m a b c t x = _
    rw [derivativeTriple_eq_finsetSum I ϰ hθ Q k l m a b c t x]
    change (∑ v ∈ A, _) = _
    simp only [s, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine cutoffDerivative_fullDuhamel_eq_bands I ϰ Q k l m v.1.1 v.1.2 a b c t x B
      (fun j z => X j k (z, a)) (fun j z => V j k (z, b))
      (T v.1.1) (hTm _) (hTb _) (hT _) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      refine ⟨(ha.2 z (hsub hz) k).1.trans ?_, (hb.2 z (hsub hz) k).2.trans ?_⟩
      · exact Finset.sum_congr rfl fun j _ => ((ha.1 j k).2.2 z (hsub hz)).1.symm
      · exact Finset.sum_congr rfl fun j _ => ((hb.1 j k).2.2 z (hsub hz)).2.symm
    · exact fun j => ((ha.1 j k).1).mono_measure hμν
    · exact fun j => ((hb.1 j k).2.1).mono_measure hμν
    · exact fun j z hz => ((ha.1 j k).2.2 z (hsub hz)).1
    · exact fun j z hz => ((hb.1 j k).2.2 z (hsub hz)).2
  have hI' (v : R × ℕ × ℕ) : Integrable (fun η => G v η η ω) I.P ∧
      Integrable (fun η => G v η ω η) I.P ∧ Integrable (fun η => G v ω η η) I.P := by
    let i := v.1.1.1
    let j := v.1.1.2
    let p := v.2.1
    let q := v.2.2
    let W (η : Ω) := V j l ((t, x), η)
    have hZ : (t, x) ∈ S' := ⟨ht, mem_univ _⟩
    have hW : W =ᵐ[I.P] fun η =>
        covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x :=
      hE.mono fun η hη => ((hη.1 j l).2.2 (t, x) hZ).2
    have hW₆ : MemLp W 6 I.P := by
      apply memLp_iff.2
      rw [eLpNorm_congr_ae hW]
      exact (hPt I hT₀ hκ hκ₁ hI m j (t, x) ht (some l)).trans_lt ofReal_lt_top
    refine integrable_cutoffWick_pathwise_copies Q (hTm i) (hTb i)
      ((hX p k).mono_measure (Measure.prod_mono hμν le_rfl))
      ((hV q k).mono_measure (Measure.prod_mono hμν le_rfl)) hW₆ hE ?_ hω
      (((hω.1 p k).1).mono_measure hμν) (((hω.1 q k).2.1).mono_measure hμν)
    intro a ha b hb c hc
    exact cutoffDerivativeTripleBand_eq_integral_of_sections I ϰ Q k l m i j p q a b c t x
      (fun z => X p k (z, a)) (fun z => V q k (z, b)) (W c) (T i) (hT i)
      (fun z hz => ((ha.1 p k).2.2 z (hsub hz)).1)
      (fun z hz => ((hb.1 q k).2.2 z (hsub hz)).2) ((hc.1 j l).2.2 (t, x) hZ).2
  simpa only [s, F, G, Finset.sum_product, cutoffDerivativeWickBand,
    contraction12, contraction13, contraction23] using
    cutoffWick_centered_finset_sum s F G hE hF hω (fun v _ => hI' v)

/-- Internal. Tested time increments of a joint cubic band version retain the
third-chaos moment and the outer time support gain. -/
theorem eventually_cutoffDerivativeWickBand_tested_interval_moment (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j p q : ℕ) {G : Z × Ω → Y₂}, StronglyMeasurable G →
          (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
            G (z, ω) = cutoffDerivativeWickBand I ϰ Q k l m i j p q ω z.1 z.2) →
          ∀ (x : Torus2) (ℓ : Y₂ →L[ℝ] ℝ) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ I.T →
            let L := (2 : ℝ) ^ j
            let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
            let B := C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)
            let X (t : ℝ × Ω) := ℓ (G ((t.1, x), t.2))
            (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
            ∀ r : ℝ, 2 ≤ r →
              MemLp (fun ω => ∫ t in a..b, X (t, ω)) (ofReal r) I.P ∧
                eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ofReal r) I.P ≤
                  ofReal (192 * r ^ (3 / 2 : ℝ) *
                    (Real.sqrt ((b - a) * min (b - a) (32 * (L ^ 2)⁻¹)) * B)) := by
  filter_upwards [eventually_exists_cutoffDerivativeWickBand_timeFamily S hχ Q] with C₀ hF
  obtain ⟨C, hC, hF⟩ := hF
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q G hG he x ℓ a b ha hab hb L M B X
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨U, hU, hSec, hLag⟩ := hF I hT₀ hκ hκ₁ hI k l m i j p q x ℓ
  have hsub : Ioc a b ⊆ Ioc 0 I.T := Ioc_subset_Ioc ha hb
  have hX : Measurable X := (ℓ.continuous.comp_stronglyMeasurable
    (hG.comp_measurable ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd))).measurable
  have hEq (t : ℝ) (ht : t ∈ Ioc a b) : (fun ω => X (t, ω)) =ᵐ[I.P] U t := by
    have e : (fun ω => X (t, ω)) =ᵐ[I.P]
        (fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) :=
      he.mono fun ω hω => congrArg ℓ (hω (t, x) (hsub ht))
    exact e.trans (hSec t (hsub ht)).2.1
  have hB : 0 ≤ B := by
    have hM : 0 < M := lt_max_of_lt_left (by positivity)
    dsimp only [B]
    positivity
  have h := cutoffWick_interval_moment hI.2.1 hab
    (show 0 ≤ 16 * (L ^ 2)⁻¹ by positivity) hB (hU.mono_set hsub)
    (fun t ht => (hSec t (hsub ht)).1) hX hEq (fun t ht => (hSec t (hsub ht)).2.2)
    (fun s hs t ht => hLag s (hsub hs) t (hsub ht))
  simpa only [← mul_assoc (2 : ℝ) 16, show (2 : ℝ) * 16 = 32 by norm_num] using h

/-- Internal. A jointly measurable cubic band has the interval increments needed
by the negative temporal norm. -/
theorem eventually_cutoffDerivativeWickBand_mixed_interval_moment (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j p q : ℕ) {G : Z × Ω → Y₂}, StronglyMeasurable G →
          (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
            G (z, ω) = cutoffDerivativeWickBand I ϰ Q k l m i j p q ω z.1 z.2) →
          ∀ {α r s : ℝ}, 0 ≤ α → α ≤ 1 / 2 → 2 ≤ r → 0 < s → s ≤ r →
            let L := (2 : ℝ) ^ j
            let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
            let mass := ((volume : Measure Torus2) univ) ^ s⁻¹ * (Module.finrank ℝ Y₂ : ℝ≥0∞)
            let K := 192 * r ^ (3 / 2 : ℝ) *
              (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)) * (32 * (L ^ 2)⁻¹) ^ α
            (∀ x : Torus2, ∀ᵐ ω ∂I.P,
              IntervalIntegrable (fun t => G ((t, x), ω)) volume 0 I.T) ∧
            ∀ a b, 0 ≤ a → a ≤ b → b ≤ I.T →
              eLpNorm (fun ω => eLpNorm (fun x => ∫ t in a..b, G ((t, x), ω))
                (ofReal s) volume) (ofReal r) I.P ≤
                  mass * ofReal K * ofReal ((b - a) ^ (1 - α)) := by
  filter_upwards [eventually_cutoffDerivativeWickBand_tested_interval_moment S hχ Q] with C₀ hF
  obtain ⟨C, hC, hF⟩ := hF
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q G hG he α r s hα hα' hr hs hsr L M mass K
  let : IsProbabilityMeasure I.P := hI.1
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  let U (a b : ℝ) := K * (b - a) ^ (1 - α)
  have hPt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ I.T) (x : Torus2) :
      (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => G ((t, x), ω)) volume a b) ∧
        eLpNorm (fun ω => ∫ t in a..b, G ((t, x), ω)) (ofReal r) I.P ≤
          (Module.finrank ℝ Y₂ : ℝ≥0∞) * ofReal (U a b) := by
    refine cutoffWick_interval_moment_of_coordinates hab (hG.comp_measurable
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) (by linarith) ?_
    intro ℓ hℓ
    obtain ⟨hInt, h⟩ := hF I hT₀ hκ hκ₁ hI k l m i j p q hG he x ℓ ha hab hb
    have hO := cutoffWick_interval_overlap_le (sub_nonneg.mpr hab)
      (show 0 ≤ 32 * (L ^ 2)⁻¹ by positivity) hα hα'
    refine ⟨hInt, (h r hr).2.trans (ofReal_le_ofReal ?_)⟩
    have hD : 0 ≤ C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M) := by positivity
    have hℓ' : C * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M) ≤
        C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M) := by
      calc
        _ = ‖ℓ‖ * (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)) := by ring
        _ ≤ _ := mul_le_of_le_one_left hD hℓ
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hO hℓ' (by positivity) (by positivity))
      (show 0 ≤ 192 * r ^ (3 / 2 : ℝ) by positivity))
    dsimp only [U, K]
    exact le_of_eq (by ring)
  refine ⟨fun x => (hPt le_rfl hI.2.2.1.1.le le_rfl x).1, ?_⟩
  intro a b ha hab hb
  let F (s : ℝ × Ω × Torus2) := G ((s.1, s.2.2), s.2.1)
  have hFm : StronglyMeasurable F := hG.comp_measurable
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))
  let J (v : Ω × Torus2) := ∫ t in a..b, F (t, v)
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  have hJ : StronglyMeasurable J := by
    simp only [J, intervalIntegral.integral_of_le hab]
    exact hFm.integral_prod_left'
  have hOut := cutoffWick_mixed_eLpNorm_le (ν := (volume : Measure Torus2))
    hJ.measurable hs hsr (fun x => (hPt ha hab hb x).2)
  refine hOut.trans_eq ?_
  change ((volume : Measure Torus2) univ) ^ s⁻¹ *
      ((Module.finrank ℝ Y₂ : ℝ≥0∞) * ofReal (K * (b - a) ^ (1 - α))) =
    (((volume : Measure Torus2) univ) ^ s⁻¹ * (Module.finrank ℝ Y₂ : ℝ≥0∞)) * _ * _
  rw [ofReal_mul (show 0 ≤ K by positivity)]
  ac_rfl

/-- Internal. After the cutoff maximum, resonant cubic bands are bounded by a
geometric majorant at the maximum of their four dyadic indices. -/
theorem eventually_cutoffDerivativeWickBand_sup_moment (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ ϰ : ℝ, 0 < kappaOf ϰ → kappaOf ϰ < 1 →
      2 * kappaOf ϰ < thetaOf ϰ → thetaOf ϰ ≤ 1 / 2 → 1 ≤ rOf ϰ →
      ∃ K : ℝ≥0∞, K < ∞ ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
          T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
          ∀ (k l : Fin 2) (i j p q : ℕ), ((2 : ℝ) ^ j) ^ (1 - thetaOf ϰ) ≤ (2 : ℝ) ^ i →
            let U (ω : Ω) := ⨆ m, timeNorm I ϰ (-thetaOf ϰ)
              (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)
            let ζ := ofReal ((2 : ℝ) ^ ((-thetaOf ϰ + 2 * kappaOf ϰ) / 4))
            AEMeasurable U I.P ∧ ∀ r : ℝ, 2 ≤ r →
              eLpNorm U (ofReal r) I.P ≤
                K * ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) * ofReal (r ^ (3 / 2 : ℝ)) *
                  (ζ ^ (4 : ℕ)) ^ max i (max j (max p q)) := by
  filter_upwards [eventually_cutoffDerivativeWickBand_mixed_interval_moment S hχ Q] with C₀ hF
  obtain ⟨C, hC, hF⟩ := hF
  intro ϰ hκ hκ₁ hθ hθ₁ hs
  let α := thetaOf ϰ - kappaOf ϰ
  let E := max 1 (max (rOf ϰ) (2 / kappaOf ϰ))
  let A := ((volume : Measure Torus2) univ) ^ (rOf ϰ)⁻¹ * (Module.finrank ℝ Y₂ : ℝ≥0∞)
  let g := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (kappaOf ϰ / 2))⁻¹
  let K := 5 * (12 * A * ofReal (192 * E ^ (3 / 2 : ℝ) * C) * g * ofReal (32 ^ α))
  have hg : g < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt
    (ENNReal.rpow_lt_one (by norm_num) (by positivity)))
  have hA : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)) (ENNReal.natCast_lt_top _)
  refine ⟨K, ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hA) ofReal_lt_top) hg)
      ofReal_lt_top), ?_⟩
  intro Ω _ I T₀ hT₀ hI k l i j p q hres U ζ
  let : IsProbabilityMeasure I.P := hI.1
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hα' : α ≤ 1 / 2 := by dsimp [α]; linarith
  have hθ₀ : 0 < thetaOf ϰ := by linarith
  have hOne : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  let L := (2 : ℝ) ^ j
  let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  have hBound (r : ℝ) (hr : 2 ≤ r) (m : ℕ) :
      let N (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)
      AEMeasurable N I.P ∧ eLpNorm N (ofReal r) I.P ≤
        12 * A * ofReal (192 * E ^ (3 / 2 : ℝ) * C) * g *
          ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) * ofReal (r ^ (3 / 2 : ℝ)) *
            (ofReal (32 ^ α) * (ζ ^ (4 : ℕ)) ^ max i (max j (max p q))) := by
    intro N
    let v := max r E
    have hrv : r ≤ v := le_max_left _ _
    have hsv : rOf ϰ ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hκv : 2 / kappaOf ϰ ≤ v :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hGap : v⁻¹ ≤ kappaOf ϰ / 2 := by
      simpa only [inv_div] using inv_anti₀ (div_pos (by norm_num) hκ) hκv
    have he₀ : 1 ≤ E := le_max_left _ _
    have hv : v ≤ E * r := max_le (by nlinarith) (by nlinarith)
    obtain ⟨G, hG, hGe⟩ := exists_joint_cutoffDerivativeWickBand I hχ hT₀ hκ hκ₁ hI Q k l m i j p q
    obtain ⟨hint, hinc⟩ := hF I hT₀ hκ hκ₁ hI k l m i j p q hG hGe hα hα'
      (hr.trans hrv) (zero_lt_one.trans_le hs) hsv
    have h := cutoffDerivativeWickBand_timeNorm_le_of_interval_moments I ϰ Q k l m i j p q
      hI.2.2.1.1 hOne hθ₀ (lt_of_le_of_lt hθ₁ (by norm_num)) (by linarith : 1 ≤ v)
      (show v⁻¹ < 1 - α - (1 - thetaOf ϰ) by dsimp [α]; linarith) hs hG hGe hint hinc
    have hgap : (1 - ((2 : ℝ≥0∞)⁻¹) ^ (1 - α - (1 - thetaOf ϰ) - v⁻¹))⁻¹ ≤ g := by
      refine ENNReal.inv_le_inv.mpr (tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge
        (by norm_num) ?_) 1)
      dsimp [α]
      linarith
    refine ⟨h.1, (eLpNorm_le_eLpNorm_of_exponent_le (ofReal_le_ofReal hrv)).trans (h.2.trans ?_)⟩
    have hvp := Real.rpow_le_rpow (by linarith : 0 ≤ v) hv (by norm_num : 0 ≤ (3 / 2 : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity)] at hvp
    have hD : 0 ≤ (I.T ^ (-deltaLossOf ϰ)) ^ 4 := by positivity
    have hB := cutoffWick_bandScale (θ := thetaOf ϰ) (κ := kappaOf ϰ) hθ₀.le hα' i j p q hres
    have hFactor : ofReal (192 * v ^ (3 / 2 : ℝ) *
          (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * (L / M)) * (32 * (L ^ 2)⁻¹) ^ α) ≤
        ofReal (192 * E ^ (3 / 2 : ℝ) * C) * ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) *
          ofReal (r ^ (3 / 2 : ℝ)) *
            (ofReal (32 ^ α) * (ζ ^ (4 : ℕ)) ^ max i (max j (max p q))) := by
      calc
        _ = ofReal (192 * v ^ (3 / 2 : ℝ) * C) * ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) *
            ofReal ((L / M) * (32 * (L ^ 2)⁻¹) ^ α) := by
          rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]
          congr 1
          ring
        _ ≤ (ofReal (192 * E ^ (3 / 2 : ℝ) * C) * ofReal (r ^ (3 / 2 : ℝ))) *
            ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) *
              (ofReal (32 ^ α) * (ζ ^ (4 : ℕ)) ^ max i (max j (max p q))) := by
          refine mul_le_mul (mul_le_mul_left ?_ _) hB bot_le bot_le
          rw [← ofReal_mul (by positivity)]
          exact ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hvp hC.le])
        _ = _ := by ac_rfl
    rw [← mul_assoc]
    exact (mul_le_mul (mul_le_mul_right hFactor (12 * A)) hgap bot_le bot_le).trans_eq
      (by ac_rfl)
  refine ⟨AEMeasurable.iSup (fun m => (hBound 2 le_rfl m).1), ?_⟩
  intro r hr
  refine ((cutoffDerivativeWickBand_iSup_timeNorm_le I ϰ hχ hI.2.2.2.1 Q k l i j p q
    (ofReal_one ▸ ofReal_le_ofReal (by linarith : 1 ≤ r)) (fun m => (hBound r hr m).1)
    (fun m => (hBound r hr m).2)).2).trans_eq ?_
  dsimp only [K]
  ac_rfl

/-- Internal (#106; L12016–12049). The centered derivative cubic, with its three slot
contractions subtracted, is controlled in the negative temporal norm at chaos degree 3. -/
theorem cutoffDerivativeWick_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (_hQ : IsYEquivariant S Q)
    (_hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (fun ω m =>
        (fun t x => derivativeTriple I ϰ Q k l m ω ω ω t x) -
          contraction12 I ϰ Q k l ω m - contraction13 I ϰ Q k l ω m -
          contraction23 I ϰ Q k l ω m)
        (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3)) := by
  classical
  filter_upwards [eventually_cutoffDerivativeWickBand_sup_moment S _hχ Q,
    eventually_cutoffDerivativeWick_eq_band_sum S _hχ Q,
    eventually_cutoffDerivativeWickBand_mixed_interval_moment S _hχ Q] with C₀ hSup hEq hInc
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθ₁ : thetaOf ϰ ≤ 1 / 2 := (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)).trans hϰ.2.le
  have hκθ : 2 * kappaOf ϰ < thetaOf ϰ := by
    have h : ϰ ^ (48 : ℕ) ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    rw [kappaOf, thetaOf, show (64 : ℕ) = 48 + 16 by decide, pow_add]
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (pow_pos hϰ.1 _)
      (show 2 * ϰ ^ (48 : ℕ) < 1 by linarith [hϰ.2])
  have hκ₁ : kappaOf ϰ < 1 := by linarith
  have hs : 1 ≤ rOf ϰ := by
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
    exact (one_le_inv₀ (pow_pos hϰ.1 _)).2 (pow_le_one₀ hϰ.1.le hϰ₁)
  obtain ⟨K, hK, hSup⟩ := hSup ϰ hκ hκ₁ hκθ hθ₁ hs
  obtain ⟨_, _, hInc⟩ := hInc
  let ζ := ofReal ((2 : ℝ) ^ ((-thetaOf ϰ + 2 * kappaOf ϰ) / 4))
  have hζ : ζ < 1 := ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let F := K * ((1 - ζ)⁻¹) ^ (4 : ℕ)
  have hF : F < ∞ := ENNReal.mul_lt_top hK (ENNReal.pow_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hζ)))
  let C := F.toReal + 1
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ I hI k l
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let d (j : ℕ) := (2 : ℝ) ^ j
  let res : Set (ℕ × ℕ) := {v | lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
  let R := ↥res
  let J := R × ℕ × ℕ
  let A (m : ℕ) := (Finset.range (2 * (m + 1) + 1) ×ˢ (Finset.range (m + 2))).preimage
    (Subtype.val : R → ℕ × ℕ) Subtype.val_injective.injOn
  let s (m : ℕ) : Finset J := A m ×ˢ (cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1))
  let b (m : ℕ) (v : J) := cutoffDerivativeWickBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2
  let B (v : J) (m : ℕ) (ω : Ω) := if v ∈ s m then b m v ω else 0
  let N := timeNorm I ϰ (-thetaOf ϰ) (F := Y₂)
  have hN₀ : N 0 = 0 := by
    simpa [N, timeNorm] using timeRegLrENorm_smul I.T (-thetaOf ϰ)
      (ofReal (rOf ϰ)) (0 : ℝ) (0 : ℝ → Torus2 → Y₂)
  have hNr : 1 ≤ ofReal (rOf ϰ) := ofReal_one ▸ ofReal_le_ofReal hs
  have hNa : ∀ x y, N (x + y) ≤ N x + N y := timeRegLrENorm_add_le _ _ hNr
  have hNsub (x y : ℝ → Torus2 → Y₂) : N (x - y) ≤ N x + N y := by
    have hneg : N (-y) = N y := by
      simpa [N, timeNorm] using timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ)) (-1 : ℝ) y
    rw [sub_eq_add_neg, ← hneg]
    exact hNa _ _
  have hJ (m : ℕ) (v : J) : ∃ G : Z × Ω → Y₂, StronglyMeasurable G ∧
      (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T → G (z, ω) = b m v ω z.1 z.2) ∧
      ∀ x : Torus2, ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => G ((t, x), ω)) volume 0 I.T := by
    obtain ⟨G, hG, he⟩ := exists_joint_cutoffDerivativeWickBand I _hχ le_rfl hκ hκ₁ hI Q k l
      m v.1.1.1 v.1.1.2 v.2.1 v.2.2
    exact ⟨G, hG, he, (hInc I le_rfl hκ hκ₁ hI k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 hG he
      (α := 0) (r := max 2 (rOf ϰ)) (s := rOf ϰ) (by norm_num) (by norm_num) (le_max_left _ _)
      (zero_lt_one.trans_le hs) (le_max_right _ _)).1⟩
  have hMeas (m : ℕ) (a : Finset J) : AEMeasurable (fun ω => N (∑ v ∈ a, b m v ω)) I.P :=
    cutoffWick_timeRegLrENorm_measurable_finset hI.2.2.1.1 (hI.2.2.1.2.trans (by norm_num))
      (by linarith : -1 < -thetaOf ϰ) (neg_lt_zero.mpr hθ) hNr ofReal_ne_top a (hJ m)
  have hMasked (v : J) (m : ℕ) : AEMeasurable (fun ω => N (B v m ω)) I.P := by
    by_cases hv : v ∈ s m
    · simpa only [B, ite_eq_left hv, Finset.sum_singleton] using hMeas m {v}
    · simpa only [B, ite_eq_right hv, hN₀] using (measurable_const (a := (0 : ℝ≥0∞))).aemeasurable
  have hSum (m : ℕ) (ω : Ω) : (∑ v ∈ s m, B v m ω) = ∑ v ∈ s m, b m v ω :=
    Finset.sum_congr rfl fun v hv => ite_eq_left hv
  have hPlat (v : J) : ∃ M : ℕ, ∀ m ≥ M, ∀ ω, B v m ω = B v M ω := by
    let M := max v.1.1.1 (max v.1.1.2 (max v.2.1 v.2.2)) + 3
    have hmem (m : ℕ) (hm : M ≤ m) : v ∈ s m ↔
        lowDyadicScale I.T ≤ d v.2.1 ∧ lowDyadicScale I.T ≤ d v.2.2 := by
      have hi : v.1.1.1 ≤ max v.1.1.1 (max v.1.1.2 (max v.2.1 v.2.2)) := le_max_left _ _
      have hj : v.1.1.2 ≤ max v.1.1.1 (max v.1.1.2 (max v.2.1 v.2.2)) := by omega
      have hp : v.2.1 ≤ max v.1.1.1 (max v.1.1.2 (max v.2.1 v.2.2)) := by omega
      have hq : v.2.2 ≤ max v.1.1.1 (max v.1.1.2 (max v.2.1 v.2.2)) := by omega
      have hvA : v.1 ∈ A m := Finset.mem_preimage.2 (Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
      change v ∈ A m ×ˢ (_ ×ˢ _) ↔ _
      rw [Finset.mem_product, and_iff_right hvA, Finset.mem_product]
      simp only [cappedScales, Finset.mem_filter, Finset.mem_range, d,
        show v.2.1 < m + 1 + 1 by omega, show v.2.2 < m + 1 + 1 by omega, true_and]
    refine ⟨M, fun m hm ω => ?_⟩
    by_cases hv : v ∈ s M
    · simp only [B, ite_eq_left ((hmem m hm).2 ((hmem M le_rfl).1 hv)), ite_eq_left hv]
      exact cutoffDerivativeWickBand_eq_of_plateau I ϰ _hχ hI.2.2.2.1 Q k l _ _ _ _ ω
        ((Nat.add_le_add_right (le_max_right _ _) 3).trans hm)
        (Nat.add_le_add_right (le_max_right _ _) 3)
    · have hm' : v ∉ s m := fun h => hv ((hmem M le_rfl).2 ((hmem m hm).1 h))
      simp only [B, ite_eq_right hm', ite_eq_right hv]
  let H := {v : ℕ × ℕ × ℕ × ℕ | (v.1, v.2.1) ∈ res}
  let E : J ≃ H := ⟨fun v => ⟨(v.1.1.1, v.1.1.2, v.2), v.1.2⟩,
    fun v => (⟨(v.1.1, v.1.2.1), v.2⟩, v.1.2.2), fun _ => rfl, fun _ => rfl⟩
  let U (v : J) (ω : Ω) := ⨆ m, N (B v m ω)
  let w (v : ℕ × ℕ × ℕ × ℕ) (ω : Ω) := if h : v ∈ H then U (E.symm ⟨v, h⟩) ω else 0
  have hw (ω : Ω) : (∑' v, w v ω) = ∑' v, U v ω := by
    have he : (fun v => w v ω) = H.indicator (fun v => w v ω) := by
      funext v; by_cases h : v ∈ H <;> simp [w, h]
    rw [he, ← tsum_subtype, ← E.tsum_eq]
    exact tsum_congr fun v => by simp [w, (E v).2]
  have hm (v) : AEMeasurable (w v) I.P := by
    by_cases h : v ∈ H
    · simpa only [w, dite_eq_left h] using AEMeasurable.iSup (hMasked (E.symm ⟨v, h⟩))
    · simpa only [w, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0∞))).aemeasurable
  have hMom : Moment I.P (fun ω => ∑' v, U v ω) 3 (rawScale I.T ϰ C 3) := by
    refine ⟨AEMeasurable.tsum (fun v => AEMeasurable.iSup (hMasked v)), fun r hr => ?_⟩
    rw [← show (fun ω => ∑' v, w v ω) = _ from funext hw]
    refine (cutoffWick_eLpNorm_tsum_four_le (B := K * ofReal ((I.T ^ (-deltaLossOf ϰ)) ^ 4) *
      ofReal (r ^ (3 / 2 : ℝ))) (by linarith : 1 ≤ r) hζ w hm (fun v => ?_)).trans ?_
    · by_cases h : v ∈ H
      · let a := E.symm ⟨v, h⟩
        have hSup' := hSup I le_rfl hI k l a.1.1.1 a.1.1.2 a.2.1 a.2.2
          (le_of_lt (lt_of_not_ge a.1.2.2.2.1))
        rw [show w v = U a by funext ω; simp only [w, dite_eq_left h, a]]
        refine (eLpNorm_mono_enorm_ae (AEMeasurable.iSup (hMasked a)).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)).trans (hSup'.2 r hr)
        simp only [enorm_eq_self]
        exact iSup_le fun m => by
          by_cases hm : a ∈ s m
          · simpa only [B, ite_eq_left hm] using le_iSup (fun m => N (b m a ω)) m
          · simp only [B, ite_eq_right hm, hN₀, zero_le]
      · simp [w, h]
    · have hLoss := cutoffWick_time_loss_le hϰ.1.le hϰ.2.le hI.2.2.1.1
        (hI.2.2.1.2.trans (by norm_num))
      have hCF : F ≤ ofReal C := (ofReal_toReal hF.ne).ge.trans
        (ofReal_le_ofReal (by dsimp [C]; linarith))
      simp only [rawScale, Nat.cast_ofNat]
      have hC₀ : 0 ≤ C := by dsimp [C]; positivity
      rw [ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg hI.2.2.1.1.le _)), ofReal_mul hC₀]
      exact (show _ ≤ F * ofReal (I.T ^ (-(3 * lambda1Of ϰ / 2))) * ofReal (r ^ (3 / 2 : ℝ)) from
        (le_of_eq (by dsimp [F]; ac_rfl)).trans
          (mul_le_mul_left (mul_le_mul_right (ofReal_le_ofReal hLoss) F) _)).trans
        (mul_le_mul_left (mul_le_mul_left hCF _) _)
  have hc := cutoffWick_control_of_summable_plateau N hN₀ hNa hNsub s B
    (fun m v hv _ => ite_eq_right hv) hPlat (fun m => (hMeas m (s m)).congr (ae_of_all _ fun ω =>
      congrArg N (hSum m ω).symm)) hMom
  let X (ω : Ω) (m : ℕ) := (fun t x => derivativeTriple I ϰ Q k l m ω ω ω t x) -
    contraction12 I ϰ Q k l ω m - contraction13 I ϰ Q k l ω m - contraction23 I ϰ Q k l ω m
  have he : ∀ᵐ ω ∂I.P, ∀ m, ∀ t ∈ Ioc 0 I.T, X ω m t = (∑ v ∈ s m, B v m ω) t := by
    filter_upwards [ae_all_iff.2 fun m => hEq I le_rfl hκ hκ₁ hθ₁ hI k l m] with ω hω
    intro m t ht
    rw [hSum]
    funext x
    simp only [X, s, b, Finset.sum_apply, Pi.sub_apply]
    rw [Finset.sum_product (A m) (cappedScales I.T (m + 1) ×ˢ cappedScales I.T (m + 1))]
    simp_rw [Finset.sum_product (cappedScales I.T (m + 1)) (cappedScales I.T (m + 1))]
    exact hω m t ht x
  have hN : ∀ᵐ ω ∂I.P, ∀ m, N (X ω m) = N (∑ v ∈ s m, B v m ω) :=
    he.mono fun ω hω m => timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) (hω m)
  have hS : (fun ω => ⨆ m, N (X ω m)) =ᵐ[I.P] fun ω => ⨆ m, N (∑ v ∈ s m, B v m ω) :=
    hN.mono fun ω hω => iSup_congr hω
  have hm' (m : ℕ) : (fun ω => N (X ω m)) =ᵐ[I.P] fun ω => N (∑ v ∈ s m, B v m ω) :=
    hN.mono fun ω hω => hω m
  refine ⟨⟨hc.1.1.congr hS.symm, fun r hr => ?_⟩,
    fun m => (hc.2.1 m).congr (hm' m).symm, ?_⟩
  · rw [eLpNorm_congr_ae hS]
    exact hc.1.2 r hr
  · filter_upwards [he, hc.2.2] with ω hω h
    refine h.congr fun mm => (timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) ?_).symm
    intro t ht
    change X ω mm.1 t - X ω mm.2 t = _
    rw [hω mm.1 t ht, hω mm.2 t ht]
    rfl

end Cutoff

end YangMillsGlobal.Proofs.CutoffEnhancement
