/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.SlabFieldChaos
public import YangMillsGlobal.Stochastic.SecondChaosMoments

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-! # Second-chaos moments of bilinear slab-field pairings

Internal helpers for issue #107, `Yang-Mills_Global.tex` §10.3, L13194–13205 and L13231–13241.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section SlabFieldSecondChaos

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

private theorem integrable_of_uniform_bound_slabField
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} [IsFiniteMeasure μ] {f : A → E} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf (ae_of_all _ hC)

private theorem integrable_mul_of_uniform_bound_slabField
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {u v : A → ℝ} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) {b : ℝ} (hb : 0 ≤ b)
    (hub : ∀ z, ‖u z‖ ≤ b) (hvb : ∀ z, ‖v z‖ ≤ b) : Integrable (fun z => u z * v z) μ := by
  refine integrable_of_uniform_bound_slabField (hu.mul hv).aestronglyMeasurable (C := b * b) ?_
  intro z
  rw [norm_mul]
  exact mul_le_mul (hub z) (hvb z) (norm_nonneg _) hb

private theorem stronglyMeasurable_apply_slabField
    {A E F : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E →L[ℝ] F} {g : A → E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => f x (g x)) :=
  (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hf.prodMk hg)

omit [FiniteDimensional ℝ Y] in
private theorem bilinear_sum_slabField {ι : Type*} [Fintype ι]
    (β : Y →L[ℝ] Y →L[ℝ] ℝ) (E : ι → Y) (f g : ι → ℝ) :
    β (∑ i, f i • E i) (∑ j, g j • E j) =
      ∑ p : ι × ι, β (E p.1) (E p.2) * (f p.1 * g p.2) := by
  classical
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem integrable_centered_slabField_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ i, Continuous fun x => F x i) (hG : ∀ i, Continuous fun x => G x i)
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : StronglyMeasurable β) {M : ℝ}
    (hM : ∀ x, ‖β x‖ ≤ M) :
    let E := stdOrthonormalBasis ℝ Y
    Integrable (fun x => ∑ p : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
      β x (E p.1) (E p.2) • hW.centeredPairLp (F x p.1) (G x p.2)) := by
  intro E
  refine integrable_finsetSum _ (fun p _ => ?_)
  have hc := continuous_centeredPairLp_of_continuous hW (hF p.1) (hG p.2)
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  have hm : StronglyMeasurable (fun x => β x (E p.1) (E p.2)) :=
    stronglyMeasurable_apply_slabField (stronglyMeasurable_apply_slabField hβ
      stronglyMeasurable_const) stronglyMeasurable_const
  apply integrable_of_uniform_bound_slabField
    (hm.smul hc.stronglyMeasurable).aestronglyMeasurable (C := max M 0 * max C 0)
  intro x
  have hb : ‖β x (E p.1) (E p.2)‖ ≤ max M 0 := by
    refine ((β x).le_opNorm₂ _ _).trans ?_
    simpa only [E.norm_eq_one, mul_one] using (hM x).trans (le_max_left M 0)
  change ‖β x (E p.1) (E p.2) • hW.centeredPairLp (F x p.1) (G x p.2)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul hb ((hC (mem_range_self x)).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private theorem ae_centered_integral_slabField_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {U V : Torus2 × Ω → Y}
    (hU : MemLp U 2 ((volume : Measure Torus2).prod P))
    (hV : MemLp V 2 ((volume : Measure Torus2).prod P))
    (hUrep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    (hVrep : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => V (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G x))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : StronglyMeasurable β) {M : ℝ}
    (hM : ∀ x, ‖β x‖ ≤ M) :
    let E := stdOrthonormalBasis ℝ Y
    let f (x : Torus2) := ∑ p : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
      β x (E p.1) (E p.2) • hW.centeredPairLp (F x p.1) (G x p.2)
    let X (ω : Ω) := ∫ x, β x (U (x, ω)) (V (x, ω))
    Integrable f → (∀ᵐ ω ∂P, Integrable (fun x => β x (U (x, ω)) (V (x, ω)))) ∧
      Integrable X P ∧ (fun ω => X ω - ∫ u, X u ∂P) =ᵐ[P] ((∫ x, f x : Lp ℝ 2 P) : Ω → ℝ) := by
  classical
  intro E f X hf
  let μ := (volume : Measure Torus2).prod P
  let U' := hU.aestronglyMeasurable.mk U
  let V' := hV.aestronglyMeasurable.mk V
  let B (p : Torus2 × Ω) := β p.1 (U' p) (V' p)
  have hU' := hU.aestronglyMeasurable.stronglyMeasurable_mk
  have hV' := hV.aestronglyMeasurable.stronglyMeasurable_mk
  have hB : StronglyMeasurable B := stronglyMeasurable_apply_slabField
    (stronglyMeasurable_apply_slabField (hβ.comp_measurable measurable_fst) hU') hV'
  have hUV : Integrable (fun p => ‖U' p‖ * ‖V' p‖) μ :=
    ((hU.ae_eq hU.aestronglyMeasurable.ae_eq_mk).norm).integrable_mul
      ((hV.ae_eq hV.aestronglyMeasurable.ae_eq_mk).norm)
  have hBi : Integrable B μ := by
    refine (hUV.const_mul (max M 0)).mono' hB.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [← mul_assoc]
    exact (β p.1).le_of_opNorm₂_le_of_le ((hM p.1).trans (le_max_left _ _)) le_rfl le_rfl
  let m (x : Torus2) := ∫ ω, B (x, ω) ∂P
  let Q (p : Torus2 × Ω) := B p - m p.1
  have hQ : Measurable Q :=
    (hB.sub (hB.integral_prod_right'.comp_measurable measurable_fst)).measurable
  have hRep : ∀ᵐ x ∂(volume : Measure Torus2), (fun ω => Q (x, ω)) =ᵐ[P] f x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hU.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hV.aestronglyMeasurable.ae_eq_mk, hUrep, hVrep]
      with x hxU hxV hxUrep hxVrep
    let I := hW.cylindricalIntegration
    let c (p : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)) := β x (E p.1) (E p.2)
    have hBrep : (fun ω => B (x, ω)) =ᵐ[P]
        fun ω => ∑ p, c p * (I (F x p.1) ω * I (G x p.2) ω) := by
      filter_upwards [hxU, hxV, hxUrep, hxVrep] with ω h₁ h₂ h₃ h₄
      change U (x, ω) = U' (x, ω) at h₁
      change V (x, ω) = V' (x, ω) at h₂
      change β x (U' (x, ω)) (V' (x, ω)) = _
      rw [← h₁, ← h₂, h₃, h₄]
      exact bilinear_sum_slabField (β x) E (fun i => I (F x i) ω) (fun j => I (G x j) ω)
    have hm : m x = ∑ p, c p * inner ℝ (F x p.1) (G x p.2) := by
      rw [show m x = ∫ ω, B (x, ω) ∂P from rfl, integral_congr_ae hBrep]
      rw [integral_finsetSum _ (f := fun p ω => c p * (I (F x p.1) ω * I (G x p.2) ω))
        (fun p _ => ?_)]
      · exact Finset.sum_congr rfl fun p _ =>
          (integral_const_mul _ _).trans (congrArg (c p * ·)
            (hW.integral_mul_cylindricalIntegration (F x p.1) (G x p.2)))
      · exact ((Lp.memLp (I (F x p.1))).integrable_mul
          (Lp.memLp (I (G x p.2)))).const_mul (c p)
    filter_upwards [hBrep, Lp.coeFn_fun_finsetSum Finset.univ
      (fun p => c p • hW.centeredPairLp (F x p.1) (G x p.2)),
      ae_all_iff.2 (fun p => Lp.coeFn_smul (c p) (hW.centeredPairLp (F x p.1) (G x p.2))),
      ae_all_iff.2 (fun p : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y) =>
        hW.ae_centeredPairLp (F x p.1) (G x p.2))] with ω h₁ h₂ h₃ h₄
    change B (x, ω) - m x = (f x : Ω → ℝ) ω
    rw [h₁, hm, ← Finset.sum_sub_distrib]
    change _ = ((∑ p, c p • hW.centeredPairLp (F x p.1) (G x p.2) : Lp ℝ 2 P) : Ω → ℝ) ω
    rw [h₂]
    apply Finset.sum_congr rfl
    intro p _
    rw [h₃ p, Pi.smul_apply, h₄ p, smul_eq_mul, mul_sub]
  obtain ⟨_, hQeq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hf hQ hRep
  have hSwap : MeasurePreserving Prod.swap (P.prod (volume : Measure Torus2)) μ :=
    Measure.measurePreserving_swap
  have hBae : ∀ᵐ ω ∂P, (fun x => β x (U (x, ω)) (V (x, ω))) =ᵐ[volume] fun x => B (x, ω) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (hSwap.quasiMeasurePreserving.ae hU.aestronglyMeasurable.ae_eq_mk),
      Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hV.aestronglyMeasurable.ae_eq_mk)]
      with ω h₁ h₂
    filter_upwards [h₁, h₂] with x hx hy
    change U (x, ω) = U' (x, ω) at hx
    change V (x, ω) = V' (x, ω) at hy
    change _ = β x (U' (x, ω)) (V' (x, ω))
    rw [hx, hy]
  have hXeq : X =ᵐ[P] fun ω => ∫ x, B (x, ω) := hBae.mono fun _ h => integral_congr_ae h
  have hMean : (∫ u, X u ∂P) = ∫ x, m x :=
    (integral_congr_ae hXeq).trans (integral_integral_swap hBi).symm
  refine ⟨?_, hBi.integral_prod_right.congr hXeq.symm, ?_⟩
  · filter_upwards [hBi.prod_left_ae, hBae] with ω hω heq
    exact hω.congr heq.symm
  · filter_upwards [hBi.prod_left_ae, hQeq, hXeq] with ω hω heq hx
    rw [hx, hMean, ← integral_sub hω hBi.integral_prod_left]
    exact heq

private theorem integral_prod_sum_slabField
    {I J Z : Type*} [Fintype I] [Fintype J] [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] (s : I → ℝ) (t : J → ℝ)
    (a b : I → Z → ℝ) (c d : J → Z → ℝ)
    (hac : ∀ i j, Integrable (fun z => a i z * c j z) μ)
    (hbd : ∀ i j, Integrable (fun z => b i z * d j z) μ) :
    (∫ z : Z × Z, (∑ i, s i * (a i z.1 * b i z.2)) *
        (∑ j, t j * (c j z.1 * d j z.2)) ∂μ.prod μ) =
      ∑ i, ∑ j, s i * (t j * ((∫ z, a i z * c j z ∂μ) * (∫ z, b i z * d j z ∂μ))) := by
  classical
  let H (i : I) (j : J) (z : Z × Z) :=
    (s i * t j) * ((a i z.1 * c j z.1) * (b i z.2 * d j z.2))
  have hH (i : I) (j : J) : Integrable (H i j) (μ.prod μ) :=
    ((hac i j).mul_prod (hbd i j)).const_mul _
  calc
    _ = ∫ z, ∑ i, ∑ j, H i j z ∂μ.prod μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      dsimp only
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [H]
      ring
    _ = ∑ i, ∑ j, ∫ z, H i j z ∂μ.prod μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hH i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hH i j)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [H]
      rw [integral_const_mul, integral_prod_mul (fun z => a i z * c j z)
        (fun z => b i z * d j z)]
      ring

private theorem norm_sq_integral_le_slabField_kernel
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Torus2 → E} (hf : Integrable f) {B : Torus2 → Z × Z → ℝ}
    (hB : StronglyMeasurable (Function.uncurry B)) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x z, ‖B x z‖ ≤ C)
    (hinner : ∀ x y, inner ℝ (f x) (f y) =
      ∫ z, B x z * (B y z + B y z.swap) ∂μ.prod μ) :
    ‖∫ x, f x‖ ^ 2 ≤ 2 * ∫ z, (∫ x, B x z) ^ 2 ∂μ.prod μ := by
  let ν := μ.prod μ
  let A (x : Torus2) (z : Z × Z) := B x z + B x z.swap
  let Q (z : Z × Z) := ∫ x, B x z
  let R (z : Z × Z) := ∫ x, A x z
  have hA : StronglyMeasurable (Function.uncurry A) :=
    hB.add (hB.comp_measurable (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
  have hAb (x : Torus2) (z : Z × Z) : ‖A x z‖ ≤ C + C :=
    (norm_add_le _ _).trans (add_le_add (hC x z) (hC x z.swap))
  have hCol (z : Z × Z) : Integrable (fun x => B x z) :=
    integrable_of_uniform_bound_slabField
      (hB.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (fun x => hC x z)
  have hACol (z : Z × Z) : Integrable (fun x => A x z) := (hCol z).add (hCol z.swap)
  have hR (z : Z × Z) : R z = Q z + Q z.swap := integral_add (hCol z) (hCol z.swap)
  have hQm : StronglyMeasurable Q := hB.integral_prod_left'
  have hRm : StronglyMeasurable R := hA.integral_prod_left'
  let D := ∫ _ : Torus2, C
  have hQb (z : Z × Z) : ‖Q z‖ ≤ D :=
    norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun x => hC x z)
  have hRb (z : Z × Z) : ‖R z‖ ≤ D + D := by
    rw [hR]
    exact (norm_add_le _ _).trans (add_le_add (hQb z) (hQb z.swap))
  have hD₀ : 0 ≤ D := integral_nonneg fun _ => hC₀
  have hInt (x : Torus2) :
      Integrable (fun p : Torus2 × (Z × Z) => B x p.2 * A p.1 p.2) (volume.prod ν) := by
    refine integrable_of_uniform_bound_slabField ?_ (C := C * (C + C)) ?_
    · exact ((hB.comp_measurable (measurable_const.prodMk measurable_snd)).mul
        hA).aestronglyMeasurable
    · intro p
      rw [norm_mul]
      exact mul_le_mul (hC x p.2) (hAb p.1 p.2) (norm_nonneg _) hC₀
  have hIntR :
      Integrable (fun p : Torus2 × (Z × Z) => B p.1 p.2 * R p.2) (volume.prod ν) := by
    refine integrable_of_uniform_bound_slabField ?_ (C := C * (D + D)) ?_
    · exact (hB.mul (hRm.comp_measurable measurable_snd)).aestronglyMeasurable
    · intro p
      rw [norm_mul]
      exact mul_le_mul (hC p.1 p.2) (hRb p.2) (norm_nonneg _) hC₀
  have hNorm : ‖∫ x, f x‖ ^ 2 = ∫ z, Q z * R z ∂ν := by
    calc
      ‖∫ x, f x‖ ^ 2 = ∫ x, ∫ y, inner ℝ (f x) (f y) := by
        rw [← real_inner_self_eq_norm_sq, ← integral_inner hf]
        exact integral_congr_ae (ae_of_all _ fun x =>
          (real_inner_comm _ _).trans (integral_inner hf (f x)).symm)
      _ = ∫ x, ∫ z, B x z * R z ∂ν := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [hinner]
        rw [integral_integral_swap (hInt x)]
        exact integral_congr_ae (ae_of_all _ fun z => integral_const_mul _ _)
      _ = _ := by
        rw [integral_integral_swap hIntR]
        exact integral_congr_ae (ae_of_all _ fun z => integral_mul_const _ _)
  have hQsw : StronglyMeasurable (fun z : Z × Z => Q z.swap) :=
    hQm.comp_measurable measurable_swap
  have hSq : Integrable (fun z => Q z ^ 2) ν := by
    refine integrable_of_uniform_bound_slabField (hQm.pow 2).aestronglyMeasurable
      (C := D ^ 2) fun z => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQb z) _
  have hSqsw : Integrable (fun z => Q z.swap ^ 2) ν := hSq.swap
  have hCross : Integrable (fun z : Z × Z => Q z * Q z.swap) ν := by
    refine integrable_of_uniform_bound_slabField (hQm.mul hQsw).aestronglyMeasurable
      (C := D ^ 2) fun z => ?_
    rw [norm_mul, pow_two]
    exact mul_le_mul (hQb z) (hQb z.swap) (norm_nonneg _) hD₀
  let hL := (memLp_two_iff_integrable_sq_norm hQm.aestronglyMeasurable).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hSq)
  let hT := (memLp_two_iff_integrable_sq_norm hQsw.aestronglyMeasurable).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hSqsw)
  let q := hL.toLp Q
  let qt := hT.toLp (fun z : Z × Z => Q z.swap)
  have hIn : inner ℝ q qt = ∫ z, Q z * Q z.swap ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp, hT.coeFn_toLp] with z hz ht
    change inner ℝ (q z) (qt z) = _
    rw [hz, ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hSquare (u : Lp ℝ 2 ν) {g : Z × Z → ℝ} (hu : (u : Z × Z → ℝ) =ᵐ[ν] g) :
      ‖u‖ ^ 2 = ∫ z, g z ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    change inner ℝ (u z) (u z) = _
    rw [hz, RCLike.inner_apply, conj_trivial, pow_two]
  have hEq : ‖qt‖ = ‖q‖ := by
    have hsq := (hSquare qt hT.coeFn_toLp).trans
      ((integral_prod_swap (fun z => Q z ^ 2)).trans (hSquare q hL.coeFn_toLp).symm)
    nlinarith only [hsq, norm_nonneg q, norm_nonneg qt]
  have hCS : (∫ z, Q z * Q z.swap ∂ν) ≤ ∫ z, Q z ^ 2 ∂ν := by
    rw [← hIn, ← hSquare q hL.coeFn_toLp, pow_two]
    simpa only [hEq] using (le_abs_self (inner ℝ q qt)).trans (abs_real_inner_le_norm q qt)
  calc
    ‖∫ x, f x‖ ^ 2 = (∫ z, Q z ^ 2 ∂ν) + ∫ z, Q z * Q z.swap ∂ν := by
      rw [hNorm, ← integral_add hSq hCross]
      exact integral_congr_ae (ae_of_all _ fun z => by
        change Q z * R z = Q z ^ 2 + Q z * Q z.swap
        rw [hR, mul_add, pow_two])
    _ ≤ _ := by linarith only [hCS]

private theorem integral_slabField_noise_indices
    {Z ι : Type*} [MeasurableSpace Z] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    {μ : Measure Z} [IsFiniteMeasure μ] {H : (Z × ι) × (Z × ι) → ℝ}
    (hH : StronglyMeasurable H) {C : ℝ} (hC : ∀ z, ‖H z‖ ≤ C) :
    let ν := μ.prod (Measure.count : Measure ι)
    Integrable (fun z : Z × Z => ∑ i, ∑ j, H ((z.1, i), (z.2, j))) (μ.prod μ) ∧
      (∫ z, H z ∂ν.prod ν) = ∫ z : Z × Z, ∑ i, ∑ j, H ((z.1, i), (z.2, j)) ∂μ.prod μ := by
  classical
  intro ν
  let κ : Measure ι := Measure.count
  let perm : Z × (ι × ι) ≃ᵐ ι × (Z × ι) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ι)).trans
        MeasurableEquiv.prodAssoc)
  have hperm : MeasurePreserving perm (μ.prod (κ.prod κ)) (κ.prod (μ.prod κ)) :=
    (measurePreserving_prodAssoc κ μ κ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id κ)).comp
        (measurePreserving_prodAssoc μ κ κ).symm)
  let regroup : (Z × Z) × (ι × ι) ≃ᵐ (Z × ι) × (Z × ι) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl Z).prodCongr perm).trans MeasurableEquiv.prodAssoc.symm)
  have hr : MeasurePreserving regroup ((μ.prod μ).prod (κ.prod κ)) (ν.prod ν) :=
    (measurePreserving_prodAssoc μ κ (μ.prod κ)).symm.comp
      (((MeasurePreserving.id μ).prod hperm).comp (measurePreserving_prodAssoc μ μ (κ.prod κ)))
  have hHi : Integrable (H ∘ regroup) ((μ.prod μ).prod (κ.prod κ)) :=
    integrable_of_uniform_bound_slabField
      (hH.comp_measurable regroup.measurable).aestronglyMeasurable
      (fun z => hC (regroup z))
  have hEq (z : Z × Z) : (∫ ij, H (regroup (z, ij)) ∂κ.prod κ) =
      ∑ i, ∑ j, H ((z.1, i), (z.2, j)) := by
    have hi : Integrable (fun ij => H (regroup (z, ij))) (κ.prod κ) :=
      integrable_of_uniform_bound_slabField (StronglyMeasurable.aestronglyMeasurable
        (hH.comp_measurable (regroup.measurable.comp (measurable_const.prodMk measurable_id))))
        (fun ij => hC (regroup (z, ij)))
    rw [integral_prod _ hi]
    simp only [κ, integral_count]
    rfl
  exact ⟨hHi.integral_prod_left.congr (ae_of_all _ hEq),
    (hr.integral_comp' H).symm.trans ((integral_prod _ hHi).trans (integral_congr_ae
      (ae_of_all _ hEq)))⟩

omit [FiniteDimensional ℝ Y] in
private theorem inner_slabField_noise_coordinates
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (e : OrthonormalBasis ι ℝ Y) {D : Set (ℝ × Torus2)} (hD : MeasurableSet D)
    [IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict D)]
    {f g : cylindricalIntervalClosure Y} {u v : (ℝ × Torus2) → Y}
    (hf : (f : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] u)
    (hg : (g : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] v)
    (h0 : ∀ z ∉ D, u z = 0)
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) {C : ℝ}
    (hCu : ∀ z, ‖u z‖ ≤ C) (hCv : ∀ z, ‖v z‖ ≤ C) :
    inner ℝ f g = ∫ p : (ℝ × Torus2) × ι, inner ℝ (u p.1) (e p.2) * inner ℝ (v p.1) (e p.2)
      ∂((volume : Measure (ℝ × Torus2)).restrict D).prod Measure.count := by
  let η := (volume : Measure (ℝ × Torus2)).restrict D
  let h (p : (ℝ × Torus2) × ι) := inner ℝ (u p.1) (e p.2) * inner ℝ (v p.1) (e p.2)
  have he : StronglyMeasurable (e : ι → Y) := (SimpleFunc.ofFinite (e : ι → Y)).stronglyMeasurable
  have hi : Integrable h (η.prod Measure.count) := by
    have hm (a : (ℝ × Torus2) → Y) (ha : StronglyMeasurable a) :
        StronglyMeasurable (fun p : (ℝ × Torus2) × ι => inner ℝ (a p.1) (e p.2)) :=
      (ha.comp_measurable measurable_fst).inner (he.comp_measurable measurable_snd)
    refine integrable_of_uniform_bound_slabField ((hm _ hu).mul (hm _ hv)).aestronglyMeasurable
      (C := C * C) fun p => ?_
    have hb (w : Y) : ‖inner ℝ w (e p.2)‖ ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs, e.norm_eq_one, mul_one] using abs_real_inner_le_norm w (e p.2)
    rw [norm_mul]
    exact mul_le_mul ((hb _).trans (hCu p.1)) ((hb _).trans (hCv p.1)) (norm_nonneg _)
      ((norm_nonneg _).trans (hCu p.1))
  change inner ℝ (f : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (g : Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, integral_prod h hi, ← integral_indicator hD]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with z hz hz'
  rw [hz, hz']
  by_cases hd : z ∈ D
  · rw [indicator_of_mem hd, integral_count, ← e.sum_inner_mul_inner (u z) (v z)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (inner ℝ (u z) (e i) * ·) (real_inner_comm (v z) (e i))
  · rw [indicator_of_notMem hd, h0 z hd, inner_zero_left]

private theorem inner_centered_slabField_rows_eq_kernel
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    (hW : IsCylindricalWiener 𝓕 P W)
    (F₁ F₂ G₁ G₂ : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (r₁ r₂ s₁ s₂ : Fin (Module.finrank ℝ Y) → Z → ℝ)
    (h11 : ∀ i j, inner ℝ (F₁ i) (G₁ j) = ∫ z, r₁ i z * s₁ j z ∂μ)
    (h12 : ∀ i j, inner ℝ (F₁ i) (G₂ j) = ∫ z, r₁ i z * s₂ j z ∂μ)
    (h21 : ∀ i j, inner ℝ (F₂ i) (G₁ j) = ∫ z, r₂ i z * s₁ j z ∂μ)
    (h22 : ∀ i j, inner ℝ (F₂ i) (G₂ j) = ∫ z, r₂ i z * s₂ j z ∂μ)
    (hI11 : ∀ i j, Integrable (fun z => r₁ i z * s₁ j z) μ)
    (hI12 : ∀ i j, Integrable (fun z => r₁ i z * s₂ j z) μ)
    (hI21 : ∀ i j, Integrable (fun z => r₂ i z * s₁ j z) μ)
    (hI22 : ∀ i j, Integrable (fun z => r₂ i z * s₂ j z) μ)
    (c d : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y) → ℝ) :
    let B (z : Z × Z) := ∑ p, c p * (r₁ p.1 z.1 * r₂ p.2 z.2)
    let A (z : Z × Z) := ∑ p, d p * (s₁ p.1 z.1 * s₂ p.2 z.2)
    Integrable (fun z => B z * A z) (μ.prod μ) →
    Integrable (fun z => B z * A z.swap) (μ.prod μ) →
    inner ℝ (∑ p, c p • hW.centeredPairLp (F₁ p.1) (F₂ p.2))
      (∑ q, d q • hW.centeredPairLp (G₁ q.1) (G₂ q.2)) =
        ∫ z, B z * (A z + A z.swap) ∂μ.prod μ := by
  classical
  intro B A hBA hBT
  let I := Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)
  have he (z : Z × Z) : A z.swap = ∑ q : I, d q * (s₂ q.2 z.1 * s₁ q.1 z.2) :=
    Finset.sum_congr rfl fun q _ => congrArg (d q * ·) (mul_comm _ _)
  have hL := integral_prod_sum_slabField (μ := μ) c d (fun p => r₁ p.1) (fun p => r₂ p.2)
    (fun q => s₁ q.1) (fun q => s₂ q.2) (fun p q => hI11 p.1 q.1) (fun p q => hI22 p.2 q.2)
  have hT := integral_prod_sum_slabField (μ := μ) c d (fun p => r₁ p.1) (fun p => r₂ p.2)
    (fun q => s₂ q.2) (fun q => s₁ q.1) (fun p q => hI12 p.1 q.2) (fun p q => hI21 p.2 q.1)
  simp_rw [mul_add, integral_add hBA hBT, he]
  rw [show (∫ z, B z * A z ∂μ.prod μ) = _ from hL, show (∫ z, B z * _ ∂μ.prod μ) = _ from hT]
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_centeredPairLp_eq, h11, h12, h21, h22, mul_add, Finset.sum_add_distrib]

private theorem norm_sq_integral_centered_slabField
    (hW : IsCylindricalWiener 𝓕 P W)
    {K₁ K₂ : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K₁ x s y‖ ≤ C₁)
    (hC₂ : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K₂ x s y‖ ≤ C₂)
    (hJoint₁ : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K₁ p.1 z.1 z.2) p.2))
    (hJoint₂ : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K₂ p.1 z.1 z.2) p.2))
    (F G : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ x i, (F x i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K₁ x) i a σ)
    (hG : ∀ x i, (G x i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K₂ x) i a σ)
    {β β' : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ' : StronglyMeasurable β')
    (hβae : β =ᵐ[volume] β') {M : ℝ} (hβ'b : ∀ x, ‖β' x‖ ≤ max M 0)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    let I := Fin (Module.finrank ℝ Y)
    let E := stdOrthonormalBasis ℝ Y
    let c (x : Torus2) (p : I × I) := β' x (E p.1) (E p.2)
    let f (x : Torus2) := ∑ p, c x p • hW.centeredPairLp (F x p.1) (G x p.2)
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
    let Ksq (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
      ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2
    Integrable f → IntegrableOn Ksq (D ×ˢ D) ∧
      ‖∫ x, f x‖ ^ 2 ≤ 2 * ∫ z in D ×ˢ D, Ksq z := by
  classical
  intro I E c f D Ksq hf
  have hPair (u v : Torus2 → Y) : (fun x => β x (u x) (v x)) =ᵐ[volume]
      fun x => β' x (u x) (v x) :=
    hβae.mono fun x hx => congrArg (fun L : Y →L[ℝ] Y →L[ℝ] ℝ => L (u x) (v x)) hx
  let S := ℝ × Torus2
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  let η := (volume : Measure S).restrict D
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.2 (by
    change (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc a σ) ≠ ∞
    rw [show (Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) = Ioc a σ ×ˢ univ by
        ext; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let κ : Measure ι := Measure.count
  let μ := η.prod κ
  let N := S × ι
  let J (K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (x : Torus2) :=
    D.indicator (fun z => K x z.1 z.2)
  let : MeasurableSpace (Y →L[ℝ] Y) := borel _
  let : BorelSpace (Y →L[ℝ] Y) := ⟨rfl⟩
  have hJ₁ : StronglyMeasurable (Function.uncurry (J K₁)) :=
    hJoint₁.stronglyMeasurable
  have hJ₂ : StronglyMeasurable (Function.uncurry (J K₂)) :=
    hJoint₂.stronglyMeasurable
  let C := max C₁ 0 + max C₂ 0
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hJb {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {L : ℝ}
      (hK : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K x s y‖ ≤ L) (hL : L ≤ C)
      (x : Torus2) (z : S) : ‖J K x z‖ ≤ C := by
    change ‖D.indicator (fun z => K x z.1 z.2) z‖ ≤ C
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact (hK x z.1 hz z.2).trans hL
    · simpa only [indicator_of_notMem hz, norm_zero] using hC₀
  have hb₁ := hJb hC₁ ((le_max_left C₁ 0).trans (le_add_of_nonneg_right (le_max_right C₂ 0)))
  have hb₂ := hJb hC₂ ((le_max_left C₂ 0).trans (le_add_of_nonneg_left (le_max_right C₁ 0)))
  let B (x : Torus2) (z : N × N) :=
    β' x (J K₁ x z.1.1 (e z.1.2)) (J K₂ x z.2.1 (e z.2.2))
  have hmE : StronglyMeasurable (e : ι → Y) := (SimpleFunc.ofFinite (e : ι → Y)).stronglyMeasurable
  have hB : StronglyMeasurable (Function.uncurry B) := by
    have hm {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
        (hK : StronglyMeasurable (Function.uncurry (J K)))
        {g : Torus2 × (N × N) → N} (hg : Measurable g) :
        StronglyMeasurable (fun p : Torus2 × (N × N) => J K p.1 (g p).1 (e (g p).2)) :=
      stronglyMeasurable_apply_slabField
        (hK.comp_measurable (measurable_fst.prodMk (measurable_fst.comp hg)))
        (hmE.comp_measurable (measurable_snd.comp hg))
    exact stronglyMeasurable_apply_slabField (stronglyMeasurable_apply_slabField
      (hβ'.comp_measurable measurable_fst) (hm hJ₁ (measurable_fst.comp measurable_snd)))
      (hm hJ₂ (measurable_snd.comp measurable_snd))
  let L := max M 0 * C * C
  have hL₀ : 0 ≤ L := by dsimp [L]; positivity
  have hBb (x : Torus2) (z : N × N) : ‖B x z‖ ≤ L := by
    have hop (J' : Y →L[ℝ] Y) (i : ι) (h : ‖J'‖ ≤ C) : ‖J' (e i)‖ ≤ C := by
      refine (J'.le_opNorm _).trans ?_
      rwa [e.norm_eq_one, mul_one]
    exact (β' x).le_of_opNorm₂_le_of_le (hβ'b x) (hop _ _ (hb₁ x z.1.1)) (hop _ _ (hb₂ x z.2.1))
  let r (K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (x : Torus2) (i : I) (z : S) :=
    (J K x z).adjoint (E i)
  let R (K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (x : Torus2) (i : I) (p : N) :=
    inner ℝ (r K x i p.1) (e p.2)
  have hroff (K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (x : Torus2) (i : I) (z : S)
      (hz : z ∉ D) : r K x i z = 0 := by
    simp only [r, J, indicator_of_notMem hz, map_zero, zero_apply]
  have hrep {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (x : Torus2) (i : I)
      {u : cylindricalIntervalClosure Y}
      (hu : (u : Lp Y 2 (volume : Measure S)) =ᵐ[volume] cylindricalKernelRowOn (K x) i a σ) :
      (u : Lp Y 2 (volume : Measure S)) =ᵐ[volume] r K x i := by
    filter_upwards [hu] with z hz
    change _ = cylindricalKernelRowOn (K x) i a σ z at hz
    rw [hz, cylindricalKernelRowOn]
    change D.indicator (cylindricalKernelRow (K x) i) z = r K x i z
    by_cases hzD : z ∈ D
    · simp only [r, J, indicator_of_mem hzD, cylindricalKernelRow_eq_adjoint, E]
    · rw [indicator_of_notMem hzD, hroff _ _ _ _ hzD]
  have hrm {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
      (hK : StronglyMeasurable (Function.uncurry (J K))) (x : Torus2) (i : I) :
      StronglyMeasurable (r K x i) :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp continuous_id).clm_apply
      continuous_const).comp_stronglyMeasurable
      (hK.comp_measurable (measurable_const.prodMk measurable_id))
  have hrb {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
      (hK : ∀ x z, ‖J K x z‖ ≤ C) (x : Torus2) (i : I) (z : S) : ‖r K x i z‖ ≤ C := by
    refine ((J K x z).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, E.norm_eq_one, mul_one]
    exact hK x z
  have hRm {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
      (hK : StronglyMeasurable (Function.uncurry (J K))) (x : Torus2) (i : I) :
      StronglyMeasurable (R K x i) :=
    ((hrm hK x i).comp_measurable measurable_fst).inner (hmE.comp_measurable measurable_snd)
  have hRb {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
      (hK : ∀ x z, ‖J K x z‖ ≤ C) (x : Torus2) (i : I) (z : N) : ‖R K x i z‖ ≤ C := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.norm_eq_one, mul_one]
    exact hrb hK x i z.1
  have hExpand (J' : Y →L[ℝ] Y) (i : ι) :
      J' (e i) = ∑ j, inner ℝ (J'.adjoint (E j)) (e i) • E j := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (E.sum_repr' (J' (e i))).symm
  have hBexp (x : Torus2) (z : N × N) :
      B x z = ∑ p, c x p * (R K₁ x p.1 z.1 * R K₂ x p.2 z.2) := by
    change β' x (J K₁ x z.1.1 (e z.1.2)) (J K₂ x z.2.1 (e z.2.2)) = _
    rw [hExpand (J K₁ x z.1.1), hExpand (J K₂ x z.2.1)]
    exact bilinear_sum_slabField (β' x) E (fun i => R K₁ x i z.1) (fun j => R K₂ x j z.2)
  have hFr (x : Torus2) (i : I) := hrep x i (u := F x i) (hF x i)
  have hGr (x : Torus2) (i : I) := hrep x i (u := G x i) (hG x i)
  have hCov (x y : Torus2) : inner ℝ (f x) (f y) = ∫ z, B x z * (B y z + B y z.swap) ∂μ.prod μ := by
    have hBs (v : Torus2) : StronglyMeasurable (B v) :=
      hB.comp_measurable (measurable_const.prodMk measurable_id)
    have hrowInner {K K' : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
        (hK : StronglyMeasurable (Function.uncurry (J K)))
        (hK' : StronglyMeasurable (Function.uncurry (J K')))
        (hKb : ∀ x z, ‖J K x z‖ ≤ C) (hK'b : ∀ x z, ‖J K' x z‖ ≤ C)
        (u v : I → cylindricalIntervalClosure Y)
        (hu : ∀ i, (u i : Lp Y 2 (volume : Measure S)) =ᵐ[volume] r K x i)
        (hv : ∀ i, (v i : Lp Y 2 (volume : Measure S)) =ᵐ[volume] r K' y i) (i j : I) :
        inner ℝ (u i) (v j) = ∫ p, R K x i p * R K' y j p ∂μ :=
      inner_slabField_noise_coordinates e hD (hu i) (hv j) (fun z hz => hroff K x i z hz)
        (hrm hK x i) (hrm hK' y j) (hrb hKb x i) (hrb hK'b y j)
    simp only [f, hBexp]
    apply inner_centered_slabField_rows_eq_kernel hW (F x) (G x) (F y) (G y)
      (R K₁ x) (R K₂ x) (R K₁ y) (R K₂ y)
      (hrowInner hJ₁ hJ₁ hb₁ hb₁ _ _ (hFr x) (hFr y))
      (hrowInner hJ₁ hJ₂ hb₁ hb₂ _ _ (hFr x) (hGr y))
      (hrowInner hJ₂ hJ₁ hb₂ hb₁ _ _ (hGr x) (hFr y))
      (hrowInner hJ₂ hJ₂ hb₂ hb₂ _ _ (hGr x) (hGr y))
      (fun i j => integrable_mul_of_uniform_bound_slabField (hRm hJ₁ x i) (hRm hJ₁ y j) hC₀
        (hRb hb₁ x i) (hRb hb₁ y j))
      (fun i j => integrable_mul_of_uniform_bound_slabField (hRm hJ₁ x i) (hRm hJ₂ y j) hC₀
        (hRb hb₁ x i) (hRb hb₂ y j))
      (fun i j => integrable_mul_of_uniform_bound_slabField (hRm hJ₂ x i) (hRm hJ₁ y j) hC₀
        (hRb hb₂ x i) (hRb hb₁ y j))
      (fun i j => integrable_mul_of_uniform_bound_slabField (hRm hJ₂ x i) (hRm hJ₂ y j) hC₀
        (hRb hb₂ x i) (hRb hb₂ y j))
    · simpa only [hBexp] using
        integrable_mul_of_uniform_bound_slabField (μ := μ.prod μ)
          (hBs x) (hBs y) hL₀ (hBb x) (hBb y)
    · simpa only [Function.comp_apply, hBexp] using
        integrable_mul_of_uniform_bound_slabField (μ := μ.prod μ)
        (hBs x) ((hBs y).comp_measurable measurable_swap) hL₀ (hBb x) (fun z => hBb y z.swap)
  have hNorm := norm_sq_integral_le_slabField_kernel (μ := μ) hf hB hL₀ hBb hCov
  let H (z : N × N) := (∫ x, B x z) ^ 2
  have hH : StronglyMeasurable H := (hB.integral_prod_left').pow 2
  have hHb (z : N × N) : ‖H z‖ ≤ (∫ _ : Torus2, L) ^ 2 := by
    change ‖(∫ x, B x z) ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun x => hBb x z)) _
  obtain ⟨hKernel, hKernelEq⟩ := integral_slabField_noise_indices (μ := η) hH hHb
  have hMeasure : η.prod η = (volume : Measure (S × S)).restrict (D ×ˢ D) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hKernelRep : (fun z : S × S => ∑ i, ∑ j, H ((z.1, i), (z.2, j))) =ᵐ[η.prod η]
      fun z => ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2 := by
    rw [hMeasure]
    filter_upwards [ae_restrict_mem (hD.prod hD)] with z hz
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (∫ x, B x ((z.1, i), (z.2, j))) ^ 2 = _
    apply congrArg (· ^ 2)
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_congr_ae (hPair _ _).symm)
    change β' x (J K₁ x z.1 (e i)) (J K₂ x z.2 (e j)) = _
    rw [show J K₁ x z.1 = K₁ x z.1.1 z.1.2 from indicator_of_mem hz.1 _,
      show J K₂ x z.2 = K₂ x z.2.1 z.2.2 from indicator_of_mem hz.2 _]
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, ← hMeasure]
    exact hKernel.congr hKernelRep
  · rw [← hMeasure, ← integral_congr_ae hKernelRep, ← hKernelEq]
    exact hNorm

/-- Internal. The centered spatial pairing of two square-integrable fields represented by
continuous cylindrical rows belongs to the second chaos. Its squared norm is bounded by
twice the integrated squared kernel pairing on the product of the two slabs. -/
theorem IsCylindricalWiener.exists_mem_secondChaos_integral_bilinear_slabField_of_rows
    (hW : IsCylindricalWiener 𝓕 P W) {K₁ K₂ : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a σ C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K₁ x s y‖ ≤ C₁)
    (hC₂ : ∀ x, ∀ s ∈ Ioc a σ, ∀ y, ‖K₂ x s y‖ ≤ C₂)
    (hJoint₁ : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K₁ p.1 z.1 z.2) p.2))
    (hJoint₂ : @Measurable (Torus2 × (ℝ × Torus2)) (Y →L[ℝ] Y) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioc a σ).indicator (fun z => K₂ p.1 z.1 z.2) p.2))
    (F G : Torus2 → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hFc : ∀ j, Continuous fun x => F x j) (hGc : ∀ j, Continuous fun x => G x j)
    (hF : ∀ x i, (F x i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K₁ x) i a σ)
    (hG : ∀ x i, (G x i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K₂ x) i a σ)
    {U₁ U₂ : Torus2 × Ω → Y}
    (hU₁ : MemLp U₁ 2 ((volume : Measure Torus2).prod P))
    (hU₂ : MemLp U₂ 2 ((volume : Measure Torus2).prod P))
    (hRep₁ : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U₁ (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    (hRep₂ : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun ω => U₂ (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (G x))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : AEStronglyMeasurable β) {M : ℝ}
    (hβM : ∀ x, ‖β x‖ ≤ M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    (∀ᵐ ω ∂P, Integrable (fun x => β x (U₁ (x, ω)) (U₂ (x, ω)))) ∧
      Integrable (fun ω => ∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) P ∧
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
          ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2)
        ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ∧
      ∃ Z ∈ hW.secondChaos,
        (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
            ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) =ᵐ[P] (Z : Ω → ℝ) ∧
        ‖Z‖ ^ 2 ≤ 2 * ∫ z in (Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ),
          ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2 := by
  classical
  let I := Fin (Module.finrank ℝ Y)
  let E := stdOrthonormalBasis ℝ Y
  let β₀ := hβ.mk β
  let A := {x | ‖β₀ x‖ ≤ max M 0}
  let β' := A.indicator β₀
  have hβ₀ : StronglyMeasurable β₀ := hβ.stronglyMeasurable_mk
  have hβnorm := (StronglyMeasurable.norm (β := Y →L[ℝ] Y →L[ℝ] ℝ) hβ₀).measurable
  have hA : MeasurableSet A := measurableSet_le hβnorm measurable_const
  have hβ' : StronglyMeasurable β' := hβ₀.indicator hA
  have hβ'b (x : Torus2) : ‖β' x‖ ≤ max M 0 := by
    change ‖A.indicator β₀ x‖ ≤ _
    by_cases hx : x ∈ A
    · rwa [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h0 := norm_zero (E := Y →L[ℝ] Y →L[ℝ] ℝ)
      rw [h0]
      exact le_max_right _ _
  have hβae : β =ᵐ[volume] β' := by
    filter_upwards [hβ.ae_eq_mk] with x hx
    change β x = β₀ x at hx
    have hxA : x ∈ A := by
      change ‖β₀ x‖ ≤ max M 0
      rw [← hx]
      exact (hβM x).trans (le_max_left _ _)
    change β x = A.indicator β₀ x
    rw [indicator_of_mem hxA, hx]
  let c (x : Torus2) (p : I × I) := β' x (E p.1) (E p.2)
  let f (x : Torus2) : Lp ℝ 2 P := ∑ p, c x p • hW.centeredPairLp (F x p.1) (G x p.2)
  have hf : Integrable f := integrable_centered_slabField_rows hW F G hFc hGc hβ' hβ'b
  obtain ⟨hPath, hInt, hEq⟩ := ae_centered_integral_slabField_rows hW F G
    hU₁ hU₂ hRep₁ hRep₂
    hβ' hβ'b hf
  let Z := ∫ x, f x
  have hZ : Z ∈ hW.secondChaos := hW.integral_mem_secondChaos hf (ae_of_all _ fun x =>
    Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hW.centeredPairLp_mem_secondChaos _ _)))
  have hPair (u v : Torus2 → Y) : (fun x => β x (u x) (v x)) =ᵐ[volume]
      fun x => β' x (u x) (v x) :=
    hβae.mono fun x hx => congrArg (fun L : Y →L[ℝ] Y →L[ℝ] ℝ => L (u x) (v x)) hx
  have hX (ω : Ω) : (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) =
      ∫ x, β' x (U₁ (x, ω)) (U₂ (x, ω)) :=
    integral_congr_ae (hPair (fun x => U₁ (x, ω)) (fun x => U₂ (x, ω)))
  obtain ⟨hKernel, hNorm⟩ := norm_sq_integral_centered_slabField
    hW hC₁ hC₂ hJoint₁ hJoint₂ F G hF hG
    hβ' hβae hβ'b e hf
  refine ⟨hPath.mono (fun ω h => h.congr (hPair _ _).symm),
    hInt.congr (ae_of_all _ fun ω => (hX ω).symm), hKernel, Z, hZ, ?_, hNorm⟩
  simpa only [hX] using hEq

/-- Internal (L13194–13205 and L13231–13241, second chaos: the centered spatial bilinear pairing
of two fields is a second-chaos element). Let `U₁, U₂` be versions of the fields of two kernel
families `K₁, K₂` (same noise) and `β : 𝕋² → (Y →L Y →L ℝ)` measurable with `‖β_x‖ ≤ M`. Then
`X(ω) = ∫_x β_x(U₁(x, ω), U₂(x, ω))` is integrable, and `X − E X = Z` a.s. for some `Z` in
`hW.secondChaos` with `‖Z‖² ≤ 2 ∫∫_{((a,σ] × 𝕋²)²} Σ_{i,j} (∫_x β_x(K₁_x(z₁) e_i, K₂_x(z₂) e_j))²`
(the kernel integrand is integrable). Route: at each `x`, `β_x(U₁, U₂) − E = Σ_{a,b} β_x(e_a, e_b)
centeredPairLp(f_a(x), g_b(x))` a.s., with `f, g` the rows of `K₁, K₂` (continuous in `x`, first
lemma; `continuous_centeredPairLp_of_continuous`); integrate in `x` in `L²(P)`
(the real-valued `integrable_and_ae_integral_eq_integral_Lp_two_of_joint`, with `mk` versions of
`U₁, U₂`), membership by `IsCylindricalWiener.integral_mem_secondChaos` and
`centeredPairLp_mem_secondChaos`; no double Wiener–Itô integral is needed. The norm, by the
scalar double-integral route (no `Y`-valued ω-Fubini): `integral_inner` twice, then
`IsCylindricalWiener.integral_centeredPair_mul_centeredPair_cylindricalIntegration` (via
`inner_centeredPairLp_eq`) gives `‖𝒦‖² + ⟨𝒦, 𝒦ᵀ⟩` after a four-fold scalar Fubini
(`integral_integral_swap`) over `(x, x', z₁, z₂)`, and Cauchy–Schwarz bounds
`⟨𝒦, 𝒦ᵀ⟩ ≤ ‖𝒦‖‖𝒦ᵀ‖ = ‖𝒦‖²`. Parseval in `e`. -/
theorem IsCylindricalWiener.exists_mem_secondChaos_integral_bilinear_slabField
    (hW : IsCylindricalWiener 𝓕 P W) {K₁ K₂ : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth₁ : ∀ x, KernelSmoothOnTailsFrom (K₁ x) a σ)
    (hSmooth₂ : ∀ x, KernelSmoothOnTailsFrom (K₂ x) a σ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K₁ x s y‖ ≤ C₁)
    (hC₂ : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K₂ x s y‖ ≤ C₂)
    (hcont₁ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K₁ x s y)
    (hcont₂ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K₂ x s y)
    {U₁ U₂ : Torus2 × Ω → Y}
    (hU₁ : AEStronglyMeasurable U₁ ((volume : Measure Torus2).prod P))
    (hU₂ : AEStronglyMeasurable U₂ ((volume : Measure Torus2).prod P))
    (hlim₁ : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K₁ x) r σ) (𝓝[>] a) (𝓝 (U₁ (x, ω))))
    (hlim₂ : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K₂ x) r σ) (𝓝[>] a) (𝓝 (U₂ (x, ω))))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : AEStronglyMeasurable β) {M : ℝ}
    (hβM : ∀ x, ‖β x‖ ≤ M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y) :
    (∀ᵐ ω ∂P, Integrable (fun x => β x (U₁ (x, ω)) (U₂ (x, ω)))) ∧
      Integrable (fun ω => ∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) P ∧
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
          ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2)
        ((Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ))) ∧
      ∃ Z ∈ hW.secondChaos,
        (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
            ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) =ᵐ[P] (Z : Ω → ℝ) ∧
        ‖Z‖ ^ 2 ≤ 2 * ∫ z in (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ)),
          ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2 := by
  classical
  let I := Fin (Module.finrank ℝ Y)
  let E := stdOrthonormalBasis ℝ Y
  let hF (x : Torus2) (i : I) := memLp_cylindricalKernelRowOn_of_norm_le (hSmooth₁ x) (hC₁ x) i
  let hG (x : Torus2) (i : I) := memLp_cylindricalKernelRowOn_of_norm_le (hSmooth₂ x) (hC₂ x) i
  let F (x : Torus2) (i : I) := cylindricalKernelInputFrom ha haσ (hSmooth₁ x) (hF x i)
  let G (x : Torus2) (i : I) := cylindricalKernelInputFrom ha haσ (hSmooth₂ x) (hG x i)
  have hFc (i : I) : Continuous fun x => F x i :=
    continuous_cylindricalKernelInputFrom_slabField ha haσ hSmooth₁ hC₁ hcont₁ i (hF · i)
  have hGc (i : I) : Continuous fun x => G x i :=
    continuous_cylindricalKernelInputFrom_slabField ha haσ hSmooth₂ hC₂ hcont₂ i (hG · i)
  exact hW.exists_mem_secondChaos_integral_bilinear_slabField_of_rows
    hC₁ hC₂ (measurable_indicator_slabFieldKernel hSmooth₁ hcont₁)
    (measurable_indicator_slabFieldKernel hSmooth₂ hcont₂) F G hFc hGc
    (fun x i => (hF x i).coeFn_toLp) (fun x i => (hG x i).coeFn_toLp)
    (hW.memLp_slabField ha haσ hSmooth₁ hC₁ hU₁ hlim₁)
    (hW.memLp_slabField ha haσ hSmooth₂ hC₂ hU₂ hlim₂)
    (ae_of_all _ fun x =>
      hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth₁ x) (hF x) (hlim₁ x))
    (ae_of_all _ fun x =>
      hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haσ (hSmooth₂ x) (hG x) (hlim₂ x))
    hβ hβM e

/-- Internal (L13202–13205 and L13238–13241, "by Gaussian hypercontractivity", second chaos). In
the setting of the previous lemma, for `p ≥ 1` the centered pairing `X − E X` is in `L^p(P)` and
`‖X − E X‖_{L^p} ≤ 24 p (2 ∫∫ Σ_{i,j} (∫_x β_x(K₁ e_i, K₂ e_j))²)^{1/2}`. Route: the previous
lemma, `eLpNorm_congr_ae` and `IsCylindricalWiener.eLpNorm_le_of_mem_secondChaos`. -/
theorem IsCylindricalWiener.eLpNorm_sub_integral_bilinear_slabField_le
    (hW : IsCylindricalWiener 𝓕 P W) {K₁ K₂ : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ}
    {σ : ℝ≥0} (ha : 0 ≤ a) (haσ : a < (σ : ℝ))
    (hSmooth₁ : ∀ x, KernelSmoothOnTailsFrom (K₁ x) a σ)
    (hSmooth₂ : ∀ x, KernelSmoothOnTailsFrom (K₂ x) a σ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K₁ x s y‖ ≤ C₁)
    (hC₂ : ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K₂ x s y‖ ≤ C₂)
    (hcont₁ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K₁ x s y)
    (hcont₂ : ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K₂ x s y)
    {U₁ U₂ : Torus2 × Ω → Y}
    (hU₁ : AEStronglyMeasurable U₁ ((volume : Measure Torus2).prod P))
    (hU₂ : AEStronglyMeasurable U₂ ((volume : Measure Torus2).prod P))
    (hlim₁ : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K₁ x) r σ) (𝓝[>] a) (𝓝 (U₁ (x, ω))))
    (hlim₂ : ∀ x, ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω) (K₂ x) r σ) (𝓝[>] a) (𝓝 (U₂ (x, ω))))
    {β : Torus2 → Y →L[ℝ] Y →L[ℝ] ℝ} (hβ : AEStronglyMeasurable β) {M : ℝ}
    (hβM : ∀ x, ‖β x‖ ≤ M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Y)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
        ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => (∫ x, β x (U₁ (x, ω)) (U₂ (x, ω))) -
          ∫ ω', (∫ x, β x (U₁ (x, ω')) (U₂ (x, ω'))) ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Real.sqrt (2 *
          ∫ z in (Prod.fst ⁻¹' Ioc a (σ : ℝ)) ×ˢ (Prod.fst ⁻¹' Ioc a (σ : ℝ)),
            ∑ i, ∑ j, (∫ x, β x (K₁ x z.1.1 z.1.2 (e i)) (K₂ x z.2.1 z.2.2 (e j))) ^ 2)) := by
  obtain ⟨_, _, _, Z, hZ, hEq, hZsq⟩ :=
    hW.exists_mem_secondChaos_integral_bilinear_slabField ha haσ hSmooth₁ hSmooth₂
      hC₁ hC₂ hcont₁ hcont₂ hU₁ hU₂ hlim₁ hlim₂ hβ hβM e
  have hNorm := (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hZsq)
      (by positivity : 0 ≤ 24 * p)))
  rw [← eLpNorm_congr_ae hEq] at hNorm
  exact ⟨memLp_iff.2 (hNorm.trans_lt ENNReal.ofReal_lt_top), hNorm⟩

end SlabFieldSecondChaos

end YangMillsGlobal
