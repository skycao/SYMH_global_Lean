/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalLollipopSpatialGradient

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.FluctuationGradientBounds
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Source-space spatial increments of the covariant lollipop kernel -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem integral_sq_directional_sum_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : Fin 2 → ℝ) (K : Fin 2 → Torus2 → E)
    {A : ℝ} (hK : ∀ j, Continuous (K j)) (hA : ∀ j, (∫ y, ‖K j y‖ ^ 2) ≤ A) :
    (∫ y, ‖∑ j, δ j • K j y‖ ^ 2) ≤ 2 * A * (δ 0 ^ 2 + δ 1 ^ 2) := by
  let D (y : Torus2) := ∑ j, δ j • K j y
  let R := δ 0 ^ 2 + δ 1 ^ 2
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hFin (y : Torus2) : ‖D y‖ ^ 2 ≤ R * (‖K 0 y‖ ^ 2 + ‖K 1 y‖ ^ 2) := by
    have h := norm_sum_le Finset.univ (fun j : Fin 2 => δ j • K j y)
    simp only [Fin.sum_univ_two, norm_smul, Real.norm_eq_abs] at h
    have hNorm : ‖D y‖ ≤ |δ 0| * ‖K 0 y‖ + |δ 1| * ‖K 1 y‖ := by
      simpa only [D, Fin.sum_univ_two] using h
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
    dsimp only [R]
    have hCS := sq_nonneg (|δ 0| * ‖K 1 y‖ - |δ 1| * ‖K 0 y‖)
    rw [← sq_abs (δ 0), ← sq_abs (δ 1)]
    nlinarith only [hCS]
  have hD : Continuous D := continuous_finsetSum _ fun j _ => (hK j).const_smul (δ j)
  have hKi (j : Fin 2) : Integrable (fun y => ‖K j y‖ ^ 2) :=
    ((hK j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDi : Integrable (fun y => ‖D y‖ ^ 2) :=
    (hD.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ y, ‖D y‖ ^ 2) ≤ 2 * A * R
  refine (integral_mono hDi (((hKi 0).add (hKi 1)).const_mul R) hFin).trans ?_
  rw [integral_const_mul]
  change R * (∫ y, ‖K 0 y‖ ^ 2 + ‖K 1 y‖ ^ 2) ≤ _
  rw [integral_add (hKi 0) (hKi 1)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hA 0) (hA 1)) hR).trans_eq (by ring)

/-- A directional ray bound gives a squared source-position bound after
Jensen's inequality on the unit ray and exchange of integrals. -/
theorem integral_norm_sq_le_of_directional_ray_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : Fin 2 → ℝ) {K : Fin 2 → ℝ × Torus2 → E →L[ℝ] E}
    {N : Torus2 → E →L[ℝ] E} {A : ℝ}
    (hK : ∀ j, Continuous (K j)) (hN : Continuous N)
    (hKS : ∀ (r : ℝ) (j : Fin 2), (∫ y, ‖K j (r, y)‖ ^ 2) ≤ A)
    (hRay : ∀ (y : Torus2) (v : E),
      ‖N y v‖ ≤ ∫ r in (0 : ℝ)..1, ‖(∑ j, δ j • K j (r, y)) v‖) :
    (∫ y, ‖N y‖ ^ 2) ≤ 2 * A * (δ 0 ^ 2 + δ 1 ^ 2) := by
  let D (p : ℝ × Torus2) := ∑ j : Fin 2, δ j • K j p
  let μ : Measure Torus2 := volume
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let R := δ 0 ^ 2 + δ 1 ^ 2
  have hD : Continuous D := continuous_finsetSum _ fun j _ => (hK j).const_smul (δ j)
  have hProb : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hDInt (y : Torus2) : Integrable (fun r => ‖D (r, y)‖) ν :=
    ((hD.comp (continuous_id.prodMk (continuous_const (y := y)))).norm.continuousOn
      |>.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDIntSq (y : Torus2) : Integrable (fun r => ‖D (r, y)‖ ^ 2) ν :=
    (((hD.comp (continuous_id.prodMk (continuous_const (y := y)))).norm.pow 2).continuousOn
      |>.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hOp (y : Torus2) : ‖N y‖ ≤ ∫ r, ‖D (r, y)‖ ∂ν := by
    apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
    intro v
    have hRay' := hRay y v
    rw [intervalIntegral.integral_of_le zero_le_one] at hRay'
    refine hRay'.trans ?_
    rw [← integral_mul_const]
    have hInt : Integrable (fun r => ‖(D (r, y)) v‖) ν :=
      ((((hD.comp (continuous_id.prodMk (continuous_const (y := y)))).clm_apply
        (continuous_const (y := v))).norm.continuousOn).integrableOn_compact
          (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact integral_mono (by simpa only [D, sum_apply, smul_apply] using hInt)
      ((hDInt y).mul_const _) (fun r => by
        simpa only [D, sum_apply, smul_apply] using (D (r, y)).le_opNorm v)
  have hJensen (y : Torus2) : ‖N y‖ ^ 2 ≤ ∫ r, ‖D (r, y)‖ ^ 2 ∂ν := by
    let _ : IsProbabilityMeasure ν := hProb
    refine (pow_le_pow_left₀ (norm_nonneg _) (hOp y) 2).trans ?_
    exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      ((continuous_id.pow 2).continuousOn) isClosed_Ici
      (Eventually.of_forall fun _ => norm_nonneg _) (hDInt y) (hDIntSq y)
  have hProd : Integrable (fun p : ℝ × Torus2 => ‖D p‖ ^ 2) (ν.prod μ) := by
    rw [show ν.prod μ = (volume : Measure (ℝ × Torus2)).restrict (Ioc 0 1 ×ˢ univ) by
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]]
    exact ((hD.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ))
      |>.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hBound (r : ℝ) : (∫ y, ‖D (r, y)‖ ^ 2 ∂μ) ≤ 2 * A * R :=
    integral_sq_directional_sum_le δ (fun j y => K j (r, y))
      (fun j => (hK j).comp (continuous_const.prodMk continuous_id)) (hKS r)
  calc
    _ ≤ ∫ y, ∫ r, ‖D (r, y)‖ ^ 2 ∂ν ∂μ :=
      integral_mono ((hN.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        hProd.integral_prod_right hJensen
    _ = ∫ r, ∫ y, ‖D (r, y)‖ ^ 2 ∂μ ∂ν := (integral_integral_swap hProd).symm
    _ ≤ ∫ _r, (2 * A * R) ∂ν := integral_mono hProd.integral_prod_left (integrable_const _) hBound
    _ = _ := by
      let _ : IsProbabilityMeasure ν := hProb
      rw [integral_const, probReal_univ, one_smul]

/-- The squared operator increment of the actual kernel after fixed-time
parallel transport, integrated in the source position. The full lag range
and the closed upper terminal time are inherited from the gradient bound. -/
theorem eventually_exists_integral_norm_sq_lollipop_spatialIncrement_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 U) B),
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ U), t - s ≤ 2 →
        ∀ x δ : Fin 2 → ℝ,
        let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
            (Icc t t ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
              (fun _ hz => ⟨(hs.trans hst).trans_le hz.1, hz.2.trans ht⟩) Subset.rfl)
        let P := transportAlongRay (oneFormAct S.bracket)
          (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice x 0 δ 1
        (∫ y, ‖q s y t (torusProj (x + δ)) - P.comp (q s y t (torusProj x))‖ ^ 2) ≤
          C * M.toReal * (t - s)⁻¹ ^ 2 * (δ 0 ^ 2 + δ 1 ^ 2) := by
  filter_upwards [eventually_exists_integral_norm_sq_lollipop_terminalGradient_le S] with C₀ h
  obtain ⟨hC₀, C, hC, hS⟩ := h
  refine ⟨hC₀, 2 * C, by positivity, ?_⟩
  intro U B hB q hq M hM s t hs hst ht hLag x δ hSlice P
  let K (j : Fin 2) (p : ℝ × Torus2) :=
    curvatureTerminalGradientKernel S B q j s p.2 t (torusProj (x + p.1 • δ))
  let N (y : Torus2) := q s y t (torusProj (x + δ)) - P.comp (q s y t (torusProj x))
  have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB.1 (show t ∈ Ioc 0 U from ⟨hs.trans hst, ht⟩)).continuous
  let s₀ : Ioo (0 : ℝ) t := ⟨s, hs, hst⟩
  have hParam : Continuous (fun p : ℝ × Torus2 => (s₀, p.2, torusProj (x + p.1 • δ))) :=
    continuous_const.prodMk (continuous_snd.prodMk (torusProj_isOpenQuotientMap.continuous.comp
      (continuous_const.add (continuous_fst.smul continuous_const))))
  have hK (j : Fin 2) : Continuous (K j) :=
    (fluctuation_continuous_terminalGradient S ht hBt hq j).comp hParam
  have hKernel (z : Torus2) : Continuous (fun y => q s y t z) :=
    (continuous_fundamentalSol_terminal_slice (show IsFundamentalSolOn _ _ _ from hq) ht).comp
      ((continuous_const (y := s₀)).prodMk (continuous_id.prodMk (continuous_const (y := z))))
  have hN : Continuous N := (hKernel _).sub (continuous_const.clm_comp (hKernel _))
  exact (integral_norm_sq_le_of_directional_ray_bound δ hK hN
    (fun r j => hS hB hq hM hs hst ht hLag j (torusProj (x + r • δ)))
    (fun y v => by
      simpa only [N, sub_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply, K] using
        norm_lollipop_terminalColumn_sub_transportAlongRay_le S hB hq hs hst ht y x δ v)).trans_eq
    (by ring)

private theorem norm_sq_cylindricalRow_le_of_source_slices {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t : ℝ}
    {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc (0 : ℝ) t))
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, Integrable fun y => ‖K s y‖ ^ 2)
    (hBound : ∀ s ∈ Ioc (0 : ℝ) t, (∫ y, ‖K s y‖ ^ 2) ≤ g s) :
    ‖F‖ ^ 2 ≤ ∫ s in Ioc (0 : ℝ) t, g s := by
  let f : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F
  let R (z : ℝ × Torus2) := ‖cylindricalKernelRowOn K j 0 t z‖ ^ 2
  have hEq : (fun z => ‖f z‖ ^ 2) =ᵐ[volume] R :=
    hF.mono fun z hz => congrArg (fun y : Y => ‖y‖ ^ 2) hz
  have hI : Integrable R ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← Measure.volume_eq_prod]
    exact (Lp.memLp f).norm.integrable_sq.congr hEq
  have hNorm : ‖F‖ ^ 2 = ∫ z, R z := by
    change ‖f‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa only [real_inner_self_eq_norm_sq] using integral_congr_ae hEq
  rw [hNorm, Measure.volume_eq_prod, integral_prod _ hI, ← integral_indicator measurableSet_Ioc]
  apply integral_mono_ae hI.integral_prod_left (hg.integrable_indicator measurableSet_Ioc)
  filter_upwards [hI.prod_right_ae] with s hsI
  by_cases hs : s ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem hs]
    refine (integral_mono hsI (hK s hs) fun y => ?_).trans (hBound s hs)
    have hrow : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
      rw [cylindricalKernelRow_eq_adjoint]
      refine ((K s y).adjoint.le_opNorm _).trans_eq ?_
      rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
    change R (s, y) ≤ _
    dsimp only [R, cylindricalKernelRowOn]
    rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs)]
    exact pow_le_pow_left₀ (norm_nonneg _) hrow 2
  · have hz (y : Torus2) : R (s, y) = 0 := by
      dsimp only [R, cylindricalKernelRowOn]
      rw [indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs), norm_zero]
      norm_num
    rw [indicator_of_notMem hs]
    simp only [hz, integral_zero, le_rfl]

private theorem integral_inv_sq_sourceGap_Ioc_le {a t : ℝ} (ht : 0 ≤ t) (hta : t < a) :
    (∫ u in Ioc (0 : ℝ) t, (a - u)⁻¹ ^ 2) ≤ (a - t)⁻¹ := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun d : ℝ => d⁻¹ ^ 2), sub_zero]
  have hZero : (0 : ℝ) ∉ uIcc (a - t) a := by
    rw [uIcc_of_le (sub_le_self a ht)]
    exact fun h => (not_le_of_gt (sub_pos.mpr hta)) h.1
  have hPow (d : ℝ) : d⁻¹ ^ 2 = d ^ (-2 : ℤ) := by
    rw [zpow_neg, inv_pow]
    rfl
  simp_rw [hPow]
  rw [integral_zpow (Or.inr ⟨by decide, hZero⟩)]
  norm_num [zpow_neg, zpow_natCast]
  linarith only [inv_nonneg.mpr (ht.trans hta.le)]

private noncomputable def transportedRows {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (P : Y →L[ℝ] Y) (G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (j : Fin (Module.finrank ℝ Y)) : cylindricalIntervalClosure Y :=
  let _ : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  cylindricalVectorTest G (innerSL ℝ (P.adjoint (stdOrthonormalBasis ℝ Y j)))

private theorem ae_sub_transportedRows {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y}
    {K J : ℝ → Torus2 → Y →L[ℝ] Y} {t : ℝ}
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hG : ∀ j, (G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j 0 t) (P : Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) :
    (↑(F j - transportedRows P G j) : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun u y => K u y - P.comp (J u y)) j 0 t := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  rw [Submodule.coe_sub]
  let e := stdOrthonormalBasis ℝ Y
  have hT := ae_cylindricalVectorTest_eq_adjoint J 0 t G (P.adjoint (e j)) hG
  change (transportedRows P G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] _ at hT
  filter_upwards [Lp.coeFn_sub (F j : Lp Y 2 _) (transportedRows P G j : Lp Y 2 _),
    hF j, hT] with z hz hf hg
  rw [hz]
  change (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) z -
    (transportedRows P G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = _
  rw [hf, hg]
  by_cases hz₀ : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · simp only [cylindricalKernelRowOn, indicator_of_mem hz₀, cylindricalKernelRow_eq_adjoint,
      map_sub, sub_apply, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, e]
  · simp only [cylindricalKernelRowOn, indicator_of_notMem hz₀, sub_zero]

private theorem ae_cylindricalVectorIntegral_transportedRows {Y Ω : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (L : Y →L[ℝ] Y)
    (G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    hW.cylindricalVectorIntegral (transportedRows L G) =ᵐ[P]
      fun ω => L (hW.cylindricalVectorIntegral G ω) := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let e := stdOrthonormalBasis ℝ Y
  have hTest (j : Fin (Module.finrank ℝ Y)) :=
    hW.ae_apply_cylindricalVectorIntegral G (innerSL ℝ (L.adjoint (e j)))
  filter_upwards [ae_all_iff.2 hTest] with ω hω
  apply e.repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  change inner ℝ (stdOrthonormalBasis ℝ Y j)
    (hW.cylindricalVectorIntegral (transportedRows L G) ω) = _
  rw [hW.inner_basis_cylindricalVectorIntegral]
  change hW.cylindricalIntegration (cylindricalVectorTest G (innerSL ℝ (L.adjoint (e j)))) ω = _
  rw [← hω j]
  exact ContinuousLinearMap.adjoint_inner_left L (hW.cylindricalVectorIntegral G ω) (e j)

/-- A squared source-slice increment bounded by the inverse lag squared
gives a transported Gaussian moment over the common noise window. -/
theorem IsCylindricalWiener.eLpNorm_sub_transportedVectorIntegral_le_of_slices {Y Ω : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (L : Y →L[ℝ] Y)
    {t a A p : ℝ} (ht : 0 ≤ t) (hta : t < a) (hA : 0 ≤ A) (hp : 2 ≤ p)
    {K J : ℝ → Torus2 → Y →L[ℝ] Y}
    {F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y}
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hG : ∀ j, (G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j 0 t)
    (hKi : ∀ u ∈ Ioc (0 : ℝ) t, Integrable (fun y => ‖K u y - L.comp (J u y)‖ ^ 2))
    (hKbound : ∀ u ∈ Ioc (0 : ℝ) t,
      (∫ y, ‖K u y - L.comp (J u y)‖ ^ 2) ≤ A * (a - u)⁻¹ ^ 2) :
    eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - L (hW.cylindricalVectorIntegral G ω))
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.sqrt ((p + 2) * ((Module.finrank ℝ Y : ℝ) * (A * (a - t)⁻¹)))) := by
  have hTime : IntegrableOn (fun u => A * (a - u)⁻¹ ^ 2) (Ioc (0 : ℝ) t) := by
    have hc : ContinuousOn (fun u => (a - u)⁻¹) (Icc (0 : ℝ) t) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀
        (fun u hu => (sub_pos.mpr (hu.2.trans_lt hta)).ne')
    exact (((hc.pow 2).const_mul A).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hRow (j : Fin (Module.finrank ℝ Y)) : ‖F j - transportedRows L G j‖ ^ 2 ≤ A * (a - t)⁻¹ := by
    have hFG := ae_sub_transportedRows hF hG L j
    refine (norm_sq_cylindricalRow_le_of_source_slices hFG hTime hKi hKbound).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_sourceGap_Ioc_le ht hta) hA
  have hRows : (∑ j, ‖F j - transportedRows L G j‖ ^ 2) ≤
      (Module.finrank ℝ Y : ℝ) * (A * (a - t)⁻¹) := by
    refine (Finset.sum_le_sum fun j _ => hRow j).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAE := (ae_cylindricalVectorIntegral_transportedRows hW L G).symm
  have hDiff := (EventuallyEq.rfl : hW.cylindricalVectorIntegral F =ᵐ[P] _).sub hAE
  refine (eLpNorm_congr_ae hDiff).le.trans ?_
  refine (hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F
    (transportedRows L G) hp).trans ?_
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hRows (by positivity)))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The transported spatial increment of the actual lollipop rows has
Gaussian moments with one inverse smoothing scale under the square root. -/
theorem eventually_exists_eLpNorm_lollipop_spatialIncrement_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 U) B),
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a : ℝ} (ht : 0 ≤ t) (hta : t < a) (ha : a ≤ U), a ≤ 2 →
        ∀ x δ : Fin 2 → ℝ,
        let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
            (Icc a a ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
              (fun _ hz => ⟨(ht.trans_lt hta).trans_le hz.1, hz.2.trans ha⟩) Subset.rfl)
        let L := transportAlongRay (oneFormAct S.bracket)
          (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice x 0 δ 1
        let d := Module.finrank ℝ (OneFormVal 𝔤)
        ∀ (F G : Fin d → cylindricalIntervalClosure (OneFormVal 𝔤)),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a (torusProj (x + δ))) j 0 t) →
        (∀ j, (G j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a (torusProj x)) j 0 t) →
        ∀ (hW : IsCylindricalWiener 𝓕 P W) {p : ℝ}, 2 ≤ p →
          eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - L (hW.cylindricalVectorIntegral G ω))
              (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt ((p + 2) * ((d : ℝ) *
              (C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2) * (a - t)⁻¹)))) := by
  filter_upwards [eventually_exists_integral_norm_sq_lollipop_spatialIncrement_le S] with C₀ h
  obtain ⟨hC₀, C, hC, hSpatial⟩ := h
  refine ⟨hC₀, C, hC, ?_⟩
  intro U B hB q hq M hM t a ht hta ha ha₂ x δ hSlice L d F G hF hG hW p hp
  let A := C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let K (u : ℝ) (y : Torus2) := q u y a (torusProj (x + δ)) - L.comp (q u y a (torusProj x))
  have hKbound (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : (∫ y, ‖K u y‖ ^ 2) ≤ A * (a - u)⁻¹ ^ 2 := by
    have hLag : a - u ≤ 2 := (sub_le_self _ hu.1.le).trans ha₂
    refine (hSpatial hB hq hM hu.1 (hu.2.trans_lt hta) ha hLag x δ).trans_eq ?_
    dsimp only [A]
    ring
  have hKi (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : Integrable (fun y => ‖K u y‖ ^ 2) := by
    let u₀ : Ioo (0 : ℝ) a := ⟨u, hu.1, hu.2.trans_lt hta⟩
    have hq₀ := continuous_fundamentalSol_terminal_slice (show IsFundamentalSolOn _ _ _ from hq) ha
    have hq₁ (z : Torus2) : Continuous (fun y => q u y a z) :=
      hq₀.comp ((continuous_const (y := u₀)).prodMk
        (continuous_id.prodMk (continuous_const (y := z))))
    have hCont : Continuous (K u) := (hq₁ _).sub (continuous_const.clm_comp (hq₁ _))
    exact (hCont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact hW.eLpNorm_sub_transportedVectorIntegral_le_of_slices L ht hta hA hp hF hG hKi hKbound

/-- The gauge-invariant scalar norm of the actual lollipop field inherits
the same spatial moment estimate as the increment after parallel transport. -/
theorem eventually_exists_eLpNorm_sub_lollipop_norm_spatial_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a : ℝ}, 0 ≤ t → t < a → a ≤ U → a ≤ 2 →
        ∀ x δ : Fin 2 → ℝ,
        let d := Module.finrank ℝ (OneFormVal 𝔤)
        ∀ (F G : Fin d → cylindricalIntervalClosure (OneFormVal 𝔤)),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a (torusProj (x + δ))) j 0 t) →
        (∀ j, (G j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a (torusProj x)) j 0 t) →
        ∀ (hW : IsCylindricalWiener 𝓕 P W) {p : ℝ}, 2 ≤ p →
          eLpNorm (fun ω => ‖hW.cylindricalVectorIntegral F ω‖ - ‖hW.cylindricalVectorIntegral G ω‖)
              (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt ((p + 2) * ((d : ℝ) *
              (C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2) * (a - t)⁻¹)))) := by
  filter_upwards [eventually_exists_eLpNorm_lollipop_spatialIncrement_le
    (P := P) (𝓕 := 𝓕) (W := W) S] with C₀ h
  obtain ⟨hC₀, C, hC, hSpatial⟩ := h
  refine ⟨hC₀, C, hC, ?_⟩
  intro U B hB q hq M hM t a ht hta ha ha₂ x δ d F G hF hG hW p hp
  let X := hW.cylindricalVectorIntegral F
  let Y := hW.cylindricalVectorIntegral G
  let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a a ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
        (fun _ hz => ⟨(ht.trans_lt hta).trans_le hz.1, hz.2.trans ha⟩) Subset.rfl)
  let L := transportAlongRay (oneFormAct S.bracket)
    (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice x 0 δ 1
  have hIso (v : OneFormVal 𝔤) : ‖L v‖ = ‖v‖ :=
    norm_transportAlongRay_apply (oneFormAct S.bracket)
      (Proofs.oneFormAct_skew S.bracket S.inner_bracket_left) hSlice x δ
      (show (0 : ℝ) ∈ Icc 0 (a - a) by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) v
  have hMbl : AEStronglyMeasurable (fun ω => ‖X ω‖ - ‖Y ω‖) P :=
    ((hW.stronglyMeasurable_cylindricalVectorIntegral F).norm.sub
      (hW.stronglyMeasurable_cylindricalVectorIntegral G).norm).aestronglyMeasurable
  refine (eLpNorm_mono (g := fun ω => X ω - L (Y ω)) hMbl (fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← hIso (Y ω)]
    exact abs_norm_sub_norm_le _ _
  · exact hSpatial hB hq hM ht hta ha ha₂ x δ F G hF hG hW hp

end YangMillsGlobal

end
