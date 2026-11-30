/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeLastContraction
public import YangMillsGlobal.Stochastic.CutoffParaMeanDefect

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.WickBandSum

/-! # Covariance rows of the last derivative contraction -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Point" => (ℝ × Torus2)
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "ι" => Fin (Module.finrank ℝ Y)

/-- Internal. The mapped covariance tensor has a finite expansion with an integrable
coefficient at each pair of basis indices. -/
theorem cutoffLast_cylindricalTensor_eq_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (A : Y →L[ℝ] Y)
    (F G : ι → cylindricalIntervalClosure Y) :
    let e := stdOrthonormalBasis ℝ Y
    let U := fun η => A (hW.cylindricalVectorIntegral F η) ⊗ₜ[ℝ] hW.cylindricalVectorIntegral G η
    Integrable U P ∧
      (∫ η, U η ∂P) = ∑ a, ∑ b, inner ℝ (F a) (G b) • (A (e a) ⊗ₜ[ℝ] e b) := by
  intro e U
  let X (a b : ι) (η : Ω) :=
    (hW.cylindricalIntegration (F a) η * hW.cylindricalIntegration (G b) η) •
      (A (e a) ⊗ₜ[ℝ] e b)
  have hX (a b : ι) : Integrable (X a b) P :=
    ((Lp.memLp (hW.cylindricalIntegration (F a))).integrable_mul
      (Lp.memLp (hW.cylindricalIntegration (G b)))).smul_const _
  have hU (η : Ω) : U η = ∑ a, ∑ b, X a b η := by
    simp only [U, IsCylindricalWiener.cylindricalVectorIntegral, map_sum, map_smul,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, Finset.smul_sum, smul_smul, X, e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  refine ⟨(integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hX a b).congr
    (ae_of_all _ fun η => (hU η).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hU), integral_finsetSum _
    (fun a _ => integrable_finsetSum _ fun b _ => hX a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hX a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [X, integral_smul_const, hW.integral_mul_cylindricalIntegration]

private theorem last_commonLag_scales {K L N s r t : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hr : r < t) (hKt : 1 / 16 ≤ K ^ 2 * (t - r))
    (hNr : 1 / 16 ≤ N ^ 2 * (r - s)) (hLt : L ^ 2 * (t - s) ≤ 16) :
    L ≤ 16 * K ∧ L ≤ 16 * N := by
  have hrs : 0 < r - s := pos_of_mul_pos_left (by linarith) (sq_nonneg N)
  have hts : 0 < t - s := by linarith
  have hCmp (X : ℝ) (hX : 0 < X) (hx : 1 / 16 ≤ X ^ 2 * (t - s)) :
      L ≤ 16 * X := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ hts).1
    calc
      L ^ 2 * (t - s) ≤ 16 := hLt
      _ = 256 * (1 / 16 : ℝ) := by norm_num
      _ ≤ 256 * (X ^ 2 * (t - s)) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = (16 * X) ^ 2 * (t - s) := by ring
  exact ⟨hCmp K hK (hKt.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K))),
    hCmp N hN (hNr.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg N)))⟩

/-- Internal. The genuine inside covariance at a source point is supported on comparable
outer scales. This uses the shared noise variable rather than bounds on the two sample paths. -/
theorem eventually_cutoffLastInsideSource_covariance (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (ω : Ω) (t : ℝ), t ∈ Ioc 0 I.T →
          ∀ (x : Torus2) (z : Point), z.1 ∈ Ioo 0 t →
            let e := stdOrthonormalBasis ℝ Y
            let A := (dyadicKernel (yKernel I.q I.p) χ (d i) t x z.1 z.2).comp
              ((Q ((I.D ϰ ω m).ansatz.linear p z.1 z.2)).toContinuousLinearMap)
            let F := cutoffLastInsideSource I ϰ Q k l m i j p q ω t x z
            Integrable F I.P ∧
              (∫ η, F η ∂I.P) = ∑ a, ∑ b,
                (∫ v : Point, inner ℝ
                  ((cutoffDerivativeSourceKernel I m q (some k) z v).adjoint (e a))
                  ((cutoffDerivativeSourceKernel I m j (some l) (t, x) v).adjoint (e b))) •
                (A (e a) ⊗ₜ[ℝ] e b) ∧
              (¬ (d j ≤ 16 * d i ∧ d j ≤ 16 * d q) → (∫ η, F η ∂I.P) = 0) := by
  filter_upwards [eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hOp
  obtain ⟨_, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q ω t ht x z hz e A H
  let : IsProbabilityMeasure I.P := hI.1
  let : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstance
  have hz' : z.1 ∈ Ioc 0 I.T := ⟨hz.1, hz.2.le.trans ht.2⟩
  obtain ⟨F, hF, heF⟩ := exists_ae_cutoffDerivative_sourceRows I hχ hT₀ hκ hκ₁ hI m q
    (some k) z hz'
  obtain ⟨G, hG, heG⟩ := exists_ae_cutoffDerivative_sourceRows I hχ hT₀ hκ hκ₁ hI m j
    (some l) (t, x) ht
  let hW := hI.2.1
  have he : H =ᵐ[I.P] fun η =>
      A (hW.cylindricalVectorIntegral F η) ⊗ₜ[ℝ] hW.cylindricalVectorIntegral G η := by
    filter_upwards [heF, heG] with η hηF hηG
    exact congrArg₂ (fun a b => A a ⊗ₜ[ℝ] b) hηF hηG
  obtain ⟨hInt, hCov⟩ := cutoffLast_cylindricalTensor_eq_sum hW A F G
  have hin (a b : ι) : inner ℝ (F a) (G b) =
      ∫ v : Point, inner ℝ ((cutoffDerivativeSourceKernel I m q (some k) z v).adjoint (e a))
        ((cutoffDerivativeSourceKernel I m j (some l) (t, x) v).adjoint (e b)) := by
    change inner ℝ (F a : Lp Y 2 (volume : Measure Point)) (G b : Lp Y 2 volume) = _
    rw [L2.inner_def]
    exact integral_congr_ae ((hF a).and (hG b) |>.mono fun _ h => congrArg₂ (inner ℝ) h.1 h.2)
  have hMean : (∫ η, H η ∂I.P) = ∑ a, ∑ b, inner ℝ (F a) (G b) • (A (e a) ⊗ₜ[ℝ] e b) :=
    (integral_congr_ae he).trans hCov
  refine ⟨hInt.congr he.symm, by simp only [hMean, hin], ?_⟩
  intro hScales
  by_cases hOuter : χ ((d i) ^ 2 * (t - z.1)) = 0
  · simp [H, cutoffLastInsideSource, dyadicKernel, dyadicCutoffN, hOuter]
  have hK := (hχ.2.2.1 hOuter).1
  have hZero (a b : ι) : inner ℝ (F a) (G b) = 0 := by
    rw [hin, ← integral_zero (α := Point) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hN : (d q) ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
    · have hL : (d j) ^ 2 * (t - v.1) ∉ Icc (1 / 16 : ℝ) 16 := fun hL =>
        hScales (last_commonLag_scales (by positivity) (by positivity) hz.2 hK hN.1 hL.2)
      have hf := hOp I hT₀ hI m j (some l) (t, x) v
      simp only [indicator_of_notMem hL, mul_zero] at hf
      have hG0 : cutoffDerivativeSourceKernel I m j (some l) (t, x) v = 0 :=
        norm_eq_zero.mp (le_antisymm hf (norm_nonneg _))
      simp [hG0]
    · have hf := hOp I hT₀ hI m q (some k) z v
      simp only [indicator_of_notMem hN, mul_zero] at hf
      have hF0 : cutoffDerivativeSourceKernel I m q (some k) z v = 0 :=
        norm_eq_zero.mp (le_antisymm hf (norm_nonneg _))
      simp [hF0]
  simp only [hMean, hZero, zero_smul, Finset.sum_const_zero]

/-- Internal. The actual derivative-inside contraction vanishes off the common
lag support. The expectation is exchanged with an integrable source. -/
theorem eventually_cutoffLastInsideBand_eq_zero_off_support (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ), ∀ᵐ ω ∂I.P,
          ∀ t ∈ Ioc 0 I.T, ∀ (x : Torus2)
            (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ),
            ¬ (d i.1.1.2 ≤ 16 * d i.1.1.1 ∧ d i.1.1.2 ≤ 16 * d i.2.2) →
            (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2
              ω η η t x ∂I.P) = 0 := by
  filter_upwards [eventually_cutoffLastInside_expand S hχ Q,
    eventually_cutoffLastInsideSource_covariance S hχ Q] with C₀ hExpand hCov
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m
  filter_upwards [hExpand I hT₀ hκ hκ₁ hθ hI k l m] with ω hω t ht x i hs
  rw [((hω t ht x).2.1 i).2.2]
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  rw [← integral_zero (α := Point) (G := Y₂) (μ := (volume : Measure Point).restrict D)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
  exact (hCov I hT₀ hκ hκ₁ hI k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω t ht x z hz.1).2.2 hs

private theorem last_eLpNormTwo_eq {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} {f : A → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf, ENNReal.toReal_ofNat]

private theorem last_eLpNormTwo_eq_extended {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : A → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf, ENNReal.toReal_ofNat]
  simp only [enorm_eq_self]

/-- Internal. Contracting a square-integrable two-noise tensor kernel against a last
row costs its spatial L² norm. The Bochner slices are integrable almost everywhere. -/
theorem cutoffLast_tensorIntegral_eLpNorm_two_le {A B E : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {H : A × B → E} {J : B → E} (hHm : StronglyMeasurable H) (hJm : StronglyMeasurable J)
    (hH : MemLp H 2 (μ.prod ν)) (hJ : MemLp J 2 ν) :
    (∀ᵐ a ∂μ, Integrable (fun b => H (a, b) ⊗ₜ[ℝ] J b) ν) ∧
      eLpNorm (fun a => ∫ b, H (a, b) ⊗ₜ[ℝ] J b ∂ν) 2 μ ≤
        eLpNorm H 2 (μ.prod ν) * eLpNorm J 2 ν := by
  let D (a : A) := eLpNorm (fun b => H (a, b)) 2 ν
  have hSlice (a : A) : StronglyMeasurable (fun b => H (a, b)) :=
    hHm.comp_measurable (measurable_const.prodMk measurable_id)
  have hD (a : A) : D a = (∫⁻ b, ‖H (a, b)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    last_eLpNormTwo_eq (hSlice a).aestronglyMeasurable
  have hg : Measurable (fun p : A × B => ‖H p‖ₑ ^ (2 : ℝ)) :=
    hHm.enorm.pow_const (2 : ℝ)
  have hDm : Measurable D := by
    rw [show D = fun a => _ from funext hD]
    exact hg.lintegral_prod_right'.pow_const _
  have hNorm : eLpNorm D 2 μ = eLpNorm H 2 (μ.prod ν) := by
    rw [last_eLpNormTwo_eq_extended hDm.aestronglyMeasurable,
      last_eLpNormTwo_eq hH.aestronglyMeasurable, lintegral_prod _ hg.aemeasurable]
    simp_rw [hD, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hP (a : A) : StronglyMeasurable (fun b => H (a, b) ⊗ₜ[ℝ] J b) :=
    (TensorProduct.mk ℝ E E).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hSlice a).prodMk hJm)
  have hHS : StronglyMeasurable (fun p : A × B => H p ⊗ₜ[ℝ] J p.2) :=
    (TensorProduct.mk ℝ E E).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hHm.prodMk (hJm.comp_measurable measurable_snd))
  have hHa := (integrable_norm_rpow_iff hHm.aestronglyMeasurable (by norm_num) (by simp)).2 hH
  refine ⟨?_, ?_⟩
  · filter_upwards [hHa.prod_right_ae] with a ha
    have ha' : MemLp (fun b => H (a, b)) 2 ν :=
      (integrable_norm_rpow_iff (hSlice a).aestronglyMeasurable (by norm_num) (by simp)).1 ha
    apply (ha'.norm.integrable_mul hJ.norm).mono' (hP a).aestronglyMeasurable
    exact ae_of_all _ fun b => (TensorProduct.norm_tmul _ _).le
  · rw [← hNorm, mul_comm, ← eLpNorm_const_mul_ennreal hDm.aestronglyMeasurable]
    apply eLpNorm_mono_enorm hHS.integral_prod_right'.aestronglyMeasurable
    intro a
    simp only [enorm_eq_self]
    calc
      _ ≤ ∫⁻ b, ‖H (a, b) ⊗ₜ[ℝ] J b‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ ≤ D a * eLpNorm J 2 ν := by
        simp only [TensorProduct.enorm_tmul, hD, last_eLpNormTwo_eq hJ.aestronglyMeasurable]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
          (hSlice a).enorm.aemeasurable hJm.enorm.aemeasurable
      _ = _ := mul_comm _ _

private theorem last_sourceKernel_l2 (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → ∀ (m j : ℕ) (l : Fin 2)
          (z : Point), z.1 ∈ Ioc 0 I.T → ∀ a : Y,
            eLpNorm (fun v => cutoffDerivativeSourceKernel I m j (some l) z v a) 2
              (volume : Measure Point) ≤ ofReal (C * I.T ^ (-deltaLossOf ϰ) * d j * ‖a‖) := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hC₀
  obtain ⟨A, c, hA, hc, hKernel⟩ := hC₀
  let B := Real.sqrt (32 * Real.pi / c)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI m j l z hz a
  let : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstance
  let N := d j
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let K (v : Point) := cutoffDerivativeSourceKernel I m j (some l) z v
  let J (v : Point) := K v a
  let G (v : Point) := cutoffQuadraticLagGaussian c N z v
  let D := A * Λ * N ^ 3 * ‖a‖
  have hT : 0 < I.T := hI.2.2.1.1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hD : 0 ≤ D := by dsimp only [D, Λ]; positivity
  have hGm : Measurable G :=
    (measurable_cutoffQuadraticLagGaussian c N).comp measurable_prodMk_left
  have hJm : StronglyMeasurable J :=
    (continuous_id.clm_apply continuous_const).comp_stronglyMeasurable
      ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j (some l)).comp_measurable
        measurable_prodMk_left)
  have hDom (v : Point) : ‖J v‖ₑ ≤ ofReal D * G v := by
    by_cases hs : 0 < v.1 ∧ v.1 < z.1 ∧ z.1 ≤ I.T
    · have he : K v = cutoffLinearWordKernel I m j [some l] z.1 z.2 v.1 v.2 := by
        unfold K cutoffDerivativeSourceKernel
        rw [indicator_of_mem (show (z, v) ∈ {_p : Point × Point |
          0 < _p.2.1 ∧ _p.2.1 < _p.1.1 ∧ _p.1.1 ≤ I.T} from hs)]
        rfl
      have h := hKernel I hT₀ hI m j [some l] (by change 1 ≤ 13; decide) hs.1 hz z.2 v.2
      change ‖cutoffLinearWordKernel I m j [some l] z.1 z.2 v.1 v.2‖ ≤
        A * Λ * N ^ (3 : ℕ) * (Icc (1 / 16 : ℝ) 16).indicator
          (fun _ => Real.exp (-(c * N ^ 2 * dist z.2 v.2 ^ 2))) (N ^ 2 * (z.1 - v.1)) at h
      by_cases hv : N ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
      · have hLag : z.1 - v.1 ∈ Icc 0 (16 / N ^ 2) :=
          ⟨sub_nonneg.mpr hs.2.1.le, (le_div_iff₀ (by positivity : 0 < N ^ 2)).2
            (by simpa only [mul_comm (z.1 - v.1)] using hv.2)⟩
        rw [indicator_of_mem hv] at h
        unfold G cutoffQuadraticLagGaussian
        rw [indicator_of_mem hLag, ← ofReal_mul hD, ← ofReal_norm]
        apply ofReal_le_ofReal
        exact ((K v).le_opNorm a).trans (by
          rw [he, show D * Real.exp (-(c * N ^ 2 * dist z.2 v.2 ^ 2)) =
            (A * Λ * N ^ 3 * Real.exp (-(c * N ^ 2 * dist z.2 v.2 ^ 2))) * ‖a‖ by
              dsimp only [D]
              ring]
          exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
      · simp only [indicator_of_notMem hv, mul_zero] at h
        have hz₀ : cutoffLinearWordKernel I m j [some l] z.1 z.2 v.1 v.2 = 0 :=
          norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
        simp only [J, he, hz₀, zero_apply, enorm_zero, zero_le]
    · simp only [J, K, cutoffDerivativeSourceKernel_eq_zero_of_notMem I m j (some l) z v hs,
        zero_apply, enorm_zero, zero_le]
  have hMass := (cutoffQuadraticLagGaussian_mass_le hc hN z 2 (by decide)).1
  have hBsq : B ^ (2 : ℕ) = 32 * Real.pi / c := Real.sq_sqrt (by positivity)
  rw [← hBsq] at hMass
  have hSq : (∫⁻ v, ‖J v‖ₑ ^ (2 : ℕ)) ≤ ofReal ((A * B * Λ * N * ‖a‖) ^ (2 : ℕ)) := by
    calc
      _ ≤ ∫⁻ v, (ofReal D * G v) ^ (2 : ℕ) := lintegral_mono fun v => pow_le_pow_left' (hDom v) 2
      _ = (ofReal D) ^ (2 : ℕ) * ∫⁻ v, G v ^ (2 : ℕ) := by
        simp_rw [mul_pow]
        exact lintegral_const_mul _ (hGm.pow_const _)
      _ ≤ (ofReal D) ^ (2 : ℕ) * ofReal (B ^ (2 : ℕ) / N ^ 4) :=
        mul_le_mul_of_nonneg_left hMass bot_le
      _ = _ := by
        rw [← ofReal_pow hD, ← ofReal_mul (by positivity)]
        congr 1
        dsimp only [D]
        field_simp [hN.ne']
  have hExp (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast x 2
  change eLpNorm J 2 volume ≤ ofReal (A * B * Λ * N * ‖a‖)
  rw [last_eLpNormTwo_eq hJm.aestronglyMeasurable]
  simp only [hExp]
  refine (ENNReal.rpow_le_rpow hSq (by positivity)).trans_eq ?_
  rw [ofReal_pow (by positivity), ← ENNReal.rpow_natCast_mul]
  norm_num

/-- Internal. In the derivative-inside term, contract the second leg of the two-noise
kernel against the last derivative leg, leaving one noise variable. -/
@[expose] noncomputable def cutoffLastInsideNoiseKernel (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ)
    (t : ℝ) (x : Torus2) (a : Y) (u : Point) : Y₂ :=
  ∑ b : ι, ∫ v : Point,
    cutoffDerivativeTwoNoiseKernel I Q k m i p q t x a (stdOrthonormalBasis ℝ Y b) (u, v)
      ⊗ₜ[ℝ] cutoffDerivativeSourceKernel I m j (some l) (t, x) v (stdOrthonormalBasis ℝ Y b)

/-- Internal. The derivative-inside contraction row has a genuine L² bound at every
positive terminal point. The resulting scale agrees with the source row estimate on its support. -/
theorem eventually_cutoffLastInsideNoiseKernel_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m i j p q : ℕ)
          (t : ℝ), t ∈ Ioc 0 I.T → ∀ (x : Torus2) (a : Y),
            let R := max (d i) (max (d p) (d q))
            let L := d j
            let U := cutoffLastInsideNoiseKernel I Q k l m i j p q t x a
            StronglyMeasurable U ∧
              eLpNorm U 2 (volume : Measure Point) ≤
                ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖a‖ * L / R) := by
  filter_upwards [eventually_cutoffDerivativeTwoNoiseKernel_l2_le S hχ Q,
    last_sourceKernel_l2 S hχ] with C₀ hPair hLast
  obtain ⟨A, hA, hPair⟩ := hPair
  obtain ⟨B, hB, hLast⟩ := hLast
  let C := A * B * ((Module.finrank ℝ Y : ℝ) + 1)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI k l m i j p q t ht x a R L U
  let e := stdOrthonormalBasis ℝ Y
  let μ : Measure Point := volume
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let F (b : ι) := cutoffDerivativeTwoNoiseKernel I Q k m i p q t x a (e b)
  let G (b : ι) (v : Point) := cutoffDerivativeSourceKernel I m j (some l) (t, x) v (e b)
  let V (b : ι) (u : Point) := ∫ v, F b (u, v) ⊗ₜ[ℝ] G b v ∂μ
  have hR : 0 < R := (by positivity : 0 < d i).trans_le (le_max_left _ _)
  have hT : 0 < I.T := hI.2.2.1.1
  have hF (b : ι) : StronglyMeasurable (F b) :=
    stronglyMeasurable_cutoffDerivativeTwoNoiseKernel I hχ hI Q k m i p q ht.2 x a (e b)
  have hG (b : ι) : StronglyMeasurable (G b) :=
    (continuous_id.clm_apply continuous_const).comp_stronglyMeasurable
      ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j (some l)).comp_measurable
        measurable_prodMk_left)
  have hGF (b : ι) : StronglyMeasurable (V b) := by
    have hb : StronglyMeasurable (fun w : Point × Point => F b w ⊗ₜ[ℝ] G b w.2) :=
      (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        ((hF b).prodMk ((hG b).comp_measurable measurable_snd))
    exact hb.integral_prod_right'
  have hV (b : ι) : eLpNorm (V b) 2 μ ≤ ofReal (A * B * Λ ^ 4 * ‖a‖ * L / R) := by
    have h₁ := hPair I hT₀ hI k m i p q ht x a (e b)
    have h₂ := hLast I hT₀ hI m j l (t, x) ht (e b)
    have h₃ := cutoffLast_tensorIntegral_eLpNorm_two_le (μ := μ) (ν := μ) (hF b) (hG b)
      (memLp_iff.2 (h₁.trans_lt ofReal_lt_top))
      (memLp_iff.2 (h₂.trans_lt ofReal_lt_top))
    have he : ‖e b‖ = 1 := e.norm_eq_one b
    refine h₃.2.trans ((mul_le_mul' h₁ h₂).trans_eq ?_)
    change ofReal (A * Λ ^ 3 * ‖a‖ * ‖e b‖ / R) * ofReal (B * Λ * L * ‖e b‖) = _
    rw [he, mul_one, mul_one, ← ofReal_mul (by dsimp only [Λ]; positivity)]
    congr 1
    ring
  have hU : U = ∑ b : ι, V b := by
    funext u
    rw [Finset.sum_apply]
    rfl
  rw [hU]
  refine ⟨Finset.stronglyMeasurable_sum _ (fun b _ => hGF b), ?_⟩
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine (Finset.sum_le_sum (fun b _ => hV b)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ofReal_natCast, ← ofReal_mul (by positivity)]
  apply ofReal_le_ofReal
  calc
    _ ≤ ((Module.finrank ℝ Y : ℝ) + 1) * (A * B * Λ ^ 4 * ‖a‖ * L / R) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by dsimp only [Λ]; positivity)
    _ = _ := by change _ = C * Λ ^ 4 * ‖a‖ * L / R; dsimp only [C]; ring

private theorem last_reindex_inside_gain {K L M N a g : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hga : g * a ≤ 1)
    (hLK : L ≤ 16 * K) (hLN : L ≤ 16 * N) (hHigh : (min K N) ^ g ≤ M) :
    let H := max K (max L (max M N))
    let R := max K (max M N)
    (min K M) ^ (-a) * (L / R) ≤ (4096 : ℝ) * H ^ (-(g * a)) := by
  intro H R
  have hR₁ : 1 ≤ R := hK.trans (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hH : 0 < H := zero_lt_one.trans_le (hK.trans (le_max_left _ _))
  have hh : H ≤ 16 * R := by
    have h₁ : R ≤ 16 * R := by linarith
    have hk : K ≤ R := le_max_left _ _
    have hmn : max M N ≤ R := le_max_right _ _
    exact max_le (hk.trans h₁)
      (max_le (hLK.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) (hmn.trans h₁))
  have hmin : L ≤ 16 * min L N := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min (by linarith) hLN
  have hRat : L / R ≤ 256 * (min L N / H) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hR hH).2
    exact (mul_le_mul hmin hh hH.le (by positivity)).trans_eq (by ring)
  have h16 : (16 : ℝ) ^ (g * a) ≤ 16 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hga
  calc
    _ ≤ (min K M) ^ (-a) * (256 * (min L N / H)) :=
      mul_le_mul_of_nonneg_left hRat (Real.rpow_nonneg (zero_le_one.trans (le_min hK hM)) _)
    _ = 256 * ((min K M) ^ (-a) * min L N / H) := by ring
    _ ≤ 256 * (16 ^ (g * a) * H ^ (-(g * a))) :=
      mul_le_mul_of_nonneg_left (cutoffLast_largeInner_gain hK hL hN ha hg hg₁ hga hLK hHigh)
        (by norm_num)
    _ ≤ _ := by
      calc
        _ ≤ 256 * (16 * H ^ (-(g * a))) := by gcongr
        _ = _ := by ring

/-- Internal. With the temporal factor from the source, the genuine inside L²
kernel bound gives a summable power of the highest scale on the large-inner side. -/
theorem eventually_cutoffLastInsideNoiseKernel_weighted_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ a g : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        0 ≤ a → 0 ≤ g → g ≤ 1 → g * a ≤ 1 →
        ∀ (k l : Fin 2) (m i j p q : ℕ) (t : ℝ), t ∈ Ioc 0 I.T →
          ∀ (x : Torus2) (v : Y),
            let K := d i
            let L := d j
            let M := d p
            let N := d q
            let H := max K (max L (max M N))
            L ≤ 16 * K → L ≤ 16 * N → (min K N) ^ g ≤ M →
            ofReal ((min K M) ^ (-a)) *
                eLpNorm (cutoffLastInsideNoiseKernel I Q k l m i j p q t x v) 2 volume ≤
              ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖v‖ * H ^ (-(g * a))) := by
  filter_upwards [eventually_cutoffLastInsideNoiseKernel_l2_le S hχ Q] with C₀ h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B * 4096, by positivity, ?_⟩
  intro Ω _ I ϰ T₀ a g hT₀ hI ha hg hg₁ hga k l m i j p q t ht x v K L M N H hLK hLN hHigh
  let R := max K (max M N)
  let D := B * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ‖v‖
  have hT := hI.2.2.1.1
  have hd (u : ℕ) : 1 ≤ d u := one_le_pow₀ (by norm_num)
  have hw : 0 ≤ (min K M) ^ (-a) := Real.rpow_nonneg (by positivity) _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hgain := last_reindex_inside_gain (hd i) (hd j) (hd p) (hd q) ha hg hg₁ hga hLK hLN hHigh
  calc
    _ ≤ ofReal ((min K M) ^ (-a)) * ofReal (D * L / R) :=
      mul_le_mul_of_nonneg_left (h I hT₀ hI k l m i j p q t ht x v).2 bot_le
    _ = ofReal (D * ((min K M) ^ (-a) * (L / R))) := by
      rw [← ofReal_mul hw]
      congr 1
      ring
    _ ≤ ofReal (D * (4096 * H ^ (-(g * a)))) :=
      ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgain hD)
    _ = _ := by dsimp only [D]; congr 1; ring

/-- Internal. The surviving noise time in the inside row lies in a window with
length controlled by the smaller of the outer and surviving frequencies. -/
theorem eventually_cutoffLastInsideNoiseKernel_lag_support (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m i j p q : ℕ)
          (t : ℝ) (x : Torus2) (a : Y) (u : Point),
            t - u.1 ∉ Icc 0 (32 / (min (d i) (d p)) ^ 2) →
            cutoffLastInsideNoiseKernel I Q k l m i j p q t x a u = 0 := by
  filter_upwards [eventually_cutoffDerivativeSourceKernel_norm_le S hχ] with C₀ hOp
  obtain ⟨_, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hI k l m i j p q t x a u hu
  let : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstance
  let K := d i
  let M := d p
  let R := min K M
  have hK : 0 < K := by dsimp only [K]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hR : 0 < R := lt_min hK hM
  have hdiv (X : ℝ) (hX : R ≤ X) : 16 / X ^ 2 ≤ 16 / R ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR)
      ((sq_le_sq₀ hR.le (hR.le.trans hX)).2 hX)
  have hZero (v : Point) (b : Y) :
      cutoffDerivativeTwoNoiseKernel I Q k m i p q t x a b (u, v) = 0 := by
    unfold cutoffDerivativeTwoNoiseKernel
    rw [← integral_zero (α := Point) (G := Y)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hzK : χ (K ^ 2 * (t - z.1)) = 0
    · simp [dyadicKernel, dyadicCutoffN, K, hzK]
    have hKlag := hχ.2.2.1 hzK
    have hzM : M ^ 2 * (z.1 - u.1) ∉ Icc (1 / 16 : ℝ) 16 := by
      intro hMlag
      have h₁ : t - z.1 ≤ 16 / K ^ 2 := (le_div_iff₀ (sq_pos_of_pos hK)).2
        (by rw [mul_comm]; exact hKlag.2)
      have h₂ : z.1 - u.1 ≤ 16 / M ^ 2 := (le_div_iff₀ (sq_pos_of_pos hM)).2
        (by rw [mul_comm]; exact hMlag.2)
      have h₃ : 0 ≤ t - z.1 :=
        (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hKlag.1) (sq_nonneg K)).le
      have h₄ : 0 ≤ z.1 - u.1 :=
        (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hMlag.1) (sq_nonneg M)).le
      apply hu
      change 0 ≤ t - u.1 ∧ t - u.1 ≤ 32 / R ^ 2
      have h₅ := h₁.trans (hdiv K (min_le_left _ _))
      have h₆ := h₂.trans (hdiv M (min_le_right _ _))
      refine ⟨by linarith, ?_⟩
      rw [show (32 : ℝ) = 16 + 16 by norm_num, add_div]
      linarith
    have hf := hOp I hT₀ hI m p none z u
    change ‖cutoffDerivativeSourceKernel I m p none z u‖ ≤
      _ * (Icc (1 / 16 : ℝ) 16).indicator (fun _ => (1 : ℝ)) (M ^ 2 * (z.1 - u.1)) at hf
    rw [indicator_of_notMem hzM, mul_zero] at hf
    have hf₀ : cutoffDerivativeSourceKernel I m p none z u = 0 :=
      norm_eq_zero.mp (le_antisymm hf (norm_nonneg _))
    simp [hf₀]
  simp only [cutoffLastInsideNoiseKernel, hZero, TensorProduct.zero_tmul, integral_zero,
    Finset.sum_const_zero]

private theorem last_outside_gaussian_ratio {K L N : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hL : 0 < L) (hLK : L ≤ 16 * K) (hLN : L ≤ 16 * N) :
    L ^ 3 / (K * N ^ 2) ≤ 4096 * L / max K (max L N) := by
  have h₁ : L * L ≤ 256 * (N * N) :=
    (mul_le_mul hLN hLN hL.le (by positivity)).trans_eq (by ring)
  have h₂ : L * L ≤ 256 * (K * N) :=
    (mul_le_mul hLK hLN hL.le (by positivity)).trans_eq (by ring)
  have h₃ : L ^ 2 * max K (max L N) ≤ 4096 * (K * N ^ 2) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg L), mul_max_of_nonneg _ _ (sq_nonneg L)]
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith [mul_le_mul_of_nonneg_right h₁ hK.le, mul_nonneg hK.le (sq_nonneg N)]
    · calc
        _ = (L * L) * L := by ring
        _ ≤ (256 * (N * N)) * (16 * K) := mul_le_mul h₁ hLK hL.le (by positivity)
        _ = _ := by ring
    · nlinarith [mul_le_mul_of_nonneg_right h₂ hN.le, mul_nonneg hK.le (sq_nonneg N)]
  apply (div_le_div_iff₀ (by positivity : 0 < K * N ^ 2)
    (hK.trans_le (le_max_left _ _))).2
  calc
    _ = L * (L ^ 2 * max K (max L N)) := by ring
    _ ≤ L * (4096 * (K * N ^ 2)) := mul_le_mul_of_nonneg_left h₃ hL.le
    _ = _ := by ring

/-- Internal. The three Gaussian envelopes for the derivative-outside contraction
have the crude covariance scale `L / max K (max L N)` on the common lag support. -/
theorem cutoffLast_outsideGaussian_lintegral_le {c K L N : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) (hN : 0 < N)
    (hLK : L ≤ 16 * K) (hLN : L ≤ 16 * N) (z : Point) :
    (∫⁻ a : Point, ∫⁻ v : Point,
      (ofReal (K ^ 3) * cutoffQuadraticLagGaussian c K z a) *
        (ofReal (N ^ 2) * cutoffQuadraticLagGaussian c N a v) *
        (ofReal (L ^ 3) * cutoffQuadraticLagGaussian c L z v)) ≤
      ofReal (4096 * (32 * Real.pi / c) ^ 2 * L / max K (max L N)) := by
  let A := 32 * Real.pi / c
  let F (a : Point) := cutoffQuadraticLagGaussian c K z a
  let G (a v : Point) := cutoffQuadraticLagGaussian c N a v
  let D (v : Point) := cutoffQuadraticLagGaussian c L z v
  have hD (v : Point) : D v ≤ 1 := by
    unfold D cutoffQuadraticLagGaussian
    by_cases h : z.1 - v.1 ∈ Icc 0 (16 / L ^ 2)
    · rw [indicator_of_mem h]
      exact ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))
    · rw [indicator_of_notMem h]
      exact bot_le
  have hInner (a : Point) :
      (∫⁻ v : Point, (ofReal (K ^ 3) * F a) * (ofReal (N ^ 2) * G a v) *
        (ofReal (L ^ 3) * D v)) ≤
        (ofReal (K ^ 3) * ofReal (N ^ 2) * ofReal (L ^ 3) * ofReal (A / N ^ 4)) * F a := by
    let B := ofReal (K ^ 3) * ofReal (N ^ 2) * ofReal (L ^ 3)
    have hG : Measurable (G a) :=
      (measurable_cutoffQuadraticLagGaussian c N).comp measurable_prodMk_left
    calc
      _ ≤ ∫⁻ v : Point, (B * F a) * G a v := by
        apply lintegral_mono
        intro v
        calc
          _ ≤ (ofReal (K ^ 3) * F a) * (ofReal (N ^ 2) * G a v) * ofReal (L ^ 3) := by
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right' (hD v)) bot_le
          _ = _ := by dsimp only [B]; ac_rfl
      _ = (B * F a) * ∫⁻ v, G a v := lintegral_const_mul _ hG
      _ ≤ (B * F a) * ofReal (A / N ^ 4) := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using (cutoffQuadraticLagGaussian_mass_le hc hN a 1 le_rfl).1)
        bot_le
      _ = _ := by dsimp only [B]; ac_rfl
  let B := ofReal (K ^ 3) * ofReal (N ^ 2) * ofReal (L ^ 3) * ofReal (A / N ^ 4)
  have hF : Measurable F :=
    (measurable_cutoffQuadraticLagGaussian c K).comp measurable_prodMk_left
  calc
    _ ≤ ∫⁻ a, B * F a := lintegral_mono hInner
    _ = B * ∫⁻ a, F a := lintegral_const_mul _ hF
    _ ≤ B * ofReal (A / K ^ 4) := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using (cutoffQuadraticLagGaussian_mass_le hc hK z 1 le_rfl).1)
      bot_le
    _ = ofReal (A ^ 2 * (L ^ 3 / (K * N ^ 2))) := by
      dsimp only [B]
      rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
        ← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ _ := by
      apply ofReal_le_ofReal
      calc
        _ ≤ A ^ 2 * (4096 * L / max K (max L N)) :=
          mul_le_mul_of_nonneg_left (last_outside_gaussian_ratio hK hN hL hLK hLN) (sq_nonneg A)
        _ = _ := by dsimp only [A]; ring

/-- Internal. The tested derivative-outside covariance from the paracontrolled
mean has the same common lag support as the derivative-inside contribution. -/
theorem cutoffLastOutsideEntry_eq_zero_off_support (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (m i j q : ℕ) (k l : Fin 2) (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T)
    (u v : Y) (a : Point) (ha : a.1 ∈ Ioo 0 z.1)
    (hs : ¬ (d j ≤ 16 * d i ∧ d j ≤ 16 * d q)) :
    paraCutoffMeanCovarianceEntry I m i q j k l z u v a = 0 := by
  let s := Ioo 0 a.1 ×ˢ (univ : Set Torus2)
  have hm : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
  have he : (volume : Measure Point).restrict s =
      volume.restrict (Prod.fst ⁻¹' Ioc 0 a.1) := by
    have h : Prod.fst ⁻¹' Ioc 0 a.1 = Ioc 0 a.1 ×ˢ (univ : Set Torus2) := by
      ext b
      simp [Set.mem_preimage]
    rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Ioc]
  unfold paraCutoffMeanCovarianceEntry
  rw [← he, ← integral_zero (α := Point) (G := ℝ) (μ := volume.restrict s)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hm] with p hp
  have hWeight : paraBandCovarianceWeight I.ρ χ (((2 : ℝ) ^ m)⁻¹)
      (d i) (d q) (d j) z.1 a.1 p.1 = 0 := by
    by_contra h
    unfold paraBandCovarianceWeight dyadicCutoffN at h
    have h₁ := (mul_ne_zero_iff.1 h).1
    have h₂ := (mul_ne_zero_iff.1 h₁).1
    exact hs (cutoffLast_contracted_lag_scales hχ (by positivity) (by positivity)
      (mul_ne_zero_iff.1 h₂).1 (mul_ne_zero_iff.1 h₂).2 (mul_ne_zero_iff.1 h₁).2)
  rw [paraCutoffMeanCovarianceIntegrand_eq_weight_mul I hI hχ m i q j k l z hz a p
    hp.1.1 hp.1.2 ha.2 u v]
  simp only [hWeight, zero_mul]

open Classical in
/-- Internal. The large-inner side of the finite cutoff sum. -/
@[expose] noncomputable def cutoffLastHighSum (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∑ i ∈ (cutoffLastBandIndices I.T ϰ m).filter (fun i => ¬ cutoffLastIsLow i),
    cutoffLastContractedBand I ϰ Q k l m i ω t x

/-- Internal. The exact subtracted contraction is the sum of the low commutator,
the large-inner commutator, and the subtracted principal term. -/
theorem eventually_renorm23_eq_cutoffLastSums (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2), ∀ᵐ ω ∂I.P,
          ∀ m t, t ∈ Ioc 0 I.T → ∀ x : Torus2,
            renorm23 I ϰ Q k l ω m t x =
              cutoffLastLowSum I ϰ Q k l ω m t x + cutoffLastHighSum I ϰ Q k l ω m t x +
                cutoffLastPrincipal I ϰ Q k l ω m t x := by
  filter_upwards [eventually_cutoffLastCommutator_expand S hχ Q,
    eventually_integrable_and_paraMeanDefect_eq_covariance S hχ] with C₀ hExp hPara
  filter_upwards [hExp, hPara] with ϰ hExp hPara
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI k l
  let : IsProbabilityMeasure I.P := hI.1
  filter_upwards [hExp I hT₀ hκ hκ₁ hθ hI k l] with ω hω m t ht x
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  have hPoint := (hPara I hT₀ hκ hκ₁ hθ hI m k l (t, ξ) ht).1
  rw [show torusProj (t, ξ).2 = x from hξ] at hPoint
  rw [renorm23_eq_cutoffLastCommutator_add_principal I ϰ Q k l ω m t x (hω m t ht x).1 hPoint]
  exact congrArg (fun v : Y₂ => v + cutoffLastPrincipal I ϰ Q k l ω m t x) (hω m t ht x).2.2

/-- Internal. Assembly from the large-inner control and the measurability of
the exact subtracted norm at each cutoff. -/
theorem renorm23_control_of_cutoffLastHighSum (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hHigh : UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ k l : Fin 2,
        Control I.P (cutoffLastHighSum I ϰ Q k l)
          (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3) ∧
        ∀ m, AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (renorm23 I ϰ Q k l ω m)) I.P)) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (renorm23 I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  have hLow := cutoffLastLowSum_control S hχ Q hQ
  have hPrincipal := cutoffLastPrincipal_control S hχ Q
  have hEq := eventually_renorm23_eq_cutoffLastSums S hχ Q
  unfold UniformBound at hLow hHigh hPrincipal ⊢
  filter_upwards [hLow, hHigh, hPrincipal, hEq] with C₀ hLow hHigh hPrincipal hEq
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hLow, hHigh, hPrincipal, hEq, hsmall] with ϰ hLow hHigh hPrincipal hEq hϰ
  obtain ⟨T₁, hT₁, A, hA, hLow⟩ := hLow
  obtain ⟨T₂, hT₂, B, hB, hHigh⟩ := hHigh
  obtain ⟨T₃, hT₃, C, hC, hPrincipal⟩ := hPrincipal
  let T₀ := min T₁ (min T₂ T₃)
  have hT₀ : T₀ ∈ Ioc 0 (1 / 128 : ℝ) :=
    ⟨lt_min hT₁.1 (lt_min hT₂.1 hT₃.1), (min_le_left _ _).trans hT₁.2⟩
  refine ⟨T₀, hT₀, A + B + C, by positivity, ?_⟩
  intro Ω _ I hI k l
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hAdmit {T' : ℝ} (ht : T₀ ≤ T') : I.Admissible C₀ ϰ T' :=
    ⟨hI.1, hI.2.1, ⟨hT, hI.2.2.1.2.trans ht⟩, hI.2.2.2⟩
  have h₁ := hLow I (hAdmit (min_le_left _ _)) k l
  obtain ⟨h₂, hMeas⟩ := hHigh I (hAdmit ((min_le_right _ _).trans (min_le_left _ _))) k l
  have h₃ := hPrincipal I (hAdmit ((min_le_right _ _).trans (min_le_right _ _))) k l
  have hϰ₁ : ϰ < 1 := hϰ.2.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ₁ (by decide)
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθ₁ : thetaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁.le (by decide)).trans hϰ.2.le
  let r := ofReal (rOf ϰ)
  let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  let U := cutoffLastLowSum I ϰ Q k l
  let V := cutoffLastHighSum I ϰ Q k l
  let W := cutoffLastPrincipal I ϰ Q k l
  let X := renorm23 I ϰ Q k l
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ.1 hϰ₁.le)
  have hAdd (f g : ℝ → Torus2 → Y₂) : N (f + g) ≤ N f + N g :=
    timeRegLrENorm_add_le I.T _ hr f g
  have hCongr {f g : ℝ → Torus2 → Y₂} (h : ∀ t ∈ Ioc 0 I.T, f t = g t) : N f = N g :=
    timeRegLrENorm_congr_of_neg r (neg_neg_of_pos hθ) h
  have hE : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → X ω m t = (U ω m + V ω m + W ω m) t :=
    (hEq I hT₀.2 hκ hκ₁ hθ₁ hI k l).mono fun ω hω m t ht => funext (hω m t ht)
  let F (ω : Ω) := ⨆ m, N (U ω m)
  let G (ω : Ω) := ⨆ m, N (V ω m)
  let H (ω : Ω) := ⨆ m, N (W ω m)
  have hSup : AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · have hp₁ : 1 ≤ ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    have hDom : ∀ᵐ ω ∂I.P, (⨆ m, N (X ω m)) ≤ F ω + G ω + H ω := by
      filter_upwards [hE] with ω hω
      refine iSup_le fun m => ?_
      rw [hCongr (hω m)]
      exact (hAdd _ _).trans (add_le_add
        ((hAdd _ _).trans (add_le_add (le_iSup (fun j => N (U ω j)) m)
          (le_iSup (fun j => N (V ω j)) m))) (le_iSup (fun j => N (W ω j)) m))
    have hA₁ : 0 ≤ rawScale I.T ϰ A 3 * p ^ (1 / 2 : ℝ) := by unfold rawScale; positivity
    have hB₁ : 0 ≤ rawScale I.T ϰ B 3 * p ^ (1 / 2 : ℝ) := by unfold rawScale; positivity
    have hC₁ : 0 ≤ rawScale I.T ϰ C 3 * p ^ (1 / 2 : ℝ) := by unfold rawScale; positivity
    calc
      _ ≤ eLpNorm (F + G + H) (ofReal p) I.P := eLpNorm_mono_enorm_ae hSup.aestronglyMeasurable
        (hDom.mono fun _ h => by simpa only [Pi.add_apply, enorm_eq_self] using h)
      _ ≤ eLpNorm (F + G) (ofReal p) I.P + eLpNorm H (ofReal p) I.P :=
        eLpNorm_add_le (f := F + G) (g := H) (μ := I.P) hp₁
      _ ≤ eLpNorm F (ofReal p) I.P + eLpNorm G (ofReal p) I.P + eLpNorm H (ofReal p) I.P :=
        add_le_add (eLpNorm_add_le (f := F) (g := G) (μ := I.P) hp₁) le_rfl
      _ ≤ ofReal (rawScale I.T ϰ A 3 * p ^ (1 / 2 : ℝ)) +
          ofReal (rawScale I.T ϰ B 3 * p ^ (1 / 2 : ℝ)) +
          ofReal (rawScale I.T ϰ C 3 * p ^ (1 / 2 : ℝ)) := by
        simpa only [Nat.cast_one] using add_le_add (add_le_add (h₁.1.2 p hp) (h₂.1.2 p hp))
          (h₃.1.2 p hp)
      _ = _ := by
        rw [← ENNReal.ofReal_add hA₁ hB₁, ← ENNReal.ofReal_add (add_nonneg hA₁ hB₁) hC₁]
        congr 1
        simp only [rawScale, Nat.cast_one]
        ring
  · filter_upwards [hE, h₁.2.2, h₂.2.2, h₃.2.2] with ω hω hU hV hW
    have hSum := (hU.add hV).add hW
    simp only [add_zero] at hSum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => zero_le)
    intro mm
    have h := hCongr (f := X ω mm.1 - X ω mm.2)
      (g := (U ω mm.1 + V ω mm.1 + W ω mm.1) - (U ω mm.2 + V ω mm.2 + W ω mm.2))
      (fun t ht => by simp only [Pi.sub_apply, hω mm.1 t ht, hω mm.2 t ht])
    change N (X ω mm.1 - X ω mm.2) ≤ _
    rw [h, show (U ω mm.1 + V ω mm.1 + W ω mm.1) - (U ω mm.2 + V ω mm.2 + W ω mm.2) =
      (U ω mm.1 - U ω mm.2) + (V ω mm.1 - V ω mm.2) + (W ω mm.1 - W ω mm.2) by abel]
    exact (hAdd _ _).trans (add_le_add (hAdd _ _) le_rfl)

private theorem last_control_of_summable_plateau {A F : Type*}
    [Countable A] [AddCommGroup F] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : F → ℝ≥0∞) (h0 : N 0 = 0)
    (hAdd : ∀ x y, N (x + y) ≤ N x + N y) (hSub : ∀ x y, N (x - y) ≤ N x + N y)
    (s : ℕ → Finset A) (B : A → ℕ → Ω → F)
    (hCap : ∀ m i, i ∉ s m → ∀ ω, B i m ω = 0)
    (hPlateau : ∀ i, ∃ M : ℕ, ∀ m ≥ M, ∀ ω, B i m ω = B i M ω)
    (hMeas : ∀ m, AEMeasurable (fun ω => N (∑ i ∈ s m, B i m ω)) P)
    {C : ℝ} (hC : 0 ≤ C) (hMom : Moment P (fun ω => ∑' i, ⨆ m, N (B i m ω)) 1 C) :
    Control P (fun ω m => ∑ i ∈ s m, B i m ω) N 1 C := by
  have hMom' : Moment P (fun ω => ∑' i, ⨆ m, N (B i m ω)) 3 C := by
    refine ⟨hMom.1, fun p hp => (hMom.2 p hp).trans ?_⟩
    exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hC)
  have h := cutoffWick_control_of_summable_plateau N h0 hAdd hSub s B hCap hPlateau hMeas hMom'
  refine ⟨⟨AEMeasurable.iSup hMeas, fun p hp => ?_⟩, h.2⟩
  have hSum (s : Finset A) (f : A → F) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hAdd _ _).trans (add_le_add le_rfl ih)
  refine (eLpNorm_mono_enorm_ae (AEMeasurable.iSup hMeas).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)).trans (hMom.2 p hp)
  simp only [enorm_eq_self]
  refine iSup_le fun m => (hSum (s m) fun i => B i m ω).trans ?_
  refine (Finset.sum_le_sum fun i _ => le_iSup (fun m => N (B i m ω)) m).trans ?_
  rw [tsum_eq_iSup_sum]
  exact le_iSup (fun s : Finset A => ∑ i ∈ s, ⨆ m, N (B i m ω)) (s m)

open Classical in
private theorem last_mem_high_bands {T ϰ : ℝ} (hθ : thetaOf ϰ ≤ 1 / 2)
    (m : ℕ) (i : ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ) :
    i ∈ (cutoffLastBandIndices T ϰ m).filter (fun j => ¬ cutoffLastIsLow j) ↔
      max i.1.1.2 (max i.2.1 i.2.2) ≤ m + 1 ∧
        lowDyadicScale T ≤ d i.2.1 ∧ lowDyadicScale T ≤ d i.2.2 ∧ ¬ cutoffLastIsLow i := by
  classical
  constructor
  · intro hi
    obtain ⟨hCap, hHigh⟩ := Finset.mem_filter.1 hi
    obtain ⟨hRes, hBoth⟩ := Finset.mem_product.1 hCap
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hBoth
    have hj := Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_preimage.1 hRes)).2
    exact ⟨max_le (Nat.le_of_lt_succ hj) (max_le
      (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hp).1))
      (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hq).1))),
      (Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hq).2, hHigh⟩
  · rintro ⟨hj, hp, hq, hh⟩
    have hJ := (le_max_left i.1.1.2 (max i.2.1 i.2.2)).trans hj
    have hP := ((le_max_left i.2.1 i.2.2).trans (le_max_right i.1.1.2 _)).trans hj
    have hQ := ((le_max_right i.2.1 i.2.2).trans (le_max_right i.1.1.2 _)).trans hj
    have hi := (paracontrolled_resonant_cap hθ i.1).1 hJ
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, ?_⟩⟩, hh⟩
    · exact Finset.mem_preimage.2 (Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), Finset.mem_range.2 (Nat.lt_succ_of_le hJ)⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hP), hp⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hQ), hq⟩

open Classical in
/-- Internal. Geometric single-band first-chaos moments pass to the high-side cutoff
supremum and almost-sure two-cutoff limit by the finite cutoff plateau. -/
theorem cutoffLastHighSum_control_of_geometric_band_moments (I : Inputs S χ Ω)
    [IsProbabilityMeasure I.P] (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hr : 1 ≤ rOf ϰ)
    {ζ : ℝ≥0∞} (hζ : ζ < 1) {C : ℝ} (hC : 0 ≤ C)
    (hMeas : ∀ m, AEMeasurable (fun ω =>
      timeNorm I ϰ (-thetaOf ϰ) (cutoffLastHighSum I ϰ Q k l ω m)) I.P)
    (hBand : ∀ m (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ),
      i ∈ (cutoffLastBandIndices I.T ϰ m).filter (fun j => ¬ cutoffLastIsLow j) →
      let X (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (cutoffLastContractedBand I ϰ Q k l m i ω)
      AEMeasurable X I.P ∧ ∀ p : ℝ, 2 ≤ p → eLpNorm X (ofReal p) I.P ≤
        ofReal (C * p ^ (1 / 2 : ℝ)) *
          (ζ ^ 4) ^ max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2))) :
    Control I.P (cutoffLastHighSum I ϰ Q k l) (timeNorm I ϰ (-thetaOf ϰ)) 1
      (5 * ((1 - ζ)⁻¹ ^ (4 : ℕ)).toReal * C) := by
  classical
  let R := ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ
  let s (m : ℕ) := (cutoffLastBandIndices I.T ϰ m).filter (fun j => ¬ cutoffLastIsLow j)
  let B (i : R) (m : ℕ) (ω : Ω) :=
    if i ∈ s m then cutoffLastContractedBand I ϰ Q k l m i ω else 0
  let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  have h0 : N 0 = 0 := by
    have h := timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ))
      (0 : ℝ) (0 : ℝ → Torus2 → Y₂)
    simpa only [N, timeNorm, zero_smul, enorm_zero, zero_mul] using h
  have hAdd (f g : ℝ → Torus2 → Y₂) : N (f + g) ≤ N f + N g :=
    timeRegLrENorm_add_le I.T _ (one_le_ofReal.2 hr) f g
  have hSub (f g : ℝ → Torus2 → Y₂) : N (f - g) ≤ N f + N g := by
    have h : N (-g) = N g := by
      simpa [N, timeNorm] using timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ)) (-1 : ℝ) g
    simpa only [sub_eq_add_neg, h] using hAdd f (-g)
  let M (i : R) := max i.1.1.2 (max i.2.1 i.2.2)
  have hPlat (i : R) (m : ℕ) (hm : M i + 3 ≤ m) (ω : Ω) : B i m ω = B i (M i + 3) ω := by
    have hMem : i ∈ s m ↔ i ∈ s (M i + 3) := by
      rw [last_mem_high_bands hθ, last_mem_high_bands hθ]
      dsimp only [M] at hm ⊢
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    by_cases hi : i ∈ s m
    · simp only [B, ite_eq_left hi, ite_eq_left (hMem.1 hi)]
      exact cutoffLastContractedBand_eq_of_plateau I ϰ hχ hρ Q k l i hm le_rfl ω
    · simp only [B, ite_eq_right hi, ite_eq_right (fun h => hi (hMem.2 h))]
  let U (i : R) (ω : Ω) := ⨆ m, N (B i m ω)
  let w (i : R) := (ζ ^ 4) ^ max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2))
  have hB (i : R) (m : ℕ) : AEMeasurable (fun ω => N (B i m ω)) I.P := by
    by_cases hi : i ∈ s m
    · simpa only [B, ite_eq_left hi] using (hBand m i hi).1
    · simpa only [B, ite_eq_right hi, h0] using aemeasurable_const (b := (0 : ℝ≥0∞))
  have hU (i : R) (p : ℝ) (hp : 2 ≤ p) : eLpNorm (U i) (ofReal p) I.P ≤
      5 * (ofReal (C * p ^ (1 / 2 : ℝ)) * w i) := by
    refine (eLpNorm_iSup_le_of_dyadic_cutoff_plateau (one_le_ofReal.2 (by linarith)) (M i)
      (fun m ω => N (B i m ω)) (hB i) ?_ (fun m hm => ae_of_all _ fun ω =>
        congrArg N (hPlat i m hm ω)) ?_).2
    · intro m hm
      have hi : i ∉ s m := fun h => by
        have hs : M i ≤ m + 1 := ((last_mem_high_bands hθ m i).1 h).1
        omega
      exact ae_of_all _ fun ω => by simp only [B, ite_eq_right hi, h0, Pi.zero_apply]
    · intro m
      by_cases hi : i ∈ s m
      · simpa only [B, ite_eq_left hi] using (hBand m i hi).2 p hp
      · simp only [B, ite_eq_right hi, h0, ← Pi.zero_def, eLpNorm_zero, zero_le]
  let f (i : R) : ℕ × ℕ × ℕ × ℕ := (i.1.1.1, i.1.1.2, i.2.1, i.2.2)
  have hf : Function.Injective f := by
    intro a b h
    have hx := Prod.mk.inj h
    exact Prod.ext (Subtype.ext (Prod.ext hx.1 (Prod.mk.inj hx.2).1)) (Prod.mk.inj hx.2).2
  let G (v : ℕ × ℕ × ℕ × ℕ) (ω : Ω) :=
    if h : v ∈ range f then U (Classical.choose h) ω else 0
  have hG (v : ℕ × ℕ × ℕ × ℕ) : AEMeasurable (G v) I.P := by
    by_cases h : v ∈ range f
    · simpa only [G, dite_eq_left h] using AEMeasurable.iSup (hB (Classical.choose h))
    · simpa only [G, dite_eq_right h] using aemeasurable_const (b := (0 : ℝ≥0∞))
  have hFG (i : R) (ω : Ω) : G (f i) ω = U i ω := by
    let h : f i ∈ range f := ⟨i, rfl⟩
    rw [show G (f i) ω = U (Classical.choose h) ω from dite_eq_left h]
    rw [hf (Classical.choose_spec h)]
  let D := ((1 - ζ)⁻¹ ^ (4 : ℕ))
  have hDt : D ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hζ).ne')
  have hC₀ : 0 ≤ 5 * D.toReal * C := by positivity
  have hMom : Moment I.P (fun ω => ∑' i, U i ω) 1 (5 * D.toReal * C) := by
    refine ⟨AEMeasurable.tsum fun i => AEMeasurable.iSup (hB i), fun p hp => ?_⟩
    have h := cutoffWick_eLpNorm_tsum_four_le (B := 5 * ofReal (C * p ^ (1 / 2 : ℝ)))
      (by linarith : 1 ≤ p) hζ G hG (fun v => ?_)
    · refine (eLpNorm_mono_enorm (g := fun ω => ∑' v, G v ω)
        (AEMeasurable.tsum fun i => AEMeasurable.iSup (hB i)).aestronglyMeasurable
        (fun ω => ?_)).trans (h.trans_eq ?_)
      · change (∑' i, U i ω) ≤ ∑' v, G v ω
        calc
          _ = ∑' i, G (f i) ω := tsum_congr fun i => (hFG i ω).symm
          _ ≤ _ := tsum_comp_le_tsum_of_injective hf (fun v => G v ω)
      · simp only [Nat.cast_one]
        change 5 * ofReal (C * p ^ (1 / 2 : ℝ)) * D =
          ofReal ((5 * D.toReal * C) * p ^ (1 / 2 : ℝ))
        nth_rw 1 [← ofReal_toReal hDt]
        rw [show (5 : ℝ≥0∞) = ofReal 5 by norm_num,
          ← ofReal_mul (by norm_num : 0 ≤ (5 : ℝ)), ← ofReal_mul (by positivity)]
        congr 1
        ring
    · by_cases h : v ∈ range f
      · obtain ⟨i, rfl⟩ := h
        rw [show G (f i) = U i from funext (hFG i), mul_assoc]
        exact hU i p hp
      · simp only [G, dite_eq_right h, ← Pi.zero_def, eLpNorm_zero, zero_le]
  have hSum (ω : Ω) (m : ℕ) :
      (∑ i ∈ s m, B i m ω) = cutoffLastHighSum I ϰ Q k l ω m := by
    funext t x
    simp only [Finset.sum_apply, cutoffLastHighSum]
    exact Finset.sum_congr rfl fun i hi => congrFun (congrFun (ite_eq_left hi) t) x
  have hh := last_control_of_summable_plateau N h0 hAdd hSub s B
    (fun _ _ hi _ => ite_eq_right hi) (fun i => ⟨M i + 3, fun _ hm => hPlat i _ hm⟩)
    (fun m => (hMeas m).congr (ae_of_all _ fun ω => congrArg N (hSum ω m).symm)) hC₀ hMom
  rwa [show (fun ω m => ∑ i ∈ s m, B i m ω) = cutoffLastHighSum I ϰ Q k l from funext₂ hSum] at hh

/-- Internal. The outside covariance scale combines with the surviving linear
bandwidth gain to decay in all four frequencies on the large-inner side. -/
theorem cutoffLast_largeInner_outside_gain {K L M N a g : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hga : g * (a / 2) ≤ 1)
    (hLK : L ≤ 16 * K) (hLN : L ≤ 16 * N) (hHigh : (min K N) ^ g ≤ M) :
    let H := max K (max L N)
    let b := g * (a / 2)
    M ^ (-a) * (L / H) ≤ (16 : ℝ) ^ b * (max M H) ^ (-b) := by
  intro H b
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hH : 0 < H := zero_lt_one.trans_le (hK.trans (le_max_left _ _))
  have hLH : L ≤ H := (le_max_left L N).trans (le_max_right K _)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hLKN : L / 16 ≤ min K N := le_min
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by linarith))
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by linarith))
  have hP : (L / 16) ^ g ≤ M :=
    (Real.rpow_le_rpow (by positivity) hLKN hg).trans hHigh
  have haHalf : -(a / 2) ≤ 0 := by linarith
  have hR := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos
    (by positivity : 0 < L / 16) g) hP haHalf
  have hR' : M ^ (-(a / 2)) ≤ (16 : ℝ) ^ b * L ^ (-b) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ L / 16), mul_neg,
      Real.div_rpow hL₀.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
      div_inv_eq_mul] at hR
    exact hR.trans_eq (mul_comm _ _)
  have hHalf : M ^ (-(a / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith)
  have hBound : M ^ (-(a / 2)) * (L / H) ≤ (16 : ℝ) ^ b * H ^ (-b) := by
    calc
      _ ≤ (16 : ℝ) ^ b * L ^ (-b) * (L / H) :=
        mul_le_mul_of_nonneg_right hR' (by positivity)
      _ = (16 : ℝ) ^ b * L ^ (1 - b) / H := by
        rw [sub_eq_add_neg, Real.rpow_add hL₀, Real.rpow_one]
        ring
      _ ≤ (16 : ℝ) ^ b * H ^ (1 - b) / H :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hL₀.le hLH (sub_nonneg.mpr hga)) (by positivity)) hH.le
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_one]
        field_simp
  have hSplit : M ^ (-a) = M ^ (-(a / 2)) * M ^ (-(a / 2)) := by
    rw [← Real.rpow_add hM₀]
    congr 1
    ring
  by_cases hMH : M ≤ H
  · rw [max_eq_right hMH, hSplit, mul_assoc]
    calc
      _ ≤ 1 * (M ^ (-(a / 2)) * (L / H)) :=
        mul_le_mul_of_nonneg_right hHalf (by positivity)
      _ ≤ _ := by simpa only [one_mul] using hBound
  · rw [max_eq_left (le_of_not_ge hMH), hSplit, mul_assoc]
    have hMb : M ^ (-(a / 2)) ≤ M ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_le hM (by
        dsimp only [b]
        linarith [mul_le_mul_of_nonneg_right hg₁ (by positivity : 0 ≤ a / 2)])
    have hLdiv : L / H ≤ 1 := div_le_one_of_le₀ hLH hH.le
    have hb16 : 1 ≤ (16 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb
    calc
      _ ≤ M ^ (-b) * (1 * 1) := mul_le_mul hMb
        (mul_le_mul hHalf hLdiv (by positivity) zero_le_one) (by positivity) (by positivity)
      _ ≤ _ := by
        simpa only [one_mul, mul_one] using
          mul_le_mul_of_nonneg_right hb16 (Real.rpow_nonneg hM₀.le (-b))

end YangMillsGlobal.Proofs.CutoffEnhancement

end
