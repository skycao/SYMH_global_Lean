/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import YangMillsGlobal.Stochastic.CylindricalThirdChaosBounds
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import YangMillsGlobal.Stochastic.CutoffVarianceDefectTwo
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
import YangMillsGlobal.Stochastic.CylindricalNoiseSpaceTimeIntegral
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.LocalTheory.SolutionNorms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Centered cutoff cubic power and its variance-defect decomposition -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "E₂" => E ⊗[ℝ] E
local notation "E₃" => (E ⊗[ℝ] E) ⊗[ℝ] E

noncomputable local instance {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : NormedSpace ℝ (A ⊗[ℝ] B) :=
  (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace

local instance {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : ContinuousSMul ℝ (A ⊗[ℝ] B) :=
  haveI := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := A ⊗[ℝ] B)
  IsBoundedSMul.continuousSMul

private noncomputable def cubicRotate : E₃ ≃ₗ[ℝ] E₃ :=
  (TensorProduct.comm ℝ E₂ E).trans (TensorProduct.assoc ℝ E E E).symm

/-- Internal. Insert the remaining vector in each of the three slots of a paired tensor. -/
@[expose] noncomputable def cutoffCubicContraction : E₂ →L[ℝ] E →L[ℝ] E₃ :=
  let J := LinearMap.id + (TensorProduct.rightComm ℝ E E E).toLinearMap +
    ((TensorProduct.comm ℝ E₂ E).trans (TensorProduct.assoc ℝ E E E).symm).toLinearMap
  ((TensorProduct.mk ℝ E₂ E).compr₂ J).toContinuousBilinearMap

private theorem cutoffCubicContraction_apply (A : E₂) (u : E) :
    cutoffCubicContraction A u = A ⊗ₜ[ℝ] u +
      TensorProduct.rightComm ℝ E E E (A ⊗ₜ[ℝ] u) + cubicRotate (A ⊗ₜ[ℝ] u) := rfl

private theorem cutoffCubicContraction_covariance (u : E) :
    cutoffCubicContraction (InnerProductSpace.canonicalCovariantTensor E) u =
      ∑ a, ((stdOrthonormalBasis ℝ E a ⊗ₜ[ℝ] stdOrthonormalBasis ℝ E a) ⊗ₜ[ℝ] u +
        (stdOrthonormalBasis ℝ E a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] stdOrthonormalBasis ℝ E a +
        (u ⊗ₜ[ℝ] stdOrthonormalBasis ℝ E a) ⊗ₜ[ℝ] stdOrthonormalBasis ℝ E a) := by
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum E (stdOrthonormalBasis ℝ E),
    map_sum, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [cutoffCubicContraction_apply, cubicRotate]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Internal. The cubic Wick tensor uses the three actual pair expectations. -/
@[expose] noncomputable def cutoffWickTensorThree (P : Measure Ω) (f g h : Ω → E)
    (ω : Ω) : E₃ :=
  ((f ω ⊗ₜ[ℝ] g ω) ⊗ₜ[ℝ] h ω) -
    ((∫ η, f η ⊗ₜ[ℝ] g η ∂P) ⊗ₜ[ℝ] h ω) -
    TensorProduct.rightComm ℝ E E E ((∫ η, f η ⊗ₜ[ℝ] h η ∂P) ⊗ₜ[ℝ] g ω) -
    (TensorProduct.assoc ℝ E E E).symm
      (TensorProduct.comm ℝ E₂ E ((∫ η, g η ⊗ₜ[ℝ] h η ∂P) ⊗ₜ[ℝ] f ω))

omit [FiniteDimensional ℝ E] in
private theorem cutoffWickTensorThree_congr {P : Measure Ω}
    {f g h f' g' h' : Ω → E} {ω : Ω}
    (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') (hh : h =ᵐ[P] h')
    (hfω : f ω = f' ω) (hgω : g ω = g' ω) (hhω : h ω = h' ω) :
    cutoffWickTensorThree P f g h ω = cutoffWickTensorThree P f' g' h' ω := by
  have hp {u v u' v' : Ω → E} (hu : u =ᵐ[P] u') (hv : v =ᵐ[P] v') :
      (∫ η, u η ⊗ₜ[ℝ] v η ∂P) = ∫ η, u' η ⊗ₜ[ℝ] v' η ∂P := by
    apply integral_congr_ae
    filter_upwards [hu, hv] with η h₁ h₂
    rw [h₁, h₂]
  simp only [cutoffWickTensorThree, hfω, hgω, hhω, hp hf hg, hp hf hh, hp hg hh]

private theorem cutoffWickTensorThree_diagonal (P : Measure Ω) (f : Ω → E) (ω : Ω) :
    cutoffWickTensorThree P f f f ω =
      ((f ω ⊗ₜ[ℝ] f ω) ⊗ₜ[ℝ] f ω) -
        cutoffCubicContraction (∫ η, f η ⊗ₜ[ℝ] f η ∂P) (f ω) := by
  rw [cutoffWickTensorThree, cutoffCubicContraction_apply]
  change _ - _ - _ - cubicRotate _ = _
  abel

omit [FiniteDimensional ℝ E] in
private theorem integrable_cutoffCubic_pair {P : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω ⊗ₜ[ℝ] g ω) P := by
  rw [← memLp_one_iff_integrable]
  exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1 hf hg TensorProduct.continuous_tmul
    (.of_forall fun _ => by simp)

section Data

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

private noncomputable def cutoffCubicPolynomial (σ : ℝ) (u : Y) : Y₃ :=
  (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u - σ • cutoffCubicContraction (noiseCovarianceTensor 𝔤 V) u

private theorem continuous_cutoffCubicPolynomial (σ : ℝ) :
    Continuous (cutoffCubicPolynomial (𝔤 := 𝔤) (V := V) σ) := by
  exact (TensorProduct.continuous_tmul.comp ((TensorProduct.continuous_tmul.comp
    (continuous_id.prodMk continuous_id)).prodMk continuous_id)).sub
      ((cutoffCubicContraction (noiseCovarianceTensor 𝔤 V)).continuous.const_smul σ)

private theorem cutoffPowerThree_eq_polynomial (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    (I.D ϰ ω m).powerThree t x =
      cutoffCubicPolynomial (sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹)) (I.L ω m t x) := by
  have hsum : I.L ω m t x =
      ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hρ ϰ ω m j t x).symm
  rw [cutoffCubicPolynomial, noiseCovarianceTensor, cutoffCubicContraction_covariance, hsum]
  rfl

/-- Internal. The frozen cubic is the centered Wick tensor plus the three insertions
of the same variance defect that occurs in the quadratic power. -/
theorem cutoffPowerThree_eq_wick_add_varianceDefect (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (ω : Ω) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T)
    (x : Torus2) :
    (I.D ϰ ω m).powerThree t x =
      cutoffWickTensorThree I.P (fun η => I.L η m t x) (fun η => I.L η m t x)
        (fun η => I.L η m t x) ω +
      cutoffCubicContraction (varianceDefect I ϰ m t x) (I.L ω m t x) := by
  rw [cutoffPowerThree_eq_polynomial I hχ hI.2.2.2.1, cutoffCubicPolynomial,
    cutoffWickTensorThree_diagonal,
    varianceDefect_eq_integral_linearSum I hχ hT₀ hκ hκ₁ hI m ht x, map_sub, map_smul]
  simp only [sub_apply, smul_apply]
  abel

end Data

private theorem inner_cutoffWickTensorThree {P : Measure Ω} {f g h : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (a b c : E) (ω : Ω) :
    inner ℝ ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c) (cutoffWickTensorThree P f g h ω) =
      wickCubic (inner ℝ a (f ω)) (inner ℝ b (g ω)) (inner ℝ c (h ω))
        (∫ η, inner ℝ a (f η) * inner ℝ b (g η) ∂P)
        (∫ η, inner ℝ a (f η) * inner ℝ c (h η) ∂P)
        (∫ η, inner ℝ b (g η) * inner ℝ c (h η) ∂P) := by
  have pair {u v : Ω → E} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (d e : E) :
      inner ℝ (d ⊗ₜ[ℝ] e) (∫ η, u η ⊗ₜ[ℝ] v η ∂P) =
        ∫ η, inner ℝ d (u η) * inner ℝ e (v η) ∂P := by
    change innerSL ℝ (d ⊗ₜ[ℝ] e) _ = _
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_cutoffCubic_pair hu hv)]
    simp only [innerSL_apply_apply, TensorProduct.inner_tmul]
  have swap (A : E₂) (v : E) :
      inner ℝ ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c) (TensorProduct.rightComm ℝ E E E (A ⊗ₜ[ℝ] v)) =
        inner ℝ (a ⊗ₜ[ℝ] c) A * inner ℝ b v := by
    induction A using TensorProduct.inductionOn with
    | tmul u w => simp only [TensorProduct.rightComm_tmul, TensorProduct.inner_tmul]; ring
    | add A B hA hB =>
      rw [TensorProduct.add_tmul, map_add, inner_add_right (𝕜 := ℝ) (E := E₃),
        hA, hB, inner_add_right (𝕜 := ℝ) (E := E₂), add_mul]
  have rotate (A : E₂) (v : E) :
      inner ℝ ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c) (cubicRotate (A ⊗ₜ[ℝ] v)) =
        inner ℝ (b ⊗ₜ[ℝ] c) A * inner ℝ a v := by
    induction A using TensorProduct.inductionOn with
    | tmul u w => simp [cubicRotate, TensorProduct.inner_tmul]; ring
    | add A B hA hB =>
      rw [TensorProduct.add_tmul, map_add, inner_add_right (𝕜 := ℝ) (E := E₃),
        hA, hB, inner_add_right (𝕜 := ℝ) (E := E₂), add_mul]
  change inner ℝ _ (_ - _ - _ - cubicRotate _) = _
  simp only [inner_sub_right (𝕜 := ℝ) (E := E₃), swap, rotate, TensorProduct.inner_tmul,
    pair hf hg, pair hf hh, pair hg hh]
  unfold wickCubic
  ring

section Chaos

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

local notation "Row" => cylindricalIntervalClosure E

private theorem cutoffCubic_inner_pairings (hW : IsCylindricalWiener 𝓕 P W)
    (f g h a b c : Row) :
    inner ℝ (wickCubicLp hW f g h) (wickCubicLp hW a b c) =
      inner ℝ f a * inner ℝ g b * inner ℝ h c + inner ℝ f a * inner ℝ g c * inner ℝ h b +
      inner ℝ f b * inner ℝ g a * inner ℝ h c + inner ℝ f b * inner ℝ g c * inner ℝ h a +
      inner ℝ f c * inner ℝ g a * inner ℝ h b + inner ℝ f c * inner ℝ g b * inner ℝ h a := by
  refine Eq.trans ?_
    (hW.integral_wickCubic_mul_wickCubic_cylindricalIntegration f g h a b c)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_wickCubicLp hW f g h, ae_wickCubicLp hW a b c] with ω h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem cutoffCubic_norm_le (hW : IsCylindricalWiener 𝓕 P W)
    (f g h : Row) {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) (hg : ‖g‖ ≤ B) (hh : ‖h‖ ≤ B) :
    ‖wickCubicLp hW f g h‖ ≤ Real.sqrt 6 * B ^ 3 := by
  have term (a b c d e i : Row) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B)
      (hd : ‖d‖ ≤ B) (he : ‖e‖ ≤ B) (hi : ‖i‖ ≤ B) :
      inner ℝ a d * inner ℝ b e * inner ℝ c i ≤ B ^ 6 := by
    calc
      _ ≤ |inner ℝ a d * inner ℝ b e * inner ℝ c i| := le_abs_self _
      _ ≤ (B * B) * (B * B) * (B * B) := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← real_inner_self_eq_norm_sq, cutoffCubic_inner_pairings, mul_pow, Real.sq_sqrt (by norm_num)]
  have h₁ := term f g h f g h hf hg hh hf hg hh
  have h₂ := term f g h f h g hf hg hh hf hh hg
  have h₃ := term f g h g f h hf hg hh hg hf hh
  have h₄ := term f g h g h f hf hg hh hg hh hf
  have h₅ := term f g h h f g hf hg hh hh hf hg
  have h₆ := term f g h h g f hf hg hh hh hg hf
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, show (B ^ 3) ^ 2 = B ^ 6 by ring]

private theorem continuousOn_cutoffCubicLp (hW : IsCylindricalWiener 𝓕 P W)
    {s : Set ℝ} {f g h : ℝ → Row} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hh : ContinuousOn h s) : ContinuousOn (fun t => wickCubicLp hW (f t) (g t) (h t)) s := by
  let X (t : ℝ) := wickCubicLp hW (f t) (g t) (h t)
  have hc {u : ℝ → Row} (hu : ContinuousOn u s) {v : ℝ → Row} (hv : ContinuousOn v s) :
      ContinuousOn (fun p : ℝ × ℝ => inner ℝ (u p.1) (v p.2)) (s ×ˢ s) :=
    (hu.comp (s := s ×ˢ s) continuous_fst.continuousOn fun _ hp => hp.1).inner
      (hv.comp (s := s ×ˢ s) continuous_snd.continuousOn fun _ hp => hp.2)
  have hXX : ContinuousOn (fun p : ℝ × ℝ => inner ℝ (X p.1) (X p.2)) (s ×ˢ s) := by
    simp only [X, cutoffCubic_inner_pairings]
    exact ((((((hc hf hf).mul (hc hg hg)).mul (hc hh hh)).add
      (((hc hf hf).mul (hc hg hh)).mul (hc hh hg))).add
      (((hc hf hg).mul (hc hg hf)).mul (hc hh hh))).add
      (((hc hf hg).mul (hc hg hh)).mul (hc hh hf))).add
      (((hc hf hh).mul (hc hg hf)).mul (hc hh hg)) |>.add
      (((hc hf hh).mul (hc hg hg)).mul (hc hh hf))
  intro t ht
  have hd := hXX.comp (continuous_id.prodMk continuous_id).continuousOn
    (fun _ hu => ⟨hu, hu⟩)
  have hm := hXX.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hu => ⟨hu, ht⟩)
  have hs : ContinuousOn (fun u => ‖X u - X t‖ ^ 2) s := by
    refine ((hd.sub ((continuousOn_const (c := (2 : ℝ))).mul hm)).add
      (continuousOn_const (c := inner ℝ (X t) (X t)))).congr ?_
    intro u _
    simp only [Function.comp_def, norm_sub_sq_real, real_inner_self_eq_norm_sq, id_eq,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hn := Real.continuous_sqrt.comp_continuousOn hs
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hn
  have htend := hn t ht
  change Tendsto (fun u => ‖X u - X t‖) (𝓝[s] t) (𝓝 ‖X t - X t‖) at htend
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_self, norm_zero] using htend)

/-- Internal. A lag-orthogonal third-chaos section has a cubic moment bound for its
samplewise interval integral, with the covariance overlap retained. -/
theorem cutoffCubic_interval_moment (hW : IsCylindricalWiener 𝓕 P W)
    {a b R B : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {V : ℝ → Lp ℝ 2 P} (hV : IntegrableOn V (Ioc a b) volume)
    (hChaos : ∀ t ∈ Ioc a b, V t ∈ thirdChaos hW)
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] V t)
    (hNorm : ∀ t ∈ Ioc a b, ‖V t‖ ≤ B)
    (hCov : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (V s) (V t) = 0) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
      ∀ p : ℝ, 2 ≤ p →
        MemLp (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (192 * p ^ (3 / 2 : ℝ) *
            (Real.sqrt ((b - a) * min (b - a) (2 * R)) * B)) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let U : Lp ℝ 2 P := ∫ t, V t ∂μ
  have hAE : ∀ᵐ t ∂μ, (fun ω => X (t, ω)) =ᵐ[P] V t :=
    (ae_restrict_mem measurableSet_Ioc).mono hEq
  obtain ⟨hProd, he⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hV hX hAE
  have hUE : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] U := by
    simpa only [intervalIntegral.integral_of_le hab] using he
  have hU := integral_mem_thirdChaos hW hV ((ae_restrict_mem measurableSet_Ioc).mono hChaos)
  have hSquare : ‖U‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * B ^ 2 :=
    norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR (sq_nonneg _) hV
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hNorm t ht) 2) hCov
  have hnonneg : 0 ≤ (b - a) * min (b - a) (2 * R) :=
    mul_nonneg (sub_nonneg.mpr hab) (le_min (sub_nonneg.mpr hab) (by positivity))
  have hBnd : ‖U‖ ≤ Real.sqrt ((b - a) * min (b - a) (2 * R)) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
    rwa [mul_pow, Real.sq_sqrt hnonneg]
  refine ⟨hProd.prod_left_ae.mono fun _ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h, fun p hp => ?_⟩
  have hMoment := (eLpNorm_le_of_mem_thirdChaos hW hU hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBnd (by positivity)))
  rw [← eLpNorm_congr_ae hUE] at hMoment
  exact ⟨memLp_iff.2 (hMoment.trans_lt ENNReal.ofReal_lt_top), hMoment⟩

end Chaos

section Bands

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

/-- Internal. The centered cubic of three undifferentiated lag bands. -/
@[expose] noncomputable def cutoffPowerThreeBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (m j k l : ℕ) (ω : Ω) (t : ℝ) (x : Torus2) : Y₃ :=
  cutoffWickTensorThree I.P
    (fun η => (I.D ϰ η m).ansatz.linear j t x)
    (fun η => (I.D ϰ η m).ansatz.linear k t x)
    (fun η => (I.D ϰ η m).ansatz.linear l t x) ω

/-- Internal. Joint versions of the centered cubic bands agree on one full-measure
event for every cutoff, triple of bands, and point of the closed slab. -/
theorem exists_joint_cutoffPowerThreeBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) :
    ∃ Q : ℕ → ℕ → ℕ → ℕ → (ℝ × Torus2) × Ω → Y₃,
      (∀ m j k l, StronglyMeasurable (Q m j k l)) ∧
      ∀ᵐ ω ∂I.P, ∀ m j k l t, t ∈ Icc 0 I.T → ∀ x,
        Q m j k l ((t, x), ω) = cutoffPowerThreeBand I ϰ m j k l ω t x := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨X, hX, hEq⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let A (m j : ℕ) (p : (ℝ × Torus2) × Ω) := X m j p.swap
  have hA (m j : ℕ) : StronglyMeasurable (A m j) :=
    (hX m j).comp_measurable measurable_swap
  let pair (m j k : ℕ) (z : ℝ × Torus2) :=
    ∫ η, A m j (z, η) ⊗ₜ[ℝ] A m k (z, η) ∂I.P
  have hPair (m j k : ℕ) : StronglyMeasurable (pair m j k) :=
    (TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((hA m j).prodMk (hA m k))).integral_prod_right'
  let swap := (TensorProduct.rightComm ℝ Y Y Y).toLinearMap.toContinuousLinearMap
  let rotate := (cubicRotate (E := Y)).toLinearMap.toContinuousLinearMap
  let Q (m j k l : ℕ) (p : (ℝ × Torus2) × Ω) :=
    cutoffWickTensorThree I.P (fun η => A m j (p.1, η))
      (fun η => A m k (p.1, η)) (fun η => A m l (p.1, η)) p.2
  refine ⟨Q, ?_, ?_⟩
  · intro m j k l
    have hp (a b c : ℕ) : StronglyMeasurable
        (fun p : (ℝ × Torus2) × Ω => pair m a b p.1 ⊗ₜ[ℝ] A m c p) :=
      TensorProduct.continuous_tmul.comp_stronglyMeasurable
        (((hPair m a b).comp_measurable measurable_fst).prodMk (hA m c))
    have hC : StronglyMeasurable
        (fun p => (A m j p ⊗ₜ[ℝ] A m k p) ⊗ₜ[ℝ] A m l p) :=
      TensorProduct.continuous_tmul.comp_stronglyMeasurable
        ((TensorProduct.continuous_tmul.comp_stronglyMeasurable
          ((hA m j).prodMk (hA m k))).prodMk (hA m l))
    exact ((hC.sub (hp j k l)).sub (swap.continuous.comp_stronglyMeasurable (hp j l k))).sub
      (rotate.continuous.comp_stronglyMeasurable (hp k l j))
  · filter_upwards [hEq] with ω hω m j k l t ht x
    have h (i : ℕ) : A m i ((t, x), ω) = (I.D ϰ ω m).ansatz.linear i t x := (hω m i).2 t ht x
    have h' (i : ℕ) : (fun η => A m i ((t, x), η)) =ᵐ[I.P]
        fun η => (I.D ϰ η m).ansatz.linear i t x :=
      hEq.mono fun _ hη => (hη m i).2 t ht x
    exact cutoffWickTensorThree_congr (h' j) (h' k) (h' l) (h j) (h k) (h l)

local notation "ιY" => Fin (Module.finrank ℝ Y)
local notation "eY" => stdOrthonormalBasis ℝ Y
local notation "width" j => (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹))

private theorem cutoffCubic_band_support (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T)
    (x : Torus2) (i : ιY) (F : cylindricalIntervalClosure Y)
    (hF : let : IsProbabilityMeasure I.P := hI.1
      (fun ω => inner ℝ (eY i) ((I.D ϰ ω m).ansatz.linear j t x)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration F) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      t - z.1 ∉ Icc 0 (width j) → (F : Lp Y 2 volume) z = 0 := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨A, hA, he⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j [] ht x
  have he' : (fun ω => inner ℝ (eY i) ((I.D ϰ ω m).ansatz.linear j t x)) =ᵐ[I.P]
      hI.2.1.cylindricalIntegration (A i) := by
    filter_upwards [he] with ω hω
    simpa only [spaceTimeDerivativeWord, hI.2.1.inner_basis_cylindricalVectorIntegral] using
      congrArg (inner ℝ (eY i)) hω
  have hFA : F = A i := hI.2.1.cylindricalIntegration.injective (Lp.ext (hF.symm.trans he'))
  rw [hFA]
  filter_upwards [hA i] with z hz hLag
  rw [hz]
  let K := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x
  change (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (cylindricalKernelRow K i) z = 0
  by_cases hz' : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · have hOut : ((2 : ℝ) ^ j) ^ 2 * (t - z.1) ∉ Icc (1 / 16 : ℝ) 16 := by
      intro h
      have hp : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
      apply hLag
      refine ⟨nonneg_of_mul_nonneg_right ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans h.1) hp, ?_⟩
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using h.2)
    have hK : K z.1 z.2 = 0 :=
      lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem _ hχ.2.2.1 _ _ _ _ _ _ _ hOut
    rw [indicator_of_mem hz', cylindricalKernelRow_eq_adjoint, hK]
    simp
  · exact indicator_of_notMem hz' _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoffCubic_cross_orthogonal
    {f g : cylindricalIntervalClosure Y} {s t R₁ R₂ : ℝ} (hgap : R₂ < t - s)
    (hf : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s - z.1 ∉ Icc 0 R₁ → (f : Lp Y 2 volume) z = 0)
    (hg : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      t - z.1 ∉ Icc 0 R₂ → (g : Lp Y 2 volume) z = 0) :
    inner ℝ f g = 0 := by
  change inner ℝ (f : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (g : Lp Y 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hf, hg] with z hzf hzg
  by_cases hz : s < z.1
  · rw [hzf (fun h => (sub_neg.2 hz).not_ge h.1), inner_zero_left]
  · rw [hzg (fun h => hgap.not_ge ((sub_le_sub_left (le_of_not_gt hz) t).trans h.2)),
      inner_zero_right]

private theorem cutoffCubic_inner_eq_zero_of_slot
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) (f g : Fin 3 → cylindricalIntervalClosure Y)
    (j : Fin 3) (hz : ∀ i, inner ℝ (f i) (g j) = 0) :
    inner ℝ (wickCubicLp hW (f 0) (f 1) (f 2)) (wickCubicLp hW (g 0) (g 1) (g 2)) = 0 := by
  rw [cutoffCubic_inner_pairings]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
    simp only [hz 0, hz 1, hz 2, zero_mul, mul_zero, add_zero]

private theorem ae_inner_cutoffPowerThreeBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) (J : Fin 3 → ℕ) (i : Fin 3 → ιY)
    (t : ℝ) (x : Torus2) (A : Fin 3 → ιY → cylindricalIntervalClosure Y)
    (he : let : IsProbabilityMeasure I.P := hI.1
      ∀ k, (fun ω => (I.D ϰ ω m).ansatz.linear (J k) t x) =ᵐ[I.P]
        hI.2.1.cylindricalVectorIntegral (A k)) :
    let : IsProbabilityMeasure I.P := hI.1
    (fun ω => inner ℝ (((eY (i 0)) ⊗ₜ[ℝ] (eY (i 1))) ⊗ₜ[ℝ] (eY (i 2)))
      (cutoffPowerThreeBand I ϰ m (J 0) (J 1) (J 2) ω t x)) =ᵐ[I.P]
      wickCubicLp hI.2.1 (A 0 (i 0)) (A 1 (i 1)) (A 2 (i 2)) := by
  let : IsProbabilityMeasure I.P := hI.1
  let hW := hI.2.1
  let U (k : Fin 3) (ω : Ω) := (I.D ϰ ω m).ansatz.linear (J k) t x
  have hm (k : Fin 3) : MemLp (U k) 2 I.P :=
    (hW.memLp_cylindricalVectorIntegral (A k)).ae_eq (he k).symm
  have hCoord (k : Fin 3) : (fun ω => inner ℝ (eY (i k)) (U k ω)) =ᵐ[I.P]
      hW.cylindricalIntegration (A k (i k)) := by
    filter_upwards [he k] with ω hω
    exact (congrArg (inner ℝ (eY (i k))) hω).trans
      (hW.inner_basis_cylindricalVectorIntegral (A k) (i k) ω)
  have hc (k l : Fin 3) : (∫ ω, inner ℝ (eY (i k)) (U k ω) *
      inner ℝ (eY (i l)) (U l ω) ∂I.P) = inner ℝ (A k (i k)) (A l (i l)) := by
    rw [← hW.integral_mul_cylindricalIntegration]
    apply integral_congr_ae
    filter_upwards [hCoord k, hCoord l] with ω hω hω'
    rw [hω, hω']
  filter_upwards [hCoord 0, hCoord 1, hCoord 2,
    ae_wickCubicLp hW (A 0 (i 0)) (A 1 (i 1)) (A 2 (i 2))] with ω h₀ h₁ h₂ hω
  change inner ℝ _ (cutoffWickTensorThree I.P (U 0) (U 1) (U 2) ω) = _
  rw [inner_cutoffWickTensorThree (hm 0) (hm 1) (hm 2), hc, hc, hc, h₀, h₁, h₂, hω]

/-- Internal. All joint projection blocks have tested cubic interval moments, with
the covariance window of the largest input band. -/
theorem exists_cutoffPowerThreeBand_tested_interval_moments (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∃ Q : ℕ → ℕ → ℕ → ℕ → (ℝ × Torus2) × Ω → Y₃,
          (∀ m j k l, StronglyMeasurable (Q m j k l)) ∧
          (∀ᵐ ω ∂I.P, ∀ m j k l t, t ∈ Icc 0 I.T → ∀ x,
            Q m j k l ((t, x), ω) = cutoffPowerThreeBand I ϰ m j k l ω t x) ∧
          ∀ (m j k l : ℕ) (x : Torus2) (i : Fin 3 → ιY) {a b : ℝ},
            0 ≤ a → a ≤ b → b ≤ I.T →
            let v := ((eY (i 0)) ⊗ₜ[ℝ] (eY (i 1))) ⊗ₜ[ℝ] (eY (i 2))
            let X (t : ℝ) (ω : Ω) := inner ℝ v (Q m j k l ((t, x), ω))
            let R := width (max j (max k l))
            (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X t ω) volume a b) ∧
              ∀ p : ℝ, 2 ≤ p →
                eLpNorm (fun ω => ∫ t in a..b, X t ω) (ENNReal.ofReal p) I.P ≤
                  ENNReal.ofReal (C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
                    Real.sqrt ((b - a) * min (b - a) (2 * R))) := by
  obtain ⟨D, hD, hRows⟩ := exists_cutoffLinear_orderZero_rows S
  refine ⟨192 * (Real.sqrt 6 * D ^ 3), by positivity, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨Q, hQ, hAgree⟩ := exists_joint_cutoffPowerThreeBand I hχ hT₀ hκ hκ₁ hI
  refine ⟨Q, hQ, hAgree, ?_⟩
  intro m j k l x i a b ha hab hb v X R
  let J : Fin 3 → ℕ := ![j, k, l]
  choose A hA he hBound _ using
    fun d : Fin 3 => hRows hχ I hC₀ hT₀ hκ hκ₁ hI m (J d) x
  let f (t : ℝ) (d : Fin 3) := A d t (i d)
  let U (t : ℝ) := wickCubicLp hI.2.1 (f t 0) (f t 1) (f t 2)
  have hC : ContinuousOn U (Icc 0 I.T) :=
    continuousOn_cutoffCubicLp hI.2.1 (hA 0 (i 0)) (hA 1 (i 1)) (hA 2 (i 2))
  have hsub : Ioc a b ⊆ Ioc 0 I.T := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
  have hInt : IntegrableOn U (Ioc a b) volume :=
    (hC.integrableOn_compact isCompact_Icc).mono_set (hsub.trans Ioc_subset_Icc_self)
  have hX : Measurable (fun z : ℝ × Ω => X z.1 z.2) :=
    ((innerSL ℝ v).continuous.comp_stronglyMeasurable ((hQ m j k l).comp_measurable
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))).measurable
  have hEq (t : ℝ) (ht : t ∈ Ioc a b) : (fun ω => X t ω) =ᵐ[I.P] U t := by
    have hte := hsub ht
    have hQA : (fun ω => X t ω) =ᵐ[I.P]
        fun ω => inner ℝ v (cutoffPowerThreeBand I ϰ m j k l ω t x) :=
      hAgree.mono (fun ω hω => congrArg (inner ℝ v)
        (hω m j k l t (Ioc_subset_Icc_self hte) x))
    exact hQA.trans (ae_inner_cutoffPowerThreeBand I hI m J i t x
      (fun d => A d t) (fun d => he d t hte))
  have hsupp (t : ℝ) (ht : t ∈ Ioc 0 I.T) (d : Fin 3) :
      ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
        t - z.1 ∉ Icc 0 (width (J d)) → (f t d : Lp Y 2 volume) z = 0 :=
    cutoffCubic_band_support I hχ hT₀ hκ hκ₁ hI m (J d) ht x (i d) (f t d)
      ((he d t ht).mono fun ω h => (congrArg (inner ℝ (eY (i d))) h).trans
        (hI.2.1.inner_basis_cylindricalVectorIntegral (A d t) (i d) ω))
  have hChoice : ∃ d : Fin 3, J d = max j (max k l) := by
    rcases max_choice j (max k l) with h | h
    · exact ⟨0, h.symm⟩
    · rcases max_choice k l with h' | h'
      · exact ⟨1, (h.trans h').symm⟩
      · exact ⟨2, (h.trans h').symm⟩
  obtain ⟨d, hd⟩ := hChoice
  have hOrdered (s t : ℝ) (hs : s ∈ Ioc a b) (ht : t ∈ Ioc a b) (hgap : R < t - s) :
      inner ℝ (U s) (U t) = 0 := by
    apply cutoffCubic_inner_eq_zero_of_slot hI.2.1 (f s) (f t) d
    intro c
    apply cutoffCubic_cross_orthogonal (R₂ := width (J d)) _ (hsupp s (hsub hs) c)
      (hsupp t (hsub ht) d)
    rw [hd]
    exact hgap
  have hZero (s : ℝ) (hs : s ∈ Ioc a b) (t : ℝ) (ht : t ∈ Ioc a b)
      (hgap : R < |t - s|) : inner ℝ (U s) (U t) = 0 := by
    rcases le_total s t with h | h
    · exact hOrdered s t hs ht (by simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hgap)
    · rw [real_inner_comm]
      exact hOrdered t s ht hs
        (by simpa only [abs_of_nonpos (sub_nonpos.2 h), neg_sub] using hgap)
  let B := D * I.T ^ (-deltaLossOf ϰ)
  have hT := hI.2.2.1.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hSample, hMoment⟩ := cutoffCubic_interval_moment hI.2.1 hab
    (show 0 ≤ R by dsimp only [R]; positivity)
    (show 0 ≤ Real.sqrt 6 * B ^ 3 by positivity) hInt
    (fun t _ => wickCubicLp_mem_thirdChaos hI.2.1 (f t 0) (f t 1) (f t 2)) hX hEq
    (fun t ht => cutoffCubic_norm_le hI.2.1 _ _ _ hB (hBound 0 t (hsub ht) _)
      (hBound 1 t (hsub ht) _) (hBound 2 t (hsub ht) _)) hZero
  refine ⟨hSample, fun p hp => (hMoment p hp).2.trans_eq ?_⟩
  congr 1
  dsimp only [B]
  ring

private theorem cubic_interval_moment_of_basis
    {H A ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace A] [Fintype ι]
    {P : Measure A} [SFinite P] {a b : ℝ} (hab : a ≤ b) (e : OrthonormalBasis ι ℝ H)
    {F : ℝ × A → H} (hF : StronglyMeasurable F) {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (hCoord : ∀ i : ι,
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => inner ℝ (e i) (F (t, ω))) volume a b) ∧
      eLpNorm (fun ω => ∫ t in a..b, inner ℝ (e i) (F (t, ω))) (ENNReal.ofReal p) P ≤ K) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => F (t, ω)) volume a b) ∧
      eLpNorm (fun ω => ∫ t in a..b, F (t, ω)) (ENNReal.ofReal p) P ≤
        (Fintype.card ι : ℝ≥0∞) * K := by
  let ℓ (i : ι) := innerSL ℝ (e i)
  have he (v : H) : (∑ i, ℓ i v • e i) = v := e.sum_repr' v
  have hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => F (t, ω)) volume a b := by
    filter_upwards [ae_all_iff.2 fun i => (hCoord i).1] with ω hw
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    have H₀ := integrable_finsetSum Finset.univ fun i _ =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hw i)).smul_const (e i)
    change IntegrableOn (fun t => ∑ i, ℓ i (F (t, ω)) • e i) (Ioc a b) volume at H₀
    simpa only [he] using H₀
  refine ⟨hInt, ?_⟩
  let v (ω : A) := ∫ t in a..b, F (t, ω)
  let u (i : ι) (ω : A) := ∫ t in a..b, ℓ i (F (t, ω))
  have hv : AEStronglyMeasurable v P := by
    simpa only [v, intervalIntegral.integral_of_le hab] using
      (hF.integral_prod_left' (μ := volume.restrict (Ioc a b))).aestronglyMeasurable
  have hd : ∀ᵐ ω ∂P, ‖v ω‖ₑ ≤ ‖(∑ i, fun ω => ‖u i ω‖ₑ) ω‖ₑ := by
    filter_upwards [hInt] with ω hw
    simp only [Finset.sum_apply, enorm_eq_self]
    have hU (i : ι) : u i ω = ℓ i (v ω) := (ℓ i).intervalIntegral_comp_comm hw
    conv_lhs => rw [← he (v ω)]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [hU, ← ofReal_norm, norm_smul, e.norm_eq_one i, mul_one, le_refl]
  calc
    _ ≤ eLpNorm (∑ i, fun ω => ‖u i ω‖ₑ) (ENNReal.ofReal p) P := eLpNorm_mono_enorm_ae hv hd
    _ ≤ ∑ i, eLpNorm (fun ω => ‖u i ω‖ₑ) (ENNReal.ofReal p) P :=
      eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hp)
    _ ≤ ∑ _ : ι, K := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : AEStronglyMeasurable (u i) P := by
        simpa only [u, intervalIntegral.integral_of_le hab] using
          (((ℓ i).continuous.comp_stronglyMeasurable hF).integral_prod_left'
            (μ := volume.restrict (Ioc a b))).aestronglyMeasurable
      rw [eLpNorm_enorm _ hu]
      exact (hCoord i).2
    _ = _ := by simp [nsmul_eq_mul]

/-- Internal. The joint tensor-valued cubic bands have interval moments with the
lag overlap of the largest of their three input scales. -/
theorem exists_cutoffPowerThreeBand_interval_moments (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∃ Q : ℕ → ℕ → ℕ → ℕ → (ℝ × Torus2) × Ω → Y₃,
          (∀ m j k l, StronglyMeasurable (Q m j k l)) ∧
          (∀ᵐ ω ∂I.P, ∀ m j k l t, t ∈ Icc 0 I.T → ∀ x,
            Q m j k l ((t, x), ω) = cutoffPowerThreeBand I ϰ m j k l ω t x) ∧
          ∀ (m j k l : ℕ) (x : Torus2) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ I.T →
            let X (t : ℝ) (ω : Ω) := Q m j k l ((t, x), ω)
            let R := width (max j (max k l))
            (∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => X t ω) volume a b) ∧
              ∀ p : ℝ, 2 ≤ p →
                eLpNorm (fun ω => ∫ t in a..b, X t ω) (ENNReal.ofReal p) I.P ≤
                  ENNReal.ofReal (C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
                    Real.sqrt ((b - a) * min (b - a) (2 * R))) := by
  obtain ⟨C, hC, h⟩ := exists_cutoffPowerThreeBand_tested_interval_moments S
  let basis := eY
  let e := (basis.tensorProduct basis).tensorProduct basis
  let D : ℝ := Fintype.card ((ιY × ιY) × ιY)
  refine ⟨(D + 1) * C, mul_pos (by positivity) hC, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨Q, hQ, hAgree, ht⟩ := h hχ I hC₀ hT₀ hκ hκ₁ hI
  refine ⟨Q, hQ, hAgree, ?_⟩
  intro m j k l x a b ha hab hb X R
  let F (p : ℝ × Ω) := X p.1 p.2
  have hF : StronglyMeasurable F := (hQ m j k l).comp_measurable
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  let B (p : ℝ) := C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
    Real.sqrt ((b - a) * min (b - a) (2 * R))
  have hBound (p : ℝ) (hp : 2 ≤ p) :=
    cubic_interval_moment_of_basis hab e hF (show 1 ≤ p by linarith)
      (K := ENNReal.ofReal (B p)) (fun i => by
        let v : Fin 3 → ιY := ![i.1.1, i.1.2, i.2]
        have h₀ : v 0 = i.1.1 := rfl
        have h₁ : v 1 = i.1.2 := rfl
        have h₂ : v 2 = i.2 := rfl
        obtain ⟨hI, hB⟩ := ht m j k l x v ha hab hb
        simpa only [e, basis, OrthonormalBasis.tensorProduct_apply', h₀, h₁, h₂, F, X, B, R]
          using And.intro hI (hB p hp))
  refine ⟨(hBound 2 le_rfl).1, fun p hp => (hBound p hp).2.trans ?_⟩
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  rw [← ENNReal.ofReal_natCast (Fintype.card ((ιY × ιY) × ιY))]
  change ENNReal.ofReal D * ENNReal.ofReal (B p) ≤ _
  rw [← ENNReal.ofReal_mul hD]
  apply ENNReal.ofReal_le_ofReal
  have hB₀ : 0 ≤ B p := by
    dsimp only [B]
    have hT := hI.2.2.1.1
    positivity
  calc
    D * B p ≤ (D + 1) * B p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB₀
    _ = _ := by dsimp only [B]; ring

end Bands

section FiniteSum

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

omit [FiniteDimensional ℝ E] in
private theorem cutoffWickTensorThree_finsetSum {P : Measure Ω} {ι : Type*}
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ j ∈ s, MemLp (f j) 2 P) (ω : Ω) :
    cutoffWickTensorThree P (∑ j ∈ s, f j) (∑ j ∈ s, f j) (∑ j ∈ s, f j) ω =
      ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, cutoffWickTensorThree P (f j) (f k) (f l) ω := by
  let c (j k : ι) : E₂ := ∫ η, f j η ⊗ₜ[ℝ] f k η ∂P
  let u := ∑ j ∈ s, f j
  have hTensor (η : Ω) : u η ⊗ₜ[ℝ] u η =
      ∑ j ∈ s, ∑ k ∈ s, f j η ⊗ₜ[ℝ] f k η := by
    rw [show u η = ∑ j ∈ s, f j η from Finset.sum_apply _ _ _,
      TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun j _ => TensorProduct.tmul_sum _ _ _
  have hPair : (∫ η, u η ⊗ₜ[ℝ] u η ∂P) =
      ∑ j ∈ s, ∑ k ∈ s, c j k := by
    simp only [hTensor]
    rw [integral_finsetSum s (fun j hj => integrable_finsetSum s fun k hk =>
      integrable_cutoffCubic_pair (hf j hj) (hf k hk))]
    exact Finset.sum_congr rfl fun j hj => integral_finsetSum s
      (fun k hk => integrable_cutoffCubic_pair (hf j hj) (hf k hk))
  have hInsert (A : ι → ι → E₂) :
      (∑ j ∈ s, ∑ k ∈ s, A j k) ⊗ₜ[ℝ] u ω =
        ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, A j k ⊗ₜ[ℝ] f l ω := by
    simp only [TensorProduct.sum_tmul]
    simp only [show u ω = ∑ j ∈ s, f j ω from Finset.sum_apply _ _ _, TensorProduct.tmul_sum]
  change cutoffWickTensorThree P u u u ω = _
  let J := TensorProduct.rightComm ℝ E E E
  let L := cubicRotate (E := E)
  let B := (∑ j ∈ s, ∑ k ∈ s, c j k) ⊗ₜ[ℝ] u ω
  have h13 : J B = ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, J (c j l ⊗ₜ[ℝ] f k ω) := by
    simp only [B, hInsert, map_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h23 : L B = ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, L (c k l ⊗ₜ[ℝ] f j ω) := by
    simp only [B, hInsert, map_sum]
    calc
      _ = ∑ j ∈ s, ∑ l ∈ s, ∑ k ∈ s, L (c j k ⊗ₜ[ℝ] f l ω) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hRaw : (u ω ⊗ₜ[ℝ] u ω) ⊗ₜ[ℝ] u ω =
      ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, (f j ω ⊗ₜ[ℝ] f k ω) ⊗ₜ[ℝ] f l ω :=
    (congrArg (fun z : E₂ => z ⊗ₜ[ℝ] u ω) (hTensor ω)).trans (hInsert _)
  rw [cutoffWickTensorThree, hPair]
  change (u ω ⊗ₜ[ℝ] u ω) ⊗ₜ[ℝ] u ω - B - J B - L B = _
  rw [hRaw, h13, h23, show B = ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, c j k ⊗ₜ[ℝ] f l ω from hInsert c]
  simp only [cutoffWickTensorThree, J, L, c, cubicRotate, LinearEquiv.trans_apply,
    Finset.sum_sub_distrib]

/-- Internal. The centered part of the frozen power is exactly the finite sum of centered
band triples over the same cap used to define the full cutoff field. -/
theorem cutoffPowerThree_wick_eq_sum_bands (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (ω : Ω) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let f (η : Ω) := I.L η m t x
    let s := cappedScales I.T (m + 1)
    cutoffWickTensorThree I.P f f f ω =
      ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, cutoffPowerThreeBand I ϰ m j k l ω t x := by
  intro f s
  let : IsProbabilityMeasure I.P := hI.1
  let g (j : ℕ) (η : Ω) := (I.D ϰ η m).ansatz.linear j t x
  have hsum : f = ∑ j ∈ s, g j := by
    funext η
    unfold f Inputs.L cutoffLinearSum linSum
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ η m j t x).symm
  rw [hsum]
  apply cutoffWickTensorThree_finsetSum
  intro j _
  obtain ⟨A, _, hA⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j [] ht x
  exact (hI.2.1.memLp_cylindricalVectorIntegral A).ae_eq
    (by simpa only [spaceTimeDerivativeWord] using hA.symm)

end FiniteSum

section Temporal

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem cubic_eLpNorm_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤)
    {P : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    eLpNorm f p P ^ p.toReal = ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem cubic_mixed_spatial_moment_le [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [SFinite P] {U : Torus2 × Ω → E} (hU : StronglyMeasurable U)
    {p r B : ℝ≥0∞} (hr₀ : r ≠ 0) (hrp : r ≤ p) (hp : p ≠ ⊤)
    (hNorm : ∀ x, eLpNorm (fun ω => U (x, ω)) p P ≤ B) :
    eLpNorm (fun ω => eLpNorm (fun x => U (x, ω)) r volume) p P ≤
      B * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  have hRight (ω : Ω) : StronglyMeasurable (fun x => U (x, ω)) :=
    hU.comp_measurable (measurable_id.prodMk measurable_const)
  have hLeft (x : Torus2) : StronglyMeasurable (fun ω => U (x, ω)) :=
    hU.comp_measurable (measurable_const.prodMk measurable_id)
  let ν : Measure Torus2 := volume
  let v := ν univ
  have hM := hU.measurable.comp measurable_swap
  have hp₀ : p ≠ 0 := ((bot_lt_iff_ne_bot.2 hr₀).trans_le hrp).ne'
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top hp hrp
  have hq := ENNReal.toReal_pos hp₀ hp
  have hδ : 0 ≤ 1 / r.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₀ hr)
      (ENNReal.toReal_mono hp hrp))
  have hMeas {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq₁ : q ≠ ⊤) :
      Measurable (fun ω => eLpNorm (fun x => U (x, ω)) q ν) := by
    have he (ω : Ω) : eLpNorm (fun x => U (x, ω)) q ν =
        (∫⁻ x, ‖U (x, ω)‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) :=
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hq₁ (hRight ω).aestronglyMeasurable
    simp_rw [he]
    exact ((hM.enorm.pow_const _).lintegral_prod_right').pow_const _
  let H (ω : Ω) := eLpNorm (fun x => U (x, ω)) p ν
  let A := v ^ (1 / r.toReal - 1 / p.toReal)
  have hH : eLpNorm H p P ≤ B * v ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hMeas hp₀ hp).aestronglyMeasurable]
    simp only [enorm_eq_self]
    have hInt : (∫⁻ ω, H ω ^ p.toReal ∂P) ≤ B ^ p.toReal * v := by
      calc
        _ = ∫⁻ ω, ∫⁻ x, ‖U (x, ω)‖ₑ ^ p.toReal ∂ν ∂P :=
          lintegral_congr fun ω => cubic_eLpNorm_rpow hp₀ hp (hRight ω).aestronglyMeasurable
        _ = ∫⁻ x, ∫⁻ ω, ‖U (x, ω)‖ₑ ^ p.toReal ∂P ∂ν :=
          lintegral_lintegral_swap (hM.enorm.pow_const _).aemeasurable
        _ ≤ ∫⁻ _x : Torus2, B ^ p.toReal ∂ν := lintegral_mono fun x => by
          rw [← cubic_eLpNorm_rpow hp₀ hp (hLeft x).aestronglyMeasurable]
          exact ENNReal.rpow_le_rpow (hNorm x) hq.le
        _ = _ := lintegral_const _
    refine (ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show p.toReal * (1 / p.toReal) = 1 by field_simp, ENNReal.rpow_one]
  calc
    _ ≤ eLpNorm (fun ω => A * H ω) p P := by
      refine eLpNorm_mono_enorm (hMeas hr₀ hr).aestronglyMeasurable fun ω => ?_
      simp only [enorm_eq_self]
      rw [mul_comm A]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp (hRight ω).aestronglyMeasurable
    _ = A * eLpNorm H p P := eLpNorm_const_mul_ennreal (hMeas hp₀ hp).aestronglyMeasurable
    _ ≤ A * (B * v ^ (1 / p.toReal)) := mul_le_mul_right hH _
    _ = _ := by
      rw [mul_comm A, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ,
        show 1 / p.toReal + (1 / r.toReal - 1 / p.toReal) = 1 / r.toReal by ring]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

/-- Internal. Temporal chaining of the cubic interval moments trades part of the
temporal regularity for a geometric decay at the largest input scale. -/
theorem exists_cutoffPowerThreeBand_timeNorm_moments (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < ϰ → ϰ ≤ 1 → kappaOf ϰ < 2 / 3 →
        I.Admissible C₀ ϰ T₀ → ∀ m j k l : ℕ,
          let κ := kappaOf ϰ
          let R := 32 * ((((2 : ℝ) ^ max j (max k l)) ^ 2)⁻¹)
          let U (ω : Ω) := timeNorm I ϰ (-3 * κ / 2) (cutoffPowerThreeBand I ϰ m j k l ω)
          AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p → rOf ϰ ≤ p → p⁻¹ < κ →
            eLpNorm U (ENNReal.ofReal p) I.P ≤
              12 * (ENNReal.ofReal (C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
                R ^ (κ / 2)) * (volume (univ : Set Torus2)) ^ (1 / rOf ϰ)) *
                (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ - p⁻¹))⁻¹ := by
  obtain ⟨C, hC, hBand⟩ := exists_cutoffPowerThreeBand_interval_moments S
  refine ⟨C, hC, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hϰ hϰ₁ hκ₁ hI m j k l κ R U
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₃ := borel Y₃
  let : BorelSpace Y₃ := ⟨rfl⟩
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ' : κ < 2 / 3 := hκ₁
  obtain ⟨Q, hQ, hAgree, hMoment⟩ :=
    hBand hχ I hC₀ hT₀ hκ (hκ₁.trans (by norm_num)) hI
  let F (t : ℝ) (x : Torus2) (ω : Ω) := Q m j k l ((t, x), ω)
  let γ := 1 - 3 * κ / 2
  let β := 1 - κ / 2
  let r := ENNReal.ofReal (rOf ϰ)
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  have hr₁ : 1 ≤ rOf ϰ := one_le_rOf hϰ hϰ₁
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 hr₁
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hγ₁ : γ < 1 := by dsimp only [γ]; linarith
  have hA : γ - 1 = -3 * κ / 2 := by dsimp only [γ]; ring
  have hGap : β - γ = κ := by dsimp only [β, γ]; ring
  have hrReal : r.toReal = rOf ϰ := ENNReal.toReal_ofReal (by linarith)
  have hF : Measurable (fun z : (ℝ × Torus2) × Ω => F z.1.1 z.1.2 z.2) :=
    (hQ m j k l).measurable
  have hInt (x : Torus2) : ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => F t x ω) volume 0 I.T :=
    (hMoment m j k l x le_rfl hT.le le_rfl).1
  let V (ω : Ω) := timeRegLrENorm I.T (γ - 1) r (fun t x => F t x ω)
  have hUV : U =ᵐ[I.P] V := hAgree.mono fun ω hω => by
    dsimp only [U, timeNorm, V]
    rw [hA]
    exact timeRegLrENorm_congr_of_neg _ (by linarith) fun t ht => funext fun x =>
      (hω m j k l t (Ioc_subset_Icc_self ht) x).symm
  refine ⟨?_, ?_⟩
  · have hN := aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁
      (show -1 < γ - 1 by linarith) (sub_neg.2 hγ₁) hr ENNReal.ofReal_ne_top hF hInt
    exact hN.aemeasurable.congr hUV.symm
  · intro p hp hrp hpGap
    let A := ENNReal.ofReal (C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * R ^ (κ / 2))
    rw [eLpNorm_congr_ae hUV]
    have hM := eLpNorm_timeRegLrENorm_le_of_interval_moments hT hT₁ hγ hγ₁
      (show 1 ≤ p by linarith) (show p⁻¹ < β - γ by rwa [hGap]) hr ENNReal.ofReal_ne_top
      hF hInt (C := A * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) ?_
    · simpa only [hGap, hrReal, A, V] using hM.2
    · intro a b ha hab hb
      let U' (z : Torus2 × Ω) := ∫ t in a..b, F t z.1 z.2
      have hU : StronglyMeasurable U' := by
        have hG : StronglyMeasurable (fun z : (Torus2 × Ω) × ℝ =>
            F z.2 z.1.1 z.1.2) :=
          (hQ m j k l).comp_measurable
            ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
              (measurable_snd.comp measurable_fst))
        simpa only [U', intervalIntegral.integral_of_le hab] using
          hG.integral_prod_right' (ν := volume.restrict (Ioc a b))
      have hB (x : Torus2) : eLpNorm (fun ω => U' (x, ω)) (ENNReal.ofReal p) I.P ≤
          A * ENNReal.ofReal ((b - a) ^ β) := by
        refine ((hMoment m j k l x ha hab hb).2 p hp).trans ?_
        have hR : 0 < R := by dsimp only [R]; positivity
        have hσ : κ / 2 ≤ 1 / 2 := by linarith
        have hx := sqrt_lag_window_rpow_le (sub_nonneg.2 hab) hR zero_lt_one
          (div_nonneg hκ.le (by norm_num)) hσ
        simp only [Real.rpow_one] at hx
        have hA : 0 ≤ C * p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3 := by positivity
        dsimp only [A]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hR' : 2 * (16 * ((((2 : ℝ) ^ max j (max k l)) ^ 2)⁻¹)) = R := by
          dsimp only [R]
          ring
        rw [hR']
        refine (mul_le_mul_of_nonneg_left hx hA).trans_eq ?_
        change _ * ((b - a) ^ β * R ^ (κ / 2)) = _
        ring
      exact (cubic_mixed_spatial_moment_le hU (ne_of_gt (zero_lt_one.trans_le hr))
        (ENNReal.ofReal_le_ofReal hrp) ENNReal.ofReal_ne_top hB).trans_eq (by ac_rfl)

end Temporal

section Measurability

private theorem continuousOn_Icc_of_early_zero {H : Type*} [TopologicalSpace H] [Zero H]
    {T d : ℝ} {f : ℝ → H} (hd : 0 < d) (hf : ContinuousOn f (Ioc 0 T))
    (hz : ∀ t < d, f t = 0) : ContinuousOn f (Icc 0 T) := by
  intro t ht
  by_cases ht₀ : 0 < t
  · apply (hf t ⟨ht₀, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀), self_mem_nhdsWithin]
      with u hu hu'
    exact ⟨hu, hu'.2⟩
  · have htd := (le_of_not_gt ht₀).trans_lt hd
    have hzero : ContinuousOn f (Iio d) :=
      (continuousOn_const (c := (0 : H))).congr hz
    exact (hzero t htd).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htd))

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

private theorem cutoffCubic_linearBand_eq_zero_of_early
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) (m j : ℕ) {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear j t x = 0 := by
  rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs]
  have hc := cutoffLinearBlock_eq_zero_of_early I.q (fun t => noiseConn (I.W ω t))
    (χ := χ) hρ m j ht x
  have hh := cutoffLinearBlock_eq_zero_of_early I.p (fun t => noiseHiggs (I.W ω t))
    (χ := χ) hρ m j ht x
  rw [hc, hh, map_zero, map_zero, add_zero]

private theorem cutoffCubic_linearBand_continuousOn_time
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) (m j : ℕ) (x : Torus2)
    (hSmooth : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear j)) :
    ContinuousOn (fun t => (I.D ϰ ω m).ansatz.linear j t x) (Icc 0 I.T) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let f (t : ℝ) := (I.D ϰ ω m).ansatz.linear j t (torusProj ξ)
  let g (t : ℝ) : ℝ × (Fin 2 → ℝ) := (t, ξ)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hG : ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => (I.D ϰ ω m).ansatz.linear j z.1 (torusProj z.2))
      (Ioc 0 I.T ×ˢ univ) := hSmooth.continuousOn
  have hp : ContinuousOn f (Ioc 0 I.T) :=
    hG.comp (f := g) hg.continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
  exact continuousOn_Icc_of_early_zero (d := (((2 : ℝ) ^ m)⁻¹) ^ 2)
    (by positivity) hp (fun t ht =>
      cutoffCubic_linearBand_eq_zero_of_early I hχ hρ ϰ ω m j ht.le (torusProj ξ))

/-- Internal. The temporal norm of the frozen cubic is a.e. measurable at each cutoff. -/
theorem cutoffPowerThree_timeNorm_aemeasurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hϰ : 0 < ϰ) (hϰ₁ : ϰ ≤ 1)
    (hκ : kappaOf ϰ < 2 / 3) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    AEMeasurable (fun ω => timeNorm I ϰ (-3 * kappaOf ϰ / 2) ((I.D ϰ ω m).powerThree))
      I.P := by
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₃ := borel Y₃
  let : BorelSpace Y₃ := ⟨rfl⟩
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  obtain ⟨X, hX, he⟩ :=
    ae_cutoffLinearRealizations I hχ hT₀ hκ₀ (hκ.trans (by norm_num)) hI
  let σ := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹)
  let s := cappedScales I.T (m + 1)
  let L (z : (ℝ × Torus2) × Ω) := ∑ j ∈ s, X m j z.swap
  let Q (t : ℝ) (x : Torus2) (ω : Ω) := cutoffCubicPolynomial σ (L ((t, x), ω))
  have hL : StronglyMeasurable L := Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (hX m j).comp_measurable measurable_swap
  have hQ : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) :=
    (continuous_cutoffCubicPolynomial σ).comp_stronglyMeasurable hL
  have hE : ∀ᵐ ω ∂I.P, ∀ t ∈ Icc 0 I.T, ∀ x, Q t x ω = (I.D ϰ ω m).powerThree t x := by
    filter_upwards [he] with ω hω t ht x
    rw [cutoffPowerThree_eq_polynomial I hχ hI.2.2.2.1]
    apply congrArg (cutoffCubicPolynomial σ)
    unfold L Inputs.L cutoffLinearSum linSum
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((hω m j).2 t ht x).trans (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j t x)
  have hInt (x : Torus2) : ∀ᵐ ω ∂I.P,
      IntervalIntegrable (fun t => Q t x ω) volume 0 I.T := by
    filter_upwards [he, hE] with ω hω hEω
    have hC : ContinuousOn (fun t => I.L ω m t x) (Icc 0 I.T) := by
      have hsum (t : ℝ) : I.L ω m t x =
          ∑ j ∈ s, (I.D ϰ ω m).ansatz.linear j t x := by
        unfold Inputs.L cutoffLinearSum linSum
        exact Finset.sum_congr rfl fun j _ =>
          (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j t x).symm
      exact (continuousOn_finsetSum _ fun j _ => cutoffCubic_linearBand_continuousOn_time I hχ
        hI.2.2.2.1 ϰ ω m j x (hω m j).1).congr (fun t _ => hsum t)
    apply ContinuousOn.intervalIntegrable_of_Icc hI.2.2.1.1.le
    exact ((continuous_cutoffCubicPolynomial σ).comp_continuousOn hC).congr (fun t ht =>
      (hEω t ht x).trans (cutoffPowerThree_eq_polynomial I hχ hI.2.2.2.1 ϰ ω m t x))
  let a := -3 * kappaOf ϰ / 2
  have ha : a < 0 := by dsimp only [a]; linarith
  have ha₁ : -1 < a := by dsimp only [a]; linarith
  have hN := aestronglyMeasurable_timeRegLrENorm_of_joint (P := I.P) (a := a) hI.2.2.1.1
    (hI.2.2.1.2.trans (hT₀.trans (by norm_num))) ha₁ ha
    (ENNReal.one_le_ofReal.2 (one_le_rOf hϰ hϰ₁)) ENNReal.ofReal_ne_top hQ.measurable hInt
  apply hN.aemeasurable.congr
  filter_upwards [hE] with ω hω
  exact timeRegLrENorm_congr_of_neg _ ha fun t ht => funext fun x =>
    hω t (Ioc_subset_Icc_self ht) x

end Measurability

section Plateau

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem cutoffCubic_zero_slot (P : Measure Ω) (f g : Ω → E) (ω : Ω) :
    cutoffWickTensorThree P 0 f g ω = 0 ∧ cutoffWickTensorThree P f 0 g ω = 0 ∧
      cutoffWickTensorThree P f g 0 ω = 0 := by
  simp [cutoffWickTensorThree]

/-- Internal. The centered cubic vanishes when its largest band exceeds the cutoff cap. -/
theorem cutoffPowerThreeBand_eq_zero_above_cap (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (m j k l : ℕ) (hcap : m + 2 ≤ max j (max k l))
    (ω : Ω) (t : ℝ) (x : Torus2) :
    cutoffPowerThreeBand I ϰ m j k l ω t x = 0 := by
  let f (i : ℕ) (η : Ω) := (I.D ϰ η m).ansatz.linear i t x
  have hz (i : ℕ) (hi : m + 2 ≤ i) : f i = 0 := by
    funext η
    change (I.D ϰ η m).ansatz.linear i t x = 0
    rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs]
    have hc := cutoffLinearBlock_eq_zero_above_cap I.q (fun t => noiseConn (I.W η t)) hχ hρ hi t x
    have hh := cutoffLinearBlock_eq_zero_above_cap I.p (fun t => noiseHiggs (I.W η t)) hχ hρ hi t x
    rw [hc, hh, map_zero, map_zero, add_zero]
  change cutoffWickTensorThree I.P (f j) (f k) (f l) ω = 0
  rcases le_max_iff.1 hcap with hj | hkl
  · rw [hz j hj]
    exact (cutoffCubic_zero_slot I.P (f k) (f l) ω).1
  · rcases le_max_iff.1 hkl with hk | hl
    · rw [hz k hk]
      exact (cutoffCubic_zero_slot I.P (f j) (f l) ω).2.1
    · rw [hz l hl]
      exact (cutoffCubic_zero_slot I.P (f j) (f k) ω).2.2

/-- Internal. The centered cubic band is constant once all three inputs are on
their fine-cutoff plateaus. -/
theorem cutoffPowerThreeBand_eq_of_plateau (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (m n j k l : ℕ) (hm : max j (max k l) + 3 ≤ m)
    (hn : max j (max k l) + 3 ≤ n) (ω : Ω) (t : ℝ) (x : Torus2) :
    cutoffPowerThreeBand I ϰ m j k l ω t x = cutoffPowerThreeBand I ϰ n j k l ω t x := by
  have h (i : ℕ) (hi : i ≤ max j (max k l)) :
      (fun η => (I.D ϰ η m).ansatz.linear i t x) =
        fun η => (I.D ϰ η n).ansatz.linear i t x := by
    funext η
    have hm' := (Nat.add_le_add_right hi 3).trans hm
    have hn' := (Nat.add_le_add_right hi 3).trans hn
    simp only [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ hm',
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ hn']
  simp only [cutoffPowerThreeBand, h j (le_max_left _ _),
    h k ((le_max_left _ _).trans (le_max_right _ _)),
    h l ((le_max_right _ _).trans (le_max_right _ _))]

end Plateau

section CenteredControl

private theorem cubic_eLpNorm_tsum_triples_le {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (U : (ℕ × ℕ × ℕ) → Ω → ℝ≥0∞) (D : (ℕ × ℕ × ℕ) → ℝ≥0∞)
    (hU : ∀ i, AEMeasurable (U i) P)
    (hD : ∀ i, eLpNorm (U i) (ENNReal.ofReal p) P ≤ D i) :
    eLpNorm (fun ω => ∑' i, U i ω) (ENNReal.ofReal p) P ≤ ∑' i, D i := by
  let e : ℕ ≃ ℕ × ℕ × ℕ := Nat.pairEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv.symm)
  let V (n : ℕ) := (hU (e n)).mk (U (e n))
  have hV (n : ℕ) : U (e n) =ᵐ[P] V n := (hU (e n)).ae_eq_mk
  have hEq : (fun ω => ∑' i, U i ω) =ᵐ[P] fun ω => ∑' n, V n ω := by
    filter_upwards [ae_all_iff.2 hV] with ω hw
    exact (e.tsum_eq _).symm.trans (tsum_congr hw)
  rw [eLpNorm_congr_ae hEq, ← e.tsum_eq D]
  have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
    (D := fun n _ => V n) (fun n _ => (hU (e n)).measurable_mk)
    hp (fun _ => 1) (D ∘ e) (fun _ => ENNReal.one_ne_top) (fun n _ =>
      (eLpNorm_congr_ae (hV n).symm).le.trans (hD (e n)))
  simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow,
    Function.comp_apply] using h

private theorem cubic_tsum_geometric_triples {q : ℝ≥0∞} (hq : q < 1) :
    let W (i : ℕ × ℕ × ℕ) := q ^ (i.1 + i.2.1 + i.2.2)
    (∑' i, W i) = ((1 - q)⁻¹) ^ 3 ∧ ((1 - q)⁻¹) ^ 3 ≠ ⊤ := by
  intro W
  have h := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  refine ⟨?_, ENNReal.pow_ne_top h⟩
  simp only [W, pow_add, tsum_prod', ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, ENNReal.tsum_geometric, pow_succ, pow_zero, one_mul]

private theorem cubic_band_width_factor (j : ℕ) {κ : ℝ} :
    let ζ := ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (κ / 6))
    ENNReal.ofReal ((32 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) ^ (κ / 2)) =
      ENNReal.ofReal ((32 : ℝ) ^ (κ / 2)) * (ζ ^ 6) ^ j := by
  intro ζ
  have hpow (q : ℕ) :
      ENNReal.ofReal ((((2 : ℝ) ^ q)⁻¹) ^ (κ / 2)) = (ζ ^ 3) ^ q := by
    have he : ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (κ / 2)) = ζ ^ 3 := by
      dsimp only [ζ]
      rw [← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_mul_natCast (by positivity), show κ / 6 * (3 : ℕ) = κ / 2 by norm_num; ring]
    rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity), ENNReal.ofReal_pow (by positivity), he]
  rw [Real.mul_rpow (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity),
    ← pow_mul, hpow]
  simp only [← pow_mul]
  congr 2
  omega

private theorem cubic_timeNorm_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T a : ℝ) (r : ℝ≥0∞) :
    timeRegLrENorm T a r (0 : ℝ → Torus2 → H) = 0 := by
  have h := timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → H)
  simpa only [zero_smul, enorm_zero, zero_mul] using h

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. The sum of the cutoff suprema of the centered cubic bands has cubic moments.
It is finite almost surely and retains the three linear loss factors. -/
theorem cutoffPowerThreeBand_envelope_moment (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      let U (ω : _) := ∑' i : ℕ × ℕ × ℕ, ⨆ m,
        timeNorm I ϰ (-3 * kappaOf ϰ / 2) (cutoffPowerThreeBand I ϰ m i.1 i.2.1 i.2.2 ω)
      Moment I.P U 3 (C * (I.T ^ (-deltaLossOf ϰ)) ^ 3) ∧ ∀ᵐ ω ∂I.P, U ω < ⊤) := by
  obtain ⟨D, hD, hBand⟩ := exists_cutoffPowerThreeBand_timeNorm_moments S
  unfold UniformBound
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ ≤ 1 := hϰ₁.le.trans (by norm_num)
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ₀ _
  have hκ₁ : kappaOf ϰ < 2 / 3 := by
    unfold kappaOf
    have h := pow_le_pow_of_le_one hϰ₀.le hϰ₂ (show 1 ≤ (64 : ℕ) by decide)
    rw [pow_one] at h
    exact h.trans_lt (hϰ₁.trans (by norm_num))
  let P₀ := 2 + rOf ϰ + 2 / κ
  have hr := one_le_rOf hϰ₀ hϰ₂
  have hP₀ : 2 ≤ P₀ := by dsimp only [P₀]; linarith [div_pos two_pos hκ]
  let ζ := ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (κ / 6))
  have hζ : ζ < 1 := by
    dsimp only [ζ]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  let v := (volume (univ : Set Torus2)) ^ (1 / rOf ϰ)
  let d := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 2))⁻¹
  let K := 12 * (ENNReal.ofReal (D * P₀ ^ (3 / 2 : ℝ) * (32 : ℝ) ^ (κ / 2)) * v) * d
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_ne_top _ _)
  have hd : d ≠ ⊤ := ENNReal.inv_ne_top.2
    (tsub_pos_of_lt (ENNReal.rpow_lt_one (by norm_num) (by positivity))).ne'
  have hK : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv)) hd
  let B := 5 * K * ((1 - ζ)⁻¹) ^ 3
  have hB : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) (cubic_tsum_geometric_triples hζ).2
  let C := B.toReal + 1
  have hC : B ≤ ENNReal.ofReal C := (ENNReal.ofReal_toReal hB).ge.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨1 / 128, by norm_num, C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I hI U
  let : IsProbabilityMeasure I.P := hI.1
  let Y := NoiseSpace 𝔤 V
  let N := timeNorm (F := (Y ⊗[ℝ] Y) ⊗[ℝ] Y) I ϰ (-3 * κ / 2)
  let F (i : ℕ × ℕ × ℕ) (m : ℕ) (ω : Ω) :=
    N (cutoffPowerThreeBand I ϰ m i.1 i.2.1 i.2.2 ω)
  let D' (p : ℝ) := ENNReal.ofReal (p ^ (3 / 2 : ℝ) * (I.T ^ (-deltaLossOf ϰ)) ^ 3)
  have hT := hI.2.2.1.1
  have hF (p : ℝ) (hp : 2 ≤ p) (i : ℕ × ℕ × ℕ) (m : ℕ) :
      AEMeasurable (F i m) I.P ∧ eLpNorm (F i m) (ENNReal.ofReal p) I.P ≤
        K * D' p * ζ ^ (i.1 + i.2.1 + i.2.2) := by
    let P := max P₀ p
    have hP : 2 ≤ P := hP₀.trans (le_max_left _ _)
    have hPr : rOf ϰ ≤ P := (show rOf ϰ ≤ P₀ by dsimp only [P₀]; linarith [div_pos two_pos hκ])
      |>.trans (le_max_left _ _)
    have hPκ : P⁻¹ ≤ κ / 2 := by
      have H : 2 / κ ≤ P₀ := by dsimp only [P₀]; linarith
      calc
        P⁻¹ ≤ (2 / κ)⁻¹ := inv_anti₀ (div_pos two_pos hκ) (H.trans (le_max_left _ _))
        _ = _ := inv_div _ _
    obtain ⟨hM, hLp⟩ := hBand hχ I hC₀ le_rfl hϰ₀ hϰ₂ hκ₁ hI m i.1 i.2.1 i.2.2
    refine ⟨hM, (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (le_max_right P₀ p))).trans
      ((hLp P hP hPr (hPκ.trans_lt (by linarith))).trans ?_)⟩
    have hPpow : P ^ (3 / 2 : ℝ) ≤ P₀ ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (max_le
        (le_mul_of_one_le_right (by linarith) (by linarith))
        (le_mul_of_one_le_left (by linarith) (by linarith))) (by norm_num)
    have hd' : (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ - P⁻¹))⁻¹ ≤ d := by
      apply ENNReal.inv_le_inv.2
      exact tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by linarith)) _
    have hZ : (ζ ^ 6) ^ max i.1 (max i.2.1 i.2.2) ≤ ζ ^ (i.1 + i.2.1 + i.2.2) := by
      rw [← pow_mul]
      apply pow_le_pow_right_of_le_one' hζ.le
      have h₁ := le_max_left i.1 (max i.2.1 i.2.2)
      have h₂ := (le_max_left i.2.1 i.2.2).trans (le_max_right i.1 _)
      have h₃ := (le_max_right i.2.1 i.2.2).trans (le_max_right i.1 _)
      omega
    have hM₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPpow hD.le)
      (show 0 ≤ (I.T ^ (-deltaLossOf ϰ)) ^ 3 by positivity)
    let R := 32 * ((((2 : ℝ) ^ max i.1 (max i.2.1 i.2.2)) ^ 2)⁻¹)
    let L := (I.T ^ (-deltaLossOf ϰ)) ^ 3
    let A := D * (P₀ ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ)) * L
    have hR : 0 ≤ R ^ (κ / 2) := by dsimp only [R]; positivity
    have hM₁ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM₀ hR)
    refine (mul_le_mul' (mul_le_mul_right (mul_le_mul_left hM₁ v) 12) hd').trans ?_
    have hEq : 12 * (ENNReal.ofReal (A * R ^ (κ / 2)) * v) * d =
        (K * D' p) * (ζ ^ 6) ^ max i.1 (max i.2.1 i.2.2) := by
      have hA : 0 ≤ A := by dsimp only [A, L]; positivity
      rw [ENNReal.ofReal_mul hA, show ENNReal.ofReal (R ^ (κ / 2)) =
        ENNReal.ofReal ((32 : ℝ) ^ (κ / 2)) * (ζ ^ 6) ^ max i.1 (max i.2.1 i.2.2)
          from cubic_band_width_factor _]
      have hDP : 0 ≤ D * P₀ ^ (3 / 2 : ℝ) := by positivity
      rw [show ENNReal.ofReal A = ENNReal.ofReal (D * P₀ ^ (3 / 2 : ℝ)) * D' p by
        dsimp only [D', A, L]
        rw [← ENNReal.ofReal_mul hDP]
        congr 1
        ring]
      dsimp only [K]
      rw [ENNReal.ofReal_mul hDP]
      ac_rfl
    exact hEq.le.trans (mul_le_mul_right hZ (K * D' p))
  let W (i : ℕ × ℕ × ℕ) (ω : Ω) := ⨆ m, F i m ω
  have hW (i : ℕ × ℕ × ℕ) : AEMeasurable (W i) I.P :=
    AEMeasurable.iSup fun m => (hF 2 le_rfl i m).1
  have hU : AEMeasurable U I.P := AEMeasurable.tsum hW
  have hLp (p : ℝ) (hp : 2 ≤ p) : eLpNorm U (ENNReal.ofReal p) I.P ≤ B * D' p := by
    have hp₁ : 1 ≤ p := by linarith
    let b := 5 * (K * D' p)
    have hWi (i : ℕ × ℕ × ℕ) : eLpNorm (W i) (ENNReal.ofReal p) I.P ≤
        b * ζ ^ (i.1 + i.2.1 + i.2.2) := by
      refine (eLpNorm_iSup_le_of_dyadic_cutoff_plateau
        (ENNReal.one_le_ofReal.2 hp₁) (max i.1 (max i.2.1 i.2.2))
        (F i) (fun m => (hF p hp i m).1) ?_ ?_ (fun m => (hF p hp i m).2)).2.trans_eq ?_
      · intro m hm
        exact ae_of_all _ fun ω => by
          have hz : cutoffPowerThreeBand I ϰ m i.1 i.2.1 i.2.2 ω = 0 := by
            funext t x
            exact cutoffPowerThreeBand_eq_zero_above_cap I hχ hI.2.2.2.1 ϰ
              m i.1 i.2.1 i.2.2 hm ω t x
          simp only [F, hz, N, timeNorm, cubic_timeNorm_zero, Pi.zero_apply]
      · intro m hm
        exact ae_of_all _ fun ω => by
          apply congrArg N
          funext t x
          exact cutoffPowerThreeBand_eq_of_plateau I hχ hI.2.2.2.1 ϰ m _
            i.1 i.2.1 i.2.2 hm le_rfl ω t x
      · dsimp only [b]; ac_rfl
    refine (cubic_eLpNorm_tsum_triples_le hp₁ W _ hW hWi).trans_eq ?_
    rw [ENNReal.tsum_mul_left, (cubic_tsum_geometric_triples hζ).1]
    dsimp only [B, b]
    ac_rfl
  refine ⟨⟨hU, fun p hp => ?_⟩, ?_⟩
  · refine (hLp p hp).trans ((mul_le_mul_left hC _).trans_eq ?_)
    dsimp only [D']
    rw [← ENNReal.ofReal_mul (by dsimp only [C]; positivity)]
    push_cast
    congr 1
    ring
  · have h₁ := eLpNorm_le_eLpNorm_of_exponent_le (μ := I.P) (f := U)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2)
    rw [eLpNorm_one_eq_lintegral_enorm hU.aestronglyMeasurable] at h₁
    simp only [enorm_eq_self] at h₁
    exact ae_lt_top' hU (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
      (h₁.trans (hLp 2 le_rfl)))

end CenteredControl

section CenteredAssembly

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

/-- Internal. The centered part of the full cutoff power. -/
@[expose] noncomputable def cutoffCenteredPowerThree {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    (I : Inputs S χ Ω) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₃ :=
  let f (η : Ω) := I.L η m t x
  cutoffWickTensorThree I.P f f f ω

/-- Internal. The centered cubic power has a uniform cutoff-supremum moment and
converges almost surely in the two-cutoff temporal norm. -/
theorem cutoffCenteredPowerThree_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P (cutoffCenteredPowerThree I) (timeNorm I ϰ (-3 * kappaOf ϰ / 2)) 3
        (C * (I.T ^ (-deltaLossOf ϰ)) ^ 3)) := by
  classical
  have hEnv := cutoffPowerThreeBand_envelope_moment S hχ
  unfold UniformBound at *
  filter_upwards [hEnv, eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hEnv hC₀
  filter_upwards [hEnv, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hEnv hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, hEnv⟩ := hEnv
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₃ := borel Y₃
  let : BorelSpace Y₃ := ⟨rfl⟩
  let κ := kappaOf ϰ
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ ≤ 1 := hϰ₁.le.trans (by norm_num)
  have hκ : 0 < κ := pow_pos hϰ₀ _
  have hκ₁ : κ < 2 / 3 := by
    have h := pow_le_pow_of_le_one hϰ₀.le hϰ₂ (show 1 ≤ (64 : ℕ) by decide)
    rw [pow_one] at h
    exact h.trans_lt (hϰ₁.trans (by norm_num))
  let a := -3 * κ / 2
  let r := ENNReal.ofReal (rOf ϰ)
  let N := timeNorm (F := Y₃) I ϰ a
  have ha : a < 0 := by dsimp only [a]; linarith
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ₀ hϰ₂)
  let s₀ (m : ℕ) := cappedScales I.T (m + 1)
  let s (m : ℕ) := s₀ m ×ˢ (s₀ m ×ˢ s₀ m)
  let A (m : ℕ) (i : ℕ × ℕ × ℕ) (ω : Ω) := cutoffPowerThreeBand I ϰ m i.1 i.2.1 i.2.2 ω
  let W (ω : Ω) (i : ℕ × ℕ × ℕ) := ⨆ m, N (A m i ω)
  have hZ (ω : Ω) (m k : ℕ) (hm : m ≤ k) (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      cutoffCenteredPowerThree I ω m t x = ∑ i ∈ s k, A m i ω t x := by
    rw [cutoffCenteredPowerThree, cutoffPowerThree_wick_eq_sum_bands I hχ hT₀.2
      hκ (hκ₁.trans (by norm_num)) hI ω m ht x]
    have he : (∑ i ∈ s m, A m i ω t x) =
        ∑ j ∈ s₀ m, ∑ l ∈ s₀ m, ∑ o ∈ s₀ m, cutoffPowerThreeBand I ϰ m j l o ω t x := by
      simp only [s, Finset.sum_product, A]
    change (∑ j ∈ s₀ m, ∑ l ∈ s₀ m, ∑ o ∈ s₀ m, cutoffPowerThreeBand I ϰ m j l o ω t x) = _
    rw [← he]
    apply Finset.sum_subset
    · have h : s₀ m ⊆ s₀ k := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      exact Finset.product_subset_product h (Finset.product_subset_product h h)
    · intro i hi hn
      have hc : m + 2 ≤ max i.1 (max i.2.1 i.2.2) := by
        by_contra! h
        simp only [s, s₀, Finset.mem_product, cappedScales, Finset.mem_filter,
          Finset.mem_range] at hi hn
        exact hn ⟨⟨(le_max_left _ _).trans_lt h, hi.1.2⟩,
          ⟨(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt h), hi.2.1.2⟩,
          ⟨(le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt h), hi.2.2.2⟩⟩
      exact cutoffPowerThreeBand_eq_zero_above_cap I hχ hI.2.2.2.1 ϰ
        m i.1 i.2.1 i.2.2 hc ω t x
  have hTri (b : Finset (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → ℝ → Torus2 → Y₃) :
      N (∑ i ∈ b, f i) ≤ ∑ i ∈ b, N (f i) := by
    induction b using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, N, timeNorm, cubic_timeNorm_zero, le_refl]
    | insert i b hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (timeRegLrENorm_add_le I.T a hr _ _).trans (add_le_add_right ih _)
  have hSub (f g : ℝ → Torus2 → Y₃) : N (f - g) ≤ N f + N g := by
    have hn : N (-g) = N g := by
      have he : (-1 : ℝ) • g = -g := by
        funext t x
        exact neg_one_smul ℝ (g t x)
      have h := timeRegLrENorm_smul I.T a r (-1 : ℝ) g
      simpa only [N, timeNorm, r, he, enorm_neg, enorm_one, one_mul] using h
    rw [sub_eq_add_neg]
    exact (timeRegLrENorm_add_le I.T a hr _ _).trans_eq (congrArg (N f + ·) hn)
  obtain ⟨_, _, hBand⟩ := exists_cutoffPowerThreeBand_interval_moments S
  obtain ⟨Q, hQ, he, hIntBand⟩ := hBand hχ I hC₀ hT₀.2 hκ (hκ₁.trans (by norm_num)) hI
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (cutoffCenteredPowerThree I ω m)) I.P := by
    let F (t : ℝ) (x : Torus2) (ω : Ω) := ∑ i ∈ s m, Q m i.1 i.2.1 i.2.2 ((t, x), ω)
    have hF : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => F z.1.1 z.1.2 z.2) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => hQ m i.1 i.2.1 i.2.2
    have hInt (x : Torus2) : ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => F t x ω) volume 0 I.T := by
      have hT := hI.2.2.1.1.le
      have hh (i : ℕ × ℕ × ℕ) := (hIntBand m i.1 i.2.1 i.2.2 x le_rfl hT le_rfl).1
      filter_upwards [ae_all_iff.2 hh] with ω hω
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      exact integrable_finsetSum _ fun i _ =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hω i)
    have hN := aestronglyMeasurable_timeRegLrENorm_of_joint hI.2.2.1.1
      (hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))) (show -1 < a by dsimp only [a]; linarith)
      ha hr ENNReal.ofReal_ne_top hF.measurable hInt
    apply hN.aemeasurable.congr
    filter_upwards [he] with ω hω
    apply timeRegLrENorm_congr_of_neg r ha
    intro t ht
    funext x
    rw [hZ ω m m le_rfl t ht x]
    exact Finset.sum_congr rfl fun i _ => hω m i.1 i.2.1 i.2.2 t (Ioc_subset_Icc_self ht) x
  obtain ⟨hMoment, hFin⟩ := hEnv I hI
  have hSup := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · refine (eLpNorm_mono_enorm hSup.aestronglyMeasurable fun ω => ?_).trans (hMoment.2 p hp)
    simp only [enorm_eq_self]
    refine iSup_le fun m => ?_
    have he : N (cutoffCenteredPowerThree I ω m) = N (∑ i ∈ s m, A m i ω) := by
      apply timeRegLrENorm_congr_of_neg r ha
      intro t ht
      funext x
      simpa only [Finset.sum_apply] using hZ ω m m le_rfl t ht x
    rw [he]
    exact (hTri _ _).trans ((Finset.sum_le_sum fun i _ => le_iSup (fun k => N (A k i ω)) m)
      |>.trans (sum_le_tsum (s m)))
  · filter_upwards [hFin] with ω hω
    change (∑' i, W ω i) < ⊤ at hω
    have hTail := ENNReal.tendsto_tsum_compl_atTop_zero (f := W ω) hω.ne
    have hTail₂ := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hTail (Or.inr (by norm_num))
    rw [mul_zero] at hTail₂
    apply tendsto_order.2
    refine ⟨fun ε hε => (not_lt_of_ge zero_le hε).elim, fun ε hε => ?_⟩
    obtain ⟨b, hb⟩ := ((tendsto_order.1 hTail₂).2 ε hε).exists
    let M := b.sup (fun i => max i.1 (max i.2.1 i.2.2) + 3)
    filter_upwards [eventually_ge_atTop (M, M)] with mn hmn
    let c := s (max mn.1 mn.2)
    let f (i : ℕ × ℕ × ℕ) := A mn.1 i ω - A mn.2 i ω
    have he : N (cutoffCenteredPowerThree I ω mn.1 - cutoffCenteredPowerThree I ω mn.2) =
        N (∑ i ∈ c, f i) := by
      apply timeRegLrENorm_congr_of_neg r ha
      intro t ht
      funext x
      simp only [Pi.sub_apply, Finset.sum_apply, f, Finset.sum_sub_distrib, c]
      rw [hZ ω mn.1 _ (le_max_left _ _) t ht x, hZ ω mn.2 _ (le_max_right _ _) t ht x]
    have hz : (∑ i ∈ c \ b, f i) = ∑ i ∈ c, f i := by
      apply Finset.sum_subset Finset.sdiff_subset
      intro i hi hn
      have hib : i ∈ b := by simpa only [Finset.mem_sdiff, hi, true_and, not_not] using hn
      have hiM : max i.1 (max i.2.1 i.2.2) + 3 ≤ M :=
        Finset.le_sup (f := fun i => max i.1 (max i.2.1 i.2.2) + 3) hib
      apply sub_eq_zero.mpr
      funext t x
      exact cutoffPowerThreeBand_eq_of_plateau I hχ hI.2.2.2.1 ϰ mn.1 mn.2 i.1 i.2.1 i.2.2
        (hiM.trans hmn.1) (hiM.trans hmn.2) ω t x
    have hsum : (∑ i ∈ c \ b, W ω i) ≤ ∑' i : {i // i ∉ b}, W ω i := by
      let S := ({i | i ∉ b} : Set (ℕ × ℕ × ℕ))
      change _ ≤ ∑' i : S, W ω i
      rw [tsum_subtype S (W ω), tsum_eq_iSup_sum]
      refine le_iSup_of_le (c \ b) (Finset.sum_le_sum fun i hi => ?_)
      rw [indicator_of_mem (show i ∉ b from (Finset.mem_sdiff.1 hi).2)]
    change N (cutoffCenteredPowerThree I ω mn.1 - cutoffCenteredPowerThree I ω mn.2) < ε
    rw [he, ← hz]
    calc
      _ ≤ ∑ i ∈ c \ b, N (f i) := hTri _ _
      _ ≤ ∑ i ∈ c \ b, (W ω i + W ω i) := Finset.sum_le_sum fun i _ => (hSub _ _).trans
        (add_le_add (le_iSup (fun k => N (A k i ω)) mn.1) (le_iSup (fun k => N (A k i ω)) mn.2))
      _ = 2 * ∑ i ∈ c \ b, W ω i := by rw [Finset.sum_add_distrib, two_mul]
      _ < ε := (mul_le_mul_right hsum _).trans_lt hb

end CenteredAssembly

end YangMillsGlobal.Proofs.CutoffEnhancement

end
