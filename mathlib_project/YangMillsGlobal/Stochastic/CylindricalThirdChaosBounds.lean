/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CubicBandMoments

import YangMillsGlobal.Stochastic.SecondChaosMoments
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Moments on the third cylindrical Wiener chaos

The cubic Wick subtraction arises by averaging a product of independently rotated
first- and second-chaos factors. The covariance identity controls the norm of the
entire finite sum, including cancellations between Wick products.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open ENNReal (ofReal)
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

private theorem eLpNorm_prod_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {F : A × B → ℝ} (hF : Measurable F)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm F (ofReal p) (μ.prod ν) =
      eLpNorm (fun x => eLpNorm (fun y => F (x, y)) (ofReal p) ν) (ofReal p) μ := by
  have he (x : A) : eLpNorm (fun y => F (x, y)) (ofReal p) ν =
      (∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν) ^ p⁻¹ := by
    have hx : Measurable fun y => F (x, y) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne' ofReal_ne_top
      hx.aestronglyMeasurable, toReal_ofReal hp.le, one_div]
  have hm : Measurable fun z => ‖F z‖ₑ ^ p := hF.enorm.pow_const _
  have hn : Measurable fun x => eLpNorm (fun y => F (x, y)) (ofReal p) ν := by
    simp_rw [he]
    exact hm.lintegral_prod_right'.pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne' ofReal_ne_top
    hF.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne'
    ofReal_ne_top hn.aestronglyMeasurable, toReal_ofReal hp.le, lintegral_prod _ hm.aemeasurable]
  simp_rw [he, enorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem measurable_eLpNorm_prod_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure B} [SFinite ν] {F : A × B → ℝ} (hF : Measurable F) {p : ℝ} (hp : 0 < p) :
    Measurable fun x => eLpNorm (fun y => F (x, y)) (ofReal p) ν := by
  have he (x : A) : eLpNorm (fun y => F (x, y)) (ofReal p) ν =
      (∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν) ^ p⁻¹ := by
    have hx : Measurable fun y => F (x, y) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne' ofReal_ne_top
      hx.aestronglyMeasurable, toReal_ofReal hp.le, one_div]
  have hm : Measurable fun z => ‖F z‖ₑ ^ p := hF.enorm.pow_const _
  simp_rw [he]
  exact hm.lintegral_prod_right'.pow_const _

private theorem eLpNorm_integral_le_prod_mul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure ν] {F : A × B → ℝ}
    (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂ν) (ofReal p) μ ≤
      ν univ ^ (1 - 1 / p) * eLpNorm F (ofReal p) (μ.prod ν) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let N (x : A) := eLpNorm (fun y => F (x, y)) (ofReal p) ν
  have hN : Measurable N := measurable_eLpNorm_prod_right hF hp0
  rw [eLpNorm_prod_eq hF hp0]
  change _ ≤ ν univ ^ (1 - 1 / p) * eLpNorm N (ofReal p) μ
  rw [← eLpNorm_const_mul_ennreal hN.aestronglyMeasurable]
  refine eLpNorm_mono_enorm_ae hF.aestronglyMeasurable.integral_prod_right' (ae_of_all _ ?_)
  intro x
  have hx : Measurable fun y => F (x, y) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hl := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν)
    (ofReal_one ▸ ofReal_le_ofReal hp) hx.aestronglyMeasurable
  simp only [ENNReal.toReal_one, toReal_ofReal hp0.le, div_one] at hl
  simp only [enorm_eq_self, mul_comm (ν univ ^ (1 - 1 / p))]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_enorm_le_eLpNorm_one.trans hl)

private theorem eLpNorm_integral_le_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure ν] {F : A × B → ℝ}
    (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂ν) (ofReal p) μ ≤
      eLpNorm F (ofReal p) (μ.prod ν) := by
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_integral_le_prod_mul (μ := μ) (ν := ν) hF hp

private theorem eLpNorm_sqrt_sum_sq_le {A ι : Type*} [MeasurableSpace A] [Fintype ι]
    {μ : Measure A} (f : ι → A → ℝ) (hf : ∀ i, Measurable (f i))
    {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun x => Real.sqrt (∑ i, f i x ^ 2)) (ofReal p) μ ^ (2 : ℝ) ≤
      ∑ i, eLpNorm (f i) (ofReal p) μ ^ (2 : ℝ) := by
  have hp2 : 0 ≤ p / 2 := by linarith
  have hmul : ofReal (p / 2) * ofReal 2 = ofReal p := by
    rw [← ofReal_mul hp2, div_mul_cancel₀ _ (by norm_num)]
  have hs : Measurable fun x => Real.sqrt (∑ i, f i x ^ 2) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ => (hf i).pow_const 2)
  rw [← hmul, ← eLpNorm_norm_rpow _ hs.aestronglyMeasurable (by norm_num : 0 < (2 : ℝ)), hmul]
  conv_lhs =>
    congr
    ext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _)]
  have hq : 1 ≤ ofReal (p / 2) := by
    rw [← ofReal_one]
    exact ofReal_le_ofReal (by linarith)
  calc
    _ ≤ ∑ i, eLpNorm (fun x => f i x ^ 2) (ofReal (p / 2)) μ := by
      simpa only [Finset.sum_fn] using
        (eLpNorm_sum_le (f := fun i x => f i x ^ 2) (s := Finset.univ) (μ := μ) hq)
    _ = _ := by
      congr 1
      ext i
      rw [← hmul,
        ← eLpNorm_norm_rpow _ (hf i).aestronglyMeasurable (by norm_num : 0 < (2 : ℝ))]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem measurePreserving_gaussian_sum_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving (fun (z : E × E) =>
      ((Real.sqrt 2)⁻¹ • (z.1 + z.2), (Real.sqrt 2)⁻¹ • (z.1 - z.2)))
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let c := (Real.sqrt 2)⁻¹
  have hc : c * c * 2 = 1 := by
    rw [← pow_two, show c ^ 2 = (2 : ℝ)⁻¹ by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
    norm_num
  let L : WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) :=
    { toFun := fun z => WithLp.toLp 2 (c • (z.ofLp.1 + z.ofLp.2), c • (z.ofLp.1 - z.ofLp.2))
      map_add' := fun x y => by
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · change c • ((x.ofLp.1 + y.ofLp.1) + (x.ofLp.2 + y.ofLp.2)) = _
          rw [add_add_add_comm, smul_add]
          rfl
        · change c • ((x.ofLp.1 + y.ofLp.1) - (x.ofLp.2 + y.ofLp.2)) = _
          rw [add_sub_add_comm, smul_add]
          rfl
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · change c • (r • x.ofLp.1 + r • x.ofLp.2) = r • (c • (x.ofLp.1 + x.ofLp.2))
          rw [← smul_add, smul_comm]
        · change c • (r • x.ofLp.1 - r • x.ofLp.2) = r • (c • (x.ofLp.1 - x.ofLp.2))
          rw [← smul_sub, smul_comm] }
  have hL (x y : WithLp 2 (E × E)) : inner ℝ (L x) (L y) = inner ℝ x y := by
    simp only [WithLp.prod_inner_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
      real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]
    calc
      _ = c * c * 2 * (inner ℝ x.ofLp.1 y.ofLp.1 + inner ℝ x.ofLp.2 y.ofLp.2) := by ring
      _ = _ := by rw [hc, one_mul]
  have hsurj : Function.Surjective L := by
    intro x
    refine ⟨L x, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · change c • (c • (x.ofLp.1 + x.ofLp.2) + c • (x.ofLp.1 - x.ofLp.2)) = x.ofLp.1
      rw [← smul_add, smul_smul, show x.ofLp.1 + x.ofLp.2 + (x.ofLp.1 - x.ofLp.2) =
        (2 : ℝ) • x.ofLp.1 by rw [two_smul]; abel, smul_smul, hc, one_smul]
    · change c • (c • (x.ofLp.1 + x.ofLp.2) - c • (x.ofLp.1 - x.ofLp.2)) = x.ofLp.2
      rw [← smul_sub, smul_smul, show x.ofLp.1 + x.ofLp.2 - (x.ofLp.1 - x.ofLp.2) =
        (2 : ℝ) • x.ofLp.2 by rw [two_smul]; abel, smul_smul, hc, one_smul]
  let R := LinearIsometryEquiv.ofSurjective (L.isometryOfInner hL) hsurj
  let t := MeasurableEquiv.toLp 2 (E × E)
  let γ := (stdGaussian E).prod (stdGaussian E)
  have hγ : γ.map t = stdGaussian (WithLp 2 (E × E)) := by
    apply Measure.ext_of_charFun
    ext1 z
    change charFun (γ.map (WithLp.toLp 2)) z = _
    rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
    simp only [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2, Complex.ofReal_add]
    congr 1
    change -((‖z.ofLp.1‖ ^ 2 : ℝ) : ℂ) / 2 + -((‖z.ofLp.2‖ ^ 2 : ℝ) : ℂ) / 2 =
      -(↑(‖z.ofLp.1‖ ^ 2 : ℝ) + ↑(‖z.ofLp.2‖ ^ 2 : ℝ)) / 2
    ring
  let T := fun (z : E × E) => (c • (z.1 + z.2), c • (z.1 - z.2))
  have hT : Measurable T := t.symm.measurable.comp (R.continuous.measurable.comp t.measurable)
  refine ⟨hT, t.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map t.measurable hT, show t ∘ T = R ∘ t from rfl,
    ← Measure.map_map R.continuous.measurable t.measurable, hγ, stdGaussian_map]

private theorem eLpNorm_gaussian_sum_sub {E Ω ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ : MeasurePreserving Z P (stdGaussian E)) (L : ι → E →L[ℝ] ℝ)
    {X : ι → Ω → ℝ} (hX : ∀ i, X i =ᵐ[P] L i ∘ Z)
    (c v : ι → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z : Ω × Ω => ∑ i, c i * (X i z.1 + X i z.2) *
      ((X i z.1 - X i z.2) ^ 2 - 2 * v i)) q (P.prod P) =
      ofReal (Real.sqrt 2 ^ 3) * eLpNorm
        (fun z : Ω × Ω => ∑ i, c i * X i z.1 * (X i z.2 ^ 2 - v i)) q (P.prod P) := by
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let D (z : E × E) := ∑ i, c i * L i z.1 * (L i z.2 ^ 2 - v i)
  let R (z : E × E) := (s⁻¹ • (z.1 + z.2), s⁻¹ • (z.1 - z.2))
  have hD : Continuous D := by unfold D; fun_prop
  have h := hZ.prod hZ
  have hR : MeasurePreserving R ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := measurePreserving_gaussian_sum_sub
  have hfst : ∀ᵐ z : Ω × Ω ∂(P.prod P), ∀ i, X i z.1 = L i (Z z.1) :=
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae
      (ae_all_iff.2 hX)
  have hsnd : ∀ᵐ z : Ω × Ω ∂(P.prod P), ∀ i, X i z.2 = L i (Z z.2) :=
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae
      (ae_all_iff.2 hX)
  have hDec : (fun z : Ω × Ω => ∑ i, c i * X i z.1 * (X i z.2 ^ 2 - v i)) =ᵐ[P.prod P]
      D ∘ Prod.map Z Z := by
    filter_upwards [hfst, hsnd] with z h₁ h₂
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, D, h₁, h₂]
  have hRot : (fun z : Ω × Ω => ∑ i, c i * (X i z.1 + X i z.2) *
      ((X i z.1 - X i z.2) ^ 2 - 2 * v i)) =ᵐ[P.prod P]
      (s ^ 3 • D) ∘ (R ∘ Prod.map Z Z) := by
    filter_upwards [hfst, hsnd] with z h₁ h₂
    simp only [h₁, h₂, Function.comp_apply, Prod.map_fst, Prod.map_snd, D, R,
      map_add, map_sub, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hs.ne']
    linear_combination (c i * (L i (Z z.1) + L i (Z z.2)) * v i) * hsq
  rw [eLpNorm_congr_ae hDec, eLpNorm_congr_ae hRot,
    eLpNorm_comp_measurePreserving hD.aestronglyMeasurable h,
    eLpNorm_comp_measurePreserving (hD.const_smul _).aestronglyMeasurable (hR.comp h),
    eLpNorm_const_smul]
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ s ^ 3)]

section Cylindrical

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem memLp_wickCubic_cylindricalIntegration (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    MemLp (fun ω => wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
      (hW.cylindricalIntegration u ω) (inner ℝ f g) (inner ℝ f u) (inner ℝ g u)) 2 P := by
  let : HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
    rw [show (6 : ℝ≥0∞) = ofReal 6 by norm_num,
      show (3 : ℝ≥0∞) = ofReal 3 by norm_num,
      ← ofReal_inv_of_pos (by norm_num : 0 < (6 : ℝ)),
      ← ofReal_inv_of_pos (by norm_num : 0 < (3 : ℝ)),
      ← ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  let : HolderTriple (3 : ℝ≥0∞) 6 2 := ⟨by
    rw [show (3 : ℝ≥0∞) = ofReal 3 by norm_num,
      show (6 : ℝ≥0∞) = ofReal 6 by norm_num,
      show (2 : ℝ≥0∞) = ofReal 2 by norm_num,
      ← ofReal_inv_of_pos (by norm_num : 0 < (3 : ℝ)),
      ← ofReal_inv_of_pos (by norm_num : 0 < (6 : ℝ)),
      ← ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ← ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have h (v : cylindricalIntervalClosure Y) :
      MemLp (hW.cylindricalIntegration v : Ω → ℝ) 6 P :=
    (hW.hasLaw_cylindricalIntegration v).memLp (memLp_id_gaussianReal 6)
  have hfg : MemLp (fun ω => hW.cylindricalIntegration f ω *
      hW.cylindricalIntegration g ω) 3 P :=
    (h f).fun_mul (h g)
  have hprod : MemLp (fun ω => hW.cylindricalIntegration f ω *
      hW.cylindricalIntegration g ω * hW.cylindricalIntegration u ω) 2 P := hfg.fun_mul (h u)
  exact (((hprod.sub ((Lp.memLp (hW.cylindricalIntegration u)).const_mul _)).sub
    ((Lp.memLp (hW.cylindricalIntegration g)).const_mul _)).sub
    ((Lp.memLp (hW.cylindricalIntegration f)).const_mul _))

/-- Internal (#106; the cubic Wick product as an element of the random-variable Hilbert space). -/
noncomputable def wickCubicLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) : Lp ℝ 2 P :=
  (memLp_wickCubic_cylindricalIntegration hW f g u).toLp _

/-- Internal (#106; the samplewise representative of the cubic Wick product). -/
theorem ae_wickCubicLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    (wickCubicLp hW f g u : Ω → ℝ) =ᵐ[P] fun ω =>
      wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
        (hW.cylindricalIntegration u ω) (inner ℝ f g) (inner ℝ f u) (inner ℝ g u) :=
  (memLp_wickCubic_cylindricalIntegration hW f g u).coeFn_toLp

private theorem ae_wickCubicLp_diagonal (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) :
    (wickCubicLp hW f f f : Ω → ℝ) =ᵐ[P] fun ω =>
      hW.cylindricalIntegration f ω ^ 3 - 3 * inner ℝ f f * hW.cylindricalIntegration f ω := by
  filter_upwards [ae_wickCubicLp hW f f f] with ω hω
  rw [hω, wickCubic]
  ring

private theorem wickCubicLp_polarization (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    let a := f + g + u
    let b := f + g - u
    let c := f - g + u
    let d := f - g - u
    (wickCubicLp hW a a a - wickCubicLp hW b b b) -
      (wickCubicLp hW c c c - wickCubicLp hW d d d) = (24 : ℝ) • wickCubicLp hW f g u := by
  intro a b c d
  let A := wickCubicLp hW a a a
  let B := wickCubicLp hW b b b
  let C := wickCubicLp hW c c c
  let D := wickCubicLp hW d d d
  let I := hW.cylindricalIntegration
  have add (v w : cylindricalIntervalClosure Y) :
      (I (v + w) : Ω → ℝ) =ᵐ[P] I v + I w := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have sub (v w : cylindricalIntervalClosure Y) :
      (I (v - w) : Ω → ℝ) =ᵐ[P] I v - I w := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hdg (v : cylindricalIntervalClosure Y) {X : Ω → ℝ}
      (hX : (I v : Ω → ℝ) =ᵐ[P] X) :
      (wickCubicLp hW v v v : Ω → ℝ) =ᵐ[P] fun ω =>
        X ω ^ 3 - 3 * inner ℝ v v * X ω := by
    filter_upwards [ae_wickCubicLp_diagonal hW v, hX] with ω hω h
    rw [hω, h]
  have ha : (A : Ω → ℝ) =ᵐ[P] fun ω =>
      (I f ω + I g ω + I u ω) ^ 3 - 3 * inner ℝ a a * (I f ω + I g ω + I u ω) :=
    hdg a (by filter_upwards [add (f + g) u, add f g] with ω h₁ h₂
              rw [h₁, Pi.add_apply, h₂, Pi.add_apply])
  have hb : (B : Ω → ℝ) =ᵐ[P] fun ω =>
      (I f ω + I g ω - I u ω) ^ 3 - 3 * inner ℝ b b * (I f ω + I g ω - I u ω) :=
    hdg b (by filter_upwards [sub (f + g) u, add f g] with ω h₁ h₂
              rw [h₁, Pi.sub_apply, h₂, Pi.add_apply])
  have hc : (C : Ω → ℝ) =ᵐ[P] fun ω =>
      (I f ω - I g ω + I u ω) ^ 3 - 3 * inner ℝ c c * (I f ω - I g ω + I u ω) :=
    hdg c (by filter_upwards [add (f - g) u, sub f g] with ω h₁ h₂
              rw [h₁, Pi.add_apply, h₂, Pi.sub_apply])
  have hd : (D : Ω → ℝ) =ᵐ[P] fun ω =>
      (I f ω - I g ω - I u ω) ^ 3 - 3 * inner ℝ d d * (I f ω - I g ω - I u ω) :=
    hdg d (by filter_upwards [sub (f - g) u, sub f g] with ω h₁ h₂
              rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply])
  change (A - B) - (C - D) = (24 : ℝ) • wickCubicLp hW f g u
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (A - B) (C - D), Lp.coeFn_sub A B, Lp.coeFn_sub C D,
    Lp.coeFn_smul (24 : ℝ) (wickCubicLp hW f g u), ae_wickCubicLp hW f g u,
    ha, hb, hc, hd] with ω h₁ h₂ h₃ h₄ hfg hA hB hC hD
  rw [h₁, h₄, Pi.sub_apply, Pi.smul_apply, h₂, h₃, Pi.sub_apply, Pi.sub_apply, hfg]
  change A ω - B ω - (C ω - D ω) = _
  rw [hA, hB, hC, hD]
  simp only [a, b, c, d, I, wickCubic, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_comm f g, real_inner_comm f u, real_inner_comm g u, smul_eq_mul]
  ring

/-- Internal (#106; the closed span of cubic Wick products of cylindrical Wiener integrals). -/
@[expose] noncomputable def thirdChaos (hW : IsCylindricalWiener 𝓕 P W) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (range fun v => wickCubicLp hW v v v)).topologicalClosure

/-- Internal (#106; every cubic Wick product belongs to the closed third chaos). -/
theorem wickCubicLp_mem_thirdChaos (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) : wickCubicLp hW f g u ∈ thirdChaos hW := by
  classical
  have h (v : cylindricalIntervalClosure Y) : wickCubicLp hW v v v ∈ thirdChaos hW :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, rfl⟩)
  have hm := Submodule.sub_mem (thirdChaos hW)
    (Submodule.sub_mem _ (h (f + g + u)) (h (f + g - u)))
    (Submodule.sub_mem _ (h (f - g + u)) (h (f - g - u)))
  rw [wickCubicLp_polarization hW f g u] at hm
  exact ((thirdChaos hW).smul_mem_iff (by norm_num : (24 : ℝ) ≠ 0)).1 hm

/-- Internal (#106; the third chaos is closed under Bochner integration of its classes). -/
theorem integral_mem_thirdChaos
    (hW : IsCylindricalWiener 𝓕 P W) {A : Type*} [MeasurableSpace A] {η : Measure A}
    {F : A → Lp ℝ 2 P} (hF : Integrable F η) (h : ∀ᵐ t ∂η, F t ∈ thirdChaos hW) :
    (∫ t, F t ∂η) ∈ thirdChaos hW := by
  have hclosed : IsClosed (thirdChaos hW : Set (Lp ℝ 2 P)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro v hv
  rw [← integral_inner hF v]
  exact integral_eq_zero_of_ae (h.mono fun t ht => Submodule.inner_left_of_mem_orthogonal ht hv)

private theorem inner_wickCubicLp_diagonal (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    inner ℝ (wickCubicLp hW f f f) (wickCubicLp hW g g g) = 6 * inner ℝ f g ^ 3 := by
  calc
    _ = ∫ ω, wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration f ω)
          (hW.cylindricalIntegration f ω) (inner ℝ f f) (inner ℝ f f) (inner ℝ f f) *
        wickCubic (hW.cylindricalIntegration g ω) (hW.cylindricalIntegration g ω)
          (hW.cylindricalIntegration g ω) (inner ℝ g g) (inner ℝ g g) (inner ℝ g g)
        ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae_wickCubicLp hW f f f, ae_wickCubicLp hW g g g] with ω hf hg
      rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := by
      rw [hW.integral_wickCubic_mul_wickCubic_cylindricalIntegration f f f g g g]
      ring

private theorem inner_centeredPairLp_diagonal (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    inner ℝ (hW.centeredPairLp f f) (hW.centeredPairLp g g) = 2 * inner ℝ f g ^ 2 := by
  calc
    _ = ∫ ω, (hW.cylindricalIntegration f ω * hW.cylindricalIntegration f ω - inner ℝ f f) *
        (hW.cylindricalIntegration g ω * hW.cylindricalIntegration g ω - inner ℝ g g) ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW.ae_centeredPairLp f f, hW.ae_centeredPairLp g g] with ω hf hg
      rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := by
      simpa [pow_two, two_mul] using
        hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![f, f, g, g]

private theorem integrable_and_integral_rotated_cubic (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) (x : ℝ) :
    let X := hW.cylindricalIntegration f
    let v := inner ℝ f f
    Integrable (fun ω => (x + X ω) * ((x - X ω) ^ 2 - 2 * v)) P ∧
      (∫ ω, (x + X ω) * ((x - X ω) ^ 2 - 2 * v) ∂P) = x ^ 3 - 3 * v * x := by
  intro X v
  have h1 : (∫ ω, X ω ∂P) = 0 :=
    (hW.hasLaw_cylindricalIntegration f).integral_comp (f := id) (by fun_prop) |>.trans
      integral_id_gaussianReal
  have h2 : (∫ ω, X ω ^ 2 ∂P) = v := by
    simpa only [pow_two, X, v] using hW.integral_mul_cylindricalIntegration f f
  have h3 : (∫ ω, X ω ^ 3 ∂P) = 0 := by
    have hLaw := hW.hasLaw_cylindricalIntegration f
    have hNeg := ProbabilityTheory.gaussianReal_neg hLaw
    rw [neg_zero] at hNeg
    have h := (hLaw.integral_comp (f := fun x : ℝ => x ^ 3) (by fun_prop)).trans
      (hNeg.integral_comp (f := fun x : ℝ => x ^ 3) (by fun_prop)).symm
    simp only [Function.comp_apply, Pi.neg_apply, neg_pow, Odd.neg_one_pow (by decide : Odd 3),
      neg_one_mul, integral_neg] at h
    change (∫ ω, X ω ^ 3 ∂P) = -(∫ ω, X ω ^ 3 ∂P) at h
    linarith
  have hMem : MemLp (X : Ω → ℝ) 3 P :=
    (hW.hasLaw_cylindricalIntegration f).memLp (memLp_id_gaussianReal 3)
  have i1 : Integrable (X : Ω → ℝ) P := hMem.integrable (by norm_num)
  have i2 : Integrable (fun ω => X ω ^ 2) P :=
    ((Lp.memLp X).integrable_norm_pow (p := 2) (by norm_num)).mono'
      (Lp.aestronglyMeasurable X |>.pow 2)
      (ae_of_all _ fun _ => by rw [norm_pow])
  have i3 : Integrable (fun ω => X ω ^ 3) P :=
    (hMem.integrable_norm_pow (p := 3) (by norm_num)).mono'
      (Lp.aestronglyMeasurable X |>.pow 3)
      (ae_of_all _ fun _ => by rw [norm_pow])
  let a : Ω → ℝ := fun _ => x ^ 3 - 2 * v * x
  let b : Ω → ℝ := fun ω => (x ^ 2 + 2 * v) * X ω
  let c : Ω → ℝ := fun ω => x * X ω ^ 2
  have ha : Integrable a P := integrable_const _
  have hb : Integrable b P := i1.const_mul _
  have hc : Integrable c P := i2.const_mul _
  have he : (fun ω => (x + X ω) * ((x - X ω) ^ 2 - 2 * v)) =
      fun ω => ((a - b) - c) ω + X ω ^ 3 := by
    funext ω
    dsimp [a, b, c]
    ring
  refine ⟨he.symm ▸ (((ha.sub hb).sub hc).add i3), ?_⟩
  calc
    _ = ∫ ω, ((a - b) - c) ω + X ω ^ 3 ∂P :=
      congrArg (fun g : Ω → ℝ => ∫ ω, g ω ∂P) he
    _ = _ := by
      rw [integral_add ((ha.sub hb).sub hc) i3]
      rw [integral_sub' (ha.sub hb) hc, integral_sub' ha hb]
      simp only [a, b, c, integral_const, integral_const_mul, h1, h2, h3,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

private theorem ae_cylindricalIntegration_sum (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → cylindricalIntervalClosure Y) :
    (hW.cylindricalIntegration (∑ i, a i • f i) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i, a i * hW.cylindricalIntegration (f i) ω := by
  rw [map_sum]
  simp only [map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => a i • hW.cylindricalIntegration (f i)),
    ae_all_iff.2 (fun i => Lp.coeFn_smul (a i) (hW.cylindricalIntegration (f i)))] with ω h₁ h₂
  simp only [h₁, h₂, Pi.smul_apply, smul_eq_mul]

private theorem eLpNorm_decoupled_first_le (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (e : ι → cylindricalIntervalClosure Y) (he : Orthonormal ℝ e)
    {A : ι → Ω → ℝ} (hA : ∀ i, Measurable (A i)) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun z : Ω × Ω => ∑ i, hW.cylindricalIntegration (e i) z.1 * A i z.2)
        (ofReal p) (P.prod P) ≤
      ofReal (Real.sqrt (p + 2)) *
        eLpNorm (fun ω => Real.sqrt (∑ i, A i ω ^ 2)) (ofReal p) P := by
  let I := hW.cylindricalIntegration
  let G (z : Ω × Ω) := ∑ i, I (e i) z.2 * A i z.1
  have hG : Measurable G := Finset.measurable_sum _ fun i _ =>
    ((Lp.stronglyMeasurable (I (e i))).measurable.comp measurable_snd).mul
      ((hA i).comp measurable_fst)
  change eLpNorm (G ∘ Prod.swap) (ofReal p) (P.prod P) ≤ _
  rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable Measure.measurePreserving_swap,
    eLpNorm_prod_eq hG (by linarith : 0 < p)]
  let V (ω : Ω) := Real.sqrt (∑ i, A i ω ^ 2)
  have hV : Measurable V :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ => (hA i).pow_const 2)
  have hVR : (fun ω => ofReal (Real.sqrt (p + 2) * V ω)) =
      fun ω => ofReal (Real.sqrt (p + 2)) * ‖V ω‖ₑ := by
    funext ω
    rw [ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hb (ω : Ω) : eLpNorm (fun ξ => G (ω, ξ)) (ofReal p) P ≤
      ofReal (Real.sqrt (p + 2) * V ω) := by
    let f := ∑ i, A i ω • e i
    have hae : (fun ξ => G (ω, ξ)) =ᵐ[P] (I f : Ω → ℝ) := by
      filter_upwards [ae_cylindricalIntegration_sum hW (fun i => A i ω) e] with ξ hξ
      simpa only [G, mul_comm (I (e _) ξ)] using hξ.symm
    have hf : ‖f‖ = V ω := by
      unfold V f
      rw [← Real.sqrt_sq (norm_nonneg (∑ i, A i ω • e i))]
      congr 1
      rw [← real_inner_self_eq_norm_sq, he.inner_sum _ _ Finset.univ]
      simp only [conj_trivial, pow_two]
    have hz : (I (0 : cylindricalIntervalClosure Y) : Ω → ℝ) =ᵐ[P] 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    have hsub : (fun ξ => I f ξ - I 0 ξ) =ᵐ[P] (I f : Ω → ℝ) := by
      filter_upwards [hz] with ξ hξ
      exact sub_eq_self.mpr hξ
    rw [eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hsub, ← hf]
    simpa only [sub_zero] using hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two f 0 hp
  have hGm : Measurable fun ω => eLpNorm (fun ξ => G (ω, ξ)) (ofReal p) P :=
    measurable_eLpNorm_prod_right hG (by linarith)
  calc
    _ ≤ eLpNorm (fun ω => ofReal (Real.sqrt (p + 2) * V ω)) (ofReal p) P :=
      eLpNorm_mono_enorm_ae hGm.aestronglyMeasurable (ae_of_all _ hb)
    _ = _ := by
      rw [hVR, eLpNorm_const_mul_ennreal hV.aestronglyMeasurable.enorm.aestronglyMeasurable,
        eLpNorm_enorm V hV.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
private theorem ae_sum_smul_lp {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (V : ι → Lp ℝ 2 P) {F : ι → Ω → ℝ} (hF : ∀ i, (V i : Ω → ℝ) =ᵐ[P] F i) :
    ((∑ i, c i • V i : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ∑ i, c i * F i ω := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • V i),
    ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (V i)), ae_all_iff.2 hF] with ω h₁ h₂ h₃
  simp only [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]

private theorem eLpNorm_centeredPair_vector_le (hW : IsCylindricalWiener 𝓕 P W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → cylindricalIntervalClosure Y)
    (d : κ → ι → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    let Q (j : κ) : Lp ℝ 2 P := ∑ i, d j i • hW.centeredPairLp (f i) (f i)
    let A (j : κ) (ω : Ω) := ∑ i, d j i *
      (hW.cylindricalIntegration (f i) ω ^ 2 - inner ℝ (f i) (f i))
    eLpNorm (fun ω => Real.sqrt (∑ j, A j ω ^ 2)) (ofReal p) P ≤
      ofReal (24 * p * Real.sqrt (∑ j, ‖Q j‖ ^ 2)) := by
  intro Q A
  have hA (j : κ) : Measurable (A j) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((Lp.stronglyMeasurable (hW.cylindricalIntegration (f i))).measurable.pow_const 2).sub
      measurable_const).const_mul _
  have hQ (j : κ) : (Q j : Ω → ℝ) =ᵐ[P] A j :=
    ae_sum_smul_lp (d j) _ fun i => by
      simpa only [pow_two] using hW.ae_centeredPairLp (f i) (f i)
  have hb (j : κ) : eLpNorm (A j) (ofReal p) P ≤ ofReal (24 * p * ‖Q j‖) := by
    rw [← eLpNorm_congr_ae (hQ j)]
    exact hW.eLpNorm_sum_centeredPairLp_le (d j) f f (by linarith)
  have hp0 : 0 ≤ 24 * p := by positivity
  have hs : 0 ≤ ∑ j, ‖Q j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).1
  refine (eLpNorm_sqrt_sum_sq_le A hA hp).trans ?_
  calc
    _ ≤ ∑ j, ofReal (24 * p * ‖Q j‖) ^ (2 : ℝ) :=
      Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hb j) (by norm_num)
    _ = ofReal (24 * p * Real.sqrt (∑ j, ‖Q j‖ ^ 2)) ^ (2 : ℝ) := by
      have hsq (j : κ) : ofReal (24 * p * ‖Q j‖) ^ (2 : ℝ) =
          ofReal ((24 * p * ‖Q j‖) ^ (2 : ℕ)) := by
        exact (ENNReal.rpow_natCast _ 2).trans (ofReal_pow (mul_nonneg hp0 (norm_nonneg _)) 2).symm
      simp_rw [hsq]
      have hsqrt : ofReal (24 * p * Real.sqrt (∑ j, ‖Q j‖ ^ 2)) ^ (2 : ℝ) =
          ofReal ((24 * p * Real.sqrt (∑ j, ‖Q j‖ ^ 2)) ^ (2 : ℕ)) := by
        exact (ENNReal.rpow_natCast _ 2).trans
          (ofReal_pow (mul_nonneg hp0 (Real.sqrt_nonneg _)) 2).symm
      rw [hsqrt, ← ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      congr 1
      simp only [mul_pow, Real.sq_sqrt hs, Finset.mul_sum]

private theorem sum_norm_sq_centeredPair_eq (hW : IsCylindricalWiener 𝓕 P W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℝ)
    (f : ι → cylindricalIntervalClosure Y) (a : ι → κ → ℝ)
    (ha : ∀ i k, (∑ j, a i j * a k j) = inner ℝ (f i) (f k)) :
    let Q (j : κ) : Lp ℝ 2 P := ∑ i, (c i * a i j) • hW.centeredPairLp (f i) (f i)
    let U : Lp ℝ 2 P := ∑ i, c i • wickCubicLp hW (f i) (f i) (f i)
    3 * (∑ j, ‖Q j‖ ^ 2) = ‖U‖ ^ 2 := by
  intro Q U
  let T (i k : ι) := c i * c k * (6 * inner ℝ (f i) (f k) ^ 2)
  have hQ (j : κ) : 3 * ‖Q j‖ ^ 2 = ∑ i, ∑ k, T i k * (a i j * a k j) := by
    simp only [Q, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, inner_centeredPairLp_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      unfold T
      erw [real_inner_comm (f i) (f k)]
      ring
  have hU : ‖U‖ ^ 2 = ∑ i, ∑ k, T i k * inner ℝ (f i) (f k) := by
    simp only [U, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, inner_wickCubicLp_diagonal]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      unfold T
      erw [real_inner_comm (f i) (f k)]
      ring
  calc
    3 * (∑ j, ‖Q j‖ ^ 2) = ∑ j, ∑ i, ∑ k, T i k * (a i j * a k j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hQ j
    _ = ∑ i, ∑ k, ∑ j, T i k * (a i j * a k j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ‖U‖ ^ 2 := by simp_rw [← Finset.mul_sum, ha, hU]

private theorem eLpNorm_averaged_cubic_le (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → cylindricalIntervalClosure Y)
    {p : ℝ} (hp : 2 ≤ p) :
    let X (i : ι) : Ω → ℝ := hW.cylindricalIntegration (f i)
    let v (i : ι) := inner ℝ (f i) (f i)
    let U : Lp ℝ 2 P := ∑ i, c i • wickCubicLp hW (f i) (f i) (f i)
    eLpNorm (U : Ω → ℝ) (ofReal p) P ≤
      eLpNorm (fun z : Ω × Ω => ∑ i, c i * (X i z.1 + X i z.2) *
        ((X i z.1 - X i z.2) ^ 2 - 2 * v i)) (ofReal p) (P.prod P) := by
  intro X v U
  let H (z : Ω × Ω) := ∑ i, c i * (X i z.1 + X i z.2) *
    ((X i z.1 - X i z.2) ^ 2 - 2 * v i)
  have hX (i : ι) : Measurable (X i) :=
    (Lp.stronglyMeasurable (hW.cylindricalIntegration (f i))).measurable
  have hH : Measurable H := by unfold H; fun_prop
  have hU : (U : Ω → ℝ) =ᵐ[P] fun ω => ∫ ξ, H (ω, ξ) ∂P := by
    refine (ae_sum_smul_lp c _ (fun i => ae_wickCubicLp_diagonal hW (f i))).trans ?_
    refine ae_of_all _ fun ω => ?_
    simp only [H, mul_assoc (c _)]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      exact congrArg (c i * ·) (integrable_and_integral_rotated_cubic hW (f i) (X i ω)).2.symm
    · intro i _
      exact (integrable_and_integral_rotated_cubic hW (f i) (X i ω)).1.const_mul _
  rw [eLpNorm_congr_ae hU]
  exact eLpNorm_integral_le_prod hH (by linarith)

private theorem eLpNorm_diagonal_cubics_le (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → cylindricalIntervalClosure Y)
    {p : ℝ} (hp : 2 ≤ p) :
    let U : Lp ℝ 2 P := ∑ i, c i • wickCubicLp hW (f i) (f i) (f i)
    eLpNorm (U : Ω → ℝ) (ofReal p) P ≤ ofReal (192 * p ^ (3 / 2 : ℝ) * ‖U‖) := by
  classical
  intro U
  let V := Submodule.span ℝ (range f)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range f)
  let d := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let e (j : Fin d) : cylindricalIntervalClosure Y := b j
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let a (i : ι) (j : Fin d) := inner ℝ (e j) (f i)
  have hf (i : ι) : f i = ∑ j, a i j • e j := by
    let u : V := ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, e, a, u] using
      congrArg (fun x : V => (x : cylindricalIntervalClosure Y)) (b.sum_repr' u).symm
  have ha (i k : ι) : (∑ j, a i j * a k j) = inner ℝ (f i) (f k) := by
    calc
      _ = inner ℝ (∑ j, a i j • e j) (f k) := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun j _ =>
          (real_inner_smul_left (e j) (f k) (a i j)).symm
      _ = _ := by rw [← hf i]
  let X (i : ι) : Ω → ℝ := hW.cylindricalIntegration (f i)
  let Z (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j => hW.cylindricalIntegration (e j) ω)
  have hZn : Measurable (fun ω j => hW.cylindricalIntegration (e j) ω) :=
    Measurable.of_eval fun j => (Lp.stronglyMeasurable (hW.cylindricalIntegration (e j))).measurable
  have hZ : MeasurePreserving Z P (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    let M := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    refine ⟨M.measurable.comp hZn, ?_⟩
    change P.map (M ∘ fun ω j => hW.cylindricalIntegration (e j) ω) = _
    rw [← Measure.map_map M.measurable hZn,
      (hW.hasLaw_orthonormal_cylindricalIntegration he).map_eq]
    exact map_pi_eq_stdGaussian
  let L (i : ι) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (a i))
  have hX (i : ι) : X i =ᵐ[P] L i ∘ Z := by
    have h := ae_cylindricalIntegration_sum hW (a i) e
    rw [← hf i] at h
    filter_upwards [h] with ω hω
    change hW.cylindricalIntegration (f i) ω = inner ℝ (WithLp.toLp 2 (a i)) (Z ω)
    rw [hω, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by
      change a i j * hW.cylindricalIntegration (e j) ω =
        inner ℝ (a i j) (hW.cylindricalIntegration (e j) ω)
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
  let v (i : ι) := inner ℝ (f i) (f i)
  let D (z : Ω × Ω) := ∑ i, c i * X i z.1 * (X i z.2 ^ 2 - v i)
  let Q (j : Fin d) : Lp ℝ 2 P := ∑ i, (c i * a i j) • hW.centeredPairLp (f i) (f i)
  let A (j : Fin d) (ω : Ω) := ∑ i, (c i * a i j) * (X i ω ^ 2 - v i)
  have hA (j : Fin d) : Measurable (A j) :=
    Finset.measurable_sum _ fun i _ =>
      (((Lp.stronglyMeasurable (hW.cylindricalIntegration (f i))).measurable.pow_const 2).sub
        measurable_const).const_mul _
  have hprod := eLpNorm_gaussian_sum_sub hZ L hX c v (ofReal p)
  have heq : D =ᵐ[P.prod P] fun z =>
      ∑ j, hW.cylindricalIntegration (e j) z.1 * A j z.2 := by
    have hrow : ∀ᵐ ω ∂P, ∀ i,
        X i ω = ∑ j, a i j * hW.cylindricalIntegration (e j) ω := by
      apply ae_all_iff.2
      intro i
      have h := ae_cylindricalIntegration_sum hW (a i) e
      rwa [← hf i] at h
    filter_upwards [(measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hrow]
      with z hz
    simp only [D, A, hz, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have htrace : 3 * (∑ j, ‖Q j‖ ^ 2) = ‖U‖ ^ 2 := sum_norm_sq_centeredPair_eq hW c f a ha
  have hroot : Real.sqrt (∑ j, ‖Q j‖ ^ 2) ≤ ‖U‖ := by
    rw [Real.sqrt_le_iff]
    have hs : 0 ≤ ∑ j, ‖Q j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨norm_nonneg _, by linarith⟩
  have hcoef : Real.sqrt 2 ^ 3 * (Real.sqrt (p + 2) * (24 * p)) ≤ 192 * p ^ (3 / 2 : ℝ) := by
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have h₃ : Real.sqrt 2 ^ 3 ≤ 4 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have h₄ : Real.sqrt (p + 2) ≤ 2 * Real.sqrt p := by
      calc
        _ ≤ Real.sqrt (4 * p) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 4 * (2 * Real.sqrt p * (24 * p)) := by gcongr
      _ = _ := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by linarith : 0 < p), Real.rpow_one, ← Real.sqrt_eq_rpow]
        ring
  calc
    _ ≤ _ := eLpNorm_averaged_cubic_le hW c f hp
    _ = ofReal (Real.sqrt 2 ^ 3) * eLpNorm D (ofReal p) (P.prod P) := hprod
    _ ≤ ofReal (Real.sqrt 2 ^ 3) * (ofReal (Real.sqrt (p + 2)) *
          ofReal (24 * p * Real.sqrt (∑ j, ‖Q j‖ ^ 2))) := by
      rw [eLpNorm_congr_ae heq]
      gcongr
      exact (eLpNorm_decoupled_first_le hW e he hA hp).trans <|
        mul_le_mul' le_rfl (eLpNorm_centeredPair_vector_le hW f (fun j i => c i * a i j) hp)
    _ ≤ _ := by
      rw [← ofReal_mul (Real.sqrt_nonneg _), ← ofReal_mul (by positivity),
        ← mul_assoc, ← mul_assoc]
      exact ofReal_le_ofReal (by
        rw [mul_assoc (Real.sqrt 2 ^ 3) (Real.sqrt (p + 2)) (24 * p)]
        exact mul_le_mul hcoef hroot (Real.sqrt_nonneg _) (by positivity))

private theorem eLpNorm_le_of_mem_wickCubic_span (hW : IsCylindricalWiener 𝓕 P W)
    {U : Lp ℝ 2 P} (hU : U ∈ Submodule.span ℝ (range fun v => wickCubicLp hW v v v))
    {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (U : Ω → ℝ) (ofReal p) P ≤ ofReal (192 * p ^ (3 / 2 : ℝ) * ‖U‖) := by
  let B (v : cylindricalIntervalClosure Y) := wickCubicLp hW v v v
  change U ∈ Submodule.span ℝ (range B) at hU
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hU
  have hsum : (∑ v : c.support, c v.val • B v.val) = U :=
    (Finset.sum_coe_sort _ _).trans hc
  rw [← hsum]
  exact eLpNorm_diagonal_cubics_le hW (fun v : c.support => c v.val) Subtype.val hp

/-- Internal (#106; the closed third chaos has dimension-independent moment growth
of order `p^(3/2)`). -/
theorem eLpNorm_le_of_mem_thirdChaos (hW : IsCylindricalWiener 𝓕 P W)
    {U : Lp ℝ 2 P} (hU : U ∈ thirdChaos hW) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (U : Ω → ℝ) (ofReal p) P ≤ ofReal (192 * p ^ (3 / 2 : ℝ) * ‖U‖) := by
  rw [thirdChaos, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hU
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hU
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ofReal p)
    (fun k => Lp.aestronglyMeasurable (u (ns k))) (U : Ω → ℝ) (Lp.aestronglyMeasurable U) hae
  have hconv : Tendsto (fun k => ofReal (192 * p ^ (3 / 2 : ℝ) * ‖u (ns k)‖)) atTop
      (𝓝 (ofReal (192 * p ^ (3 / 2 : ℝ) * ‖U‖))) :=
    ENNReal.tendsto_ofReal
      (((continuous_norm.tendsto U).comp (hlim.comp hns.tendsto_atTop)).const_mul _)
  exact hle.trans ((liminf_le_liminf (Eventually.of_forall fun k =>
    eLpNorm_le_of_mem_wickCubic_span hW (hu (ns k)) hp)).trans_eq hconv.liminf_eq)

/-- Internal (#106; integrating jointly measurable square-integrable third-chaos sections
preserves the chaos, with an (L^p) bound in terms of the joint (L^2) norm). -/
theorem integral_thirdChaos_moment_bound (hW : IsCylindricalWiener 𝓕 P W)
    {A : Type*} [MeasurableSpace A] {η : Measure A} [IsFiniteMeasure η]
    {X : A × Ω → ℝ} (hX : Measurable X) (hX₂ : MemLp X 2 (η.prod P))
    (hsec : ∀ᵐ t ∂η, ∃ V : Lp ℝ 2 P, V ∈ thirdChaos hW ∧
      (fun ω => X (t, ω)) =ᵐ[P] V) {p : ℝ} (hp : 2 ≤ p) :
    ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
      (fun ω => ∫ t, X (t, ω) ∂η) =ᵐ[P] U ∧
      MemLp (fun ω => ∫ t, X (t, ω) ∂η) (ofReal p) P ∧
      eLpNorm (fun ω => ∫ t, X (t, ω) ∂η) (ofReal p) P ≤
        ofReal (192 * p ^ (3 / 2 : ℝ)) * η univ ^ (1 / 2 : ℝ) * eLpNorm X 2 (η.prod P) := by
  let J (ω : Ω) := ∫ t, X (t, ω) ∂η
  let G := X ∘ (Prod.swap : Ω × A → A × Ω)
  have hG : Measurable G := hX.comp measurable_swap
  have hbound : eLpNorm J 2 P ≤ η univ ^ (1 / 2 : ℝ) * eLpNorm X 2 (η.prod P) := by
    have h := eLpNorm_integral_le_prod_mul (μ := P) (ν := η) hG (p := 2) (by norm_num)
    rw [eLpNorm_comp_measurePreserving hX.aestronglyMeasurable Measure.measurePreserving_swap]
      at h
    norm_num at h ⊢
    exact h
  have hη : η univ ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top η univ)
  have hJ : MemLp J 2 P := hbound.trans_lt (ENNReal.mul_lt_top hη hX₂.eLpNorm_lt_top)
  let U := hJ.toLp J
  have hJU : J =ᵐ[P] U := hJ.coeFn_toLp.symm
  have hU : U ∈ thirdChaos hW := by
    have hclosed : IsClosed (thirdChaos hW : Set (Lp ℝ 2 P)) :=
      Submodule.isClosed_topologicalClosure _
    rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.mem_orthogonal]
    intro v hv
    let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
    have hInt : Integrable (fun z : A × Ω => X z * v z.2) (η.prod P) :=
      hX₂.integrable_mul ((Lp.memLp v).comp_snd η)
    calc
      inner ℝ v U = ∫ ω, J ω * v ω ∂P := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hJU] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial]
      _ = ∫ t, ∫ ω, X (t, ω) * v ω ∂P ∂η := by
        simp only [J, ← integral_mul_const]
        exact (integral_integral_swap (f := fun t ω => X (t, ω) * v ω) hInt).symm
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hsec] with t ht
        obtain ⟨V, hV, hEq⟩ := ht
        have hinner := Submodule.inner_left_of_mem_orthogonal hV hv
        rw [L2.inner_def] at hinner
        exact (integral_congr_ae (hEq.mono fun ω hω => by
          change X (t, ω) = V ω at hω
          rw [hω, RCLike.inner_apply, conj_trivial])).trans hinner
  have hMoment := eLpNorm_le_of_mem_thirdChaos hW hU hp
  rw [← eLpNorm_congr_ae hJU] at hMoment
  refine ⟨U, hU, hJU, hMoment.trans_lt ofReal_lt_top, hMoment.trans ?_⟩
  rw [ofReal_mul (by positivity : 0 ≤ 192 * p ^ (3 / 2 : ℝ)), ofReal_norm, Lp.enorm_def,
    ← eLpNorm_congr_ae hJU, mul_assoc]
  gcongr

end Cylindrical

end YangMillsGlobal.Proofs
