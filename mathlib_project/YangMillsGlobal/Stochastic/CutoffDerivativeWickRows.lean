/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticWickJets
public import YangMillsGlobal.Stochastic.CylindricalThirdChaosBounds
public import YangMillsGlobal.Stochastic.CutoffLinearJetMoments

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Wick identities for the centered derivative cubic -/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section Scalar

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

/-- Internal. The three two-copy expectations of a product of tested rows are integrable,
and subtracting them gives the cubic Wick product of the original rows. -/
theorem cutoffWick_testedTriple (hW : IsCylindricalWiener 𝓕 P W)
    {X Y Z : Ω → ℝ} {f g h : cylindricalIntervalClosure E}
    (hX : X =ᵐ[P] hW.cylindricalIntegration f)
    (hY : Y =ᵐ[P] hW.cylindricalIntegration g)
    (hZ : Z =ᵐ[P] hW.cylindricalIntegration h) :
    (∀ ω, Integrable (fun η => X η * Y η * Z ω) P ∧
      Integrable (fun η => X η * Y ω * Z η) P ∧
      Integrable (fun η => X ω * Y η * Z η) P) ∧
    (fun ω => X ω * Y ω * Z ω - (∫ η, X η * Y η * Z ω ∂P) -
      (∫ η, X η * Y ω * Z η ∂P) - (∫ η, X ω * Y η * Z η ∂P)) =ᵐ[P]
      wickCubicLp hW f g h := by
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have pair {U V : Ω → ℝ} {a b : cylindricalIntervalClosure E}
      (hU : U =ᵐ[P] hW.cylindricalIntegration a)
      (hV : V =ᵐ[P] hW.cylindricalIntegration b) :
      Integrable (fun η => U η * V η) P ∧ (∫ η, U η * V η ∂P) = inner ℝ a b :=
    ⟨((Lp.memLp _).integrable_mul (Lp.memLp _)).congr (hU.mul hV).symm,
      (integral_congr_ae (hU.mul hV)).trans (hW.integral_mul_cylindricalIntegration a b)⟩
  have hxy := pair hX hY
  have hxz := pair hX hZ
  have hyz := pair hY hZ
  have reorder (ω η : Ω) : X η * Y ω * Z η = X η * Z η * Y ω := by ring
  refine ⟨fun ω => ⟨hxy.1.mul_const _, ?_, ?_⟩, ?_⟩
  · simpa only [reorder] using hxz.1.mul_const (Y ω)
  · simpa only [mul_assoc] using hyz.1.const_mul (X ω)
  · filter_upwards [hX, hY, hZ, ae_wickCubicLp hW f g h] with ω hx hy hz hw
    simp only [reorder, integral_mul_const, hxy.2, hxz.2, hw]
    rw [← hx, ← hy, ← hz, wickCubic]
    simp only [mul_assoc (X ω), integral_const_mul, hyz.2]
    ring

/-- Internal. The closed cubic representatives have the six cross-pairing covariance. -/
theorem cutoffWick_inner_pairings
    (hW : IsCylindricalWiener 𝓕 P W) (f g h a b c : cylindricalIntervalClosure E) :
    inner ℝ (wickCubicLp hW f g h) (wickCubicLp hW a b c) =
      inner ℝ f a * inner ℝ g b * inner ℝ h c + inner ℝ f a * inner ℝ g c * inner ℝ h b +
      inner ℝ f b * inner ℝ g a * inner ℝ h c + inner ℝ f b * inner ℝ g c * inner ℝ h a +
      inner ℝ f c * inner ℝ g a * inner ℝ h b + inner ℝ f c * inner ℝ g b * inner ℝ h a := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
        (hW.cylindricalIntegration h ω) (inner ℝ f g) (inner ℝ f h) (inner ℝ g h) *
      wickCubic (hW.cylindricalIntegration a ω) (hW.cylindricalIntegration b ω)
        (hW.cylindricalIntegration c ω) (inner ℝ a b) (inner ℝ a c) (inner ℝ b c) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_wickCubicLp hW f g h, ae_wickCubicLp hW a b c] with ω hu hv
      rw [RCLike.inner_apply, conj_trivial, hu, hv, mul_comm]
    _ = _ := hW.integral_wickCubic_mul_wickCubic_cylindricalIntegration f g h a b c

/-- Internal. When the last row on the right is orthogonal to all three rows on the left,
each of the six cross-pairings in the cubic covariance is zero. -/
theorem cutoffWick_inner_eq_zero_of_last_row
    (hW : IsCylindricalWiener 𝓕 P W) (f g h a b c : cylindricalIntervalClosure E)
    (hf : inner ℝ f c = 0) (hg : inner ℝ g c = 0) (hh : inner ℝ h c = 0) :
    inner ℝ (wickCubicLp hW f g h) (wickCubicLp hW a b c) = 0 := by
  rw [cutoffWick_inner_pairings]
  simp [hf, hg, hh]

/-- Internal. A trilinear expression of three vectors with tested Wiener rows has genuine
copy-variable expectations. After subtracting them, each scalar test is in third chaos. -/
theorem cutoffWick_trilinearPointwise (hW : IsCylindricalWiener 𝓕 P W)
    {G ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] G)
    {X Y Z : Ω → E} (f g h : ι → cylindricalIntervalClosure E)
    (hX : ∀ a, (fun ω => inner ℝ (e a) (X ω)) =ᵐ[P] hW.cylindricalIntegration (f a))
    (hY : ∀ b, (fun ω => inner ℝ (e b) (Y ω)) =ᵐ[P] hW.cylindricalIntegration (g b))
    (hZ : ∀ c, (fun ω => inner ℝ (e c) (Z ω)) =ᵐ[P] hW.cylindricalIntegration (h c)) :
    let F (u v w : Ω) := B (X u) (Y v) (Z w)
    (∀ ω, Integrable (fun η => F η η ω) P ∧ Integrable (fun η => F η ω η) P ∧
      Integrable (fun η => F ω η η) P) ∧
    ∀ ℓ : G →L[ℝ] ℝ,
      let U : Lp ℝ 2 P := ∑ j : ι × ι × ι, ℓ (B (e j.1) (e j.2.1) (e j.2.2)) •
        wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2)
      U ∈ thirdChaos hW ∧
        (fun ω => ℓ (F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
          (∫ η, F ω η η ∂P))) =ᵐ[P] U := by
  classical
  intro F
  let J := ι × ι × ι
  let b (j : J) := B (e j.1) (e j.2.1) (e j.2.2)
  let c (j : J) (x y z : Ω) :=
    inner ℝ (e j.1) (X x) * inner ℝ (e j.2.1) (Y y) * inner ℝ (e j.2.2) (Z z)
  have hEq (x y z : Ω) : F x y z = ∑ j : J, c j x y z • b j := by
    change B (X x) (Y y) (Z z) = _
    simp only [J, Fintype.sum_prod_type, b, c]
    conv_lhs => rw [← e.sum_repr' (X x), ← e.sum_repr' (Y y), ← e.sum_repr' (Z z)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul, mul_assoc]
    let H (a b c : ι) :=
      (inner ℝ (e a) (X x) * (inner ℝ (e b) (Y y) * inner ℝ (e c) (Z z))) •
        B (e a) (e b) (e c)
    have hrev (a b c : ι) :
        (inner ℝ (e c) (Z z) * (inner ℝ (e b) (Y y) * inner ℝ (e a) (X x))) •
          B (e a) (e b) (e c) = H a b c := by
      dsimp only [H]
      congr 1
      ring
    simp only [hrev]
    change (∑ c, ∑ b, ∑ a, H a b c) = ∑ a, ∑ b, ∑ c, H a b c
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, ∑ a, ∑ c, H a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hc (j : J) := cutoffWick_testedTriple hW (hX j.1) (hY j.2.1) (hZ j.2.2)
  have hi₁₂ (ω : Ω) (j : J) : Integrable (fun η => c j η η ω • b j) P :=
    ((hc j).1 ω).1.smul_const _
  have hi₁₃ (ω : Ω) (j : J) : Integrable (fun η => c j η ω η • b j) P :=
    ((hc j).1 ω).2.1.smul_const _
  have hi₂₃ (ω : Ω) (j : J) : Integrable (fun η => c j ω η η • b j) P :=
    ((hc j).1 ω).2.2.smul_const _
  refine ⟨fun ω => ⟨?_, ?_, ?_⟩, fun ℓ => ⟨?_, ?_⟩⟩
  · simpa only [hEq] using integrable_finsetSum Finset.univ (fun j _ => hi₁₂ ω j)
  · simpa only [hEq] using integrable_finsetSum Finset.univ (fun j _ => hi₁₃ ω j)
  · simpa only [hEq] using integrable_finsetSum Finset.univ (fun j _ => hi₂₃ ω j)
  · exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (wickCubicLp_mem_thirdChaos hW _ _ _)
  · let U (j : J) := ℓ (b j) • wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2)
    have hu (j : J) := Lp.coeFn_smul (ℓ (b j)) (wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ U, ae_all_iff.2 hu,
      ae_all_iff.2 fun j => (hc j).2] with ω hSum hU hC
    change ℓ (F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
      (∫ η, F ω η η ∂P)) = (∑ j, U j) ω
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun j _ => hi₁₂ ω j),
      integral_finsetSum _ (fun j _ => hi₁₃ ω j),
      integral_finsetSum _ (fun j _ => hi₂₃ ω j), hSum]
    simp only [integral_smul_const, map_sub, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he := hC j
    change c j ω ω ω - (∫ η, c j η η ω ∂P) - (∫ η, c j η ω η ∂P) -
      (∫ η, c j ω η η ∂P) = wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2) ω at he
    rw [show U j ω = _ from hU j, Pi.smul_apply, ← he]
    simp only [map_smul, smul_eq_mul]
    ring

end Scalar

section Fubini

variable {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure A} {P : Measure Ω} [SFinite μ] [SFinite P]

/-- Internal. Integrating a repeated-input slice in the original probability law commutes
with the parameter integral and gives an integrable copy-variable section almost surely. -/
theorem cutoffWick_copyIntegral
    {G : A → Ω → Ω → E}
    (hG : Integrable (fun p : (A × Ω) × Ω => G p.1.1 p.1.2 p.2) ((μ.prod P).prod P)) :
    ∀ᵐ ω ∂P, Integrable (fun η => ∫ a, G a ω η ∂μ) P ∧
      (∫ η, ∫ a, G a ω η ∂μ ∂P) = ∫ a, ∫ η, G a ω η ∂P ∂μ := by
  have ha : MeasurePreserving (fun p : Ω × (A × Ω) => ((p.1, p.2.1), p.2.2))
      (P.prod (μ.prod P)) ((P.prod μ).prod P) :=
    (measurePreserving_prodAssoc P μ P).symm
  have hb : MeasurePreserving (fun p : (Ω × A) × Ω => (p.1.swap, p.2))
      ((P.prod μ).prod P) ((μ.prod P).prod P) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id P)
  have hperm : MeasurePreserving (fun p : Ω × (A × Ω) => ((p.2.1, p.1), p.2.2))
      (P.prod (μ.prod P)) ((μ.prod P).prod P) := hb.comp ha
  have hG' := (hperm.integrable_comp_of_integrable hG).prod_right_ae
  filter_upwards [hG'] with ω hω
  change Integrable (fun p : A × Ω => G p.1 ω p.2) (μ.prod P) at hω
  exact ⟨hω.integral_prod_right,
    (integral_integral_swap (f := fun a η => G a ω η) hω).symm⟩

end Fubini

section IntegratedScalar

variable {A E Ω : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {μ : Measure A} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem memLp_two_average {B : Type*} [MeasurableSpace B] {ν : Measure B}
    {D : B × Ω → ℝ} (hD : Measurable D) (hD₂ : MemLp D 2 (ν.prod P)) :
    MemLp (fun b => ∫ ω, D (b, ω) ∂P) 2 ν := by
  have hm := hD.stronglyMeasurable.integral_prod_right' (ν := P)
  change eLpNorm _ 2 ν < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hm.aestronglyMeasurable]
  have hle (b : B) : ‖∫ ω, D (b, ω) ∂P‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ ω, ‖D (b, ω)‖ₑ ^ (2 : ℝ) ∂P := by
    have hb : AEStronglyMeasurable (fun ω => D (b, ω)) P :=
      (hD.comp (measurable_const.prodMk measurable_id :
      Measurable (fun ω : Ω => (b, ω)))).aestronglyMeasurable
    have h := (enorm_integral_le_lintegral_enorm (fun ω => D (b, ω))).trans
      (lintegral_enorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (μ := P) (f := fun ω => D (b, ω))))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp), ENNReal.toReal_ofNat]
      at h
    · have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] using h'
    · exact hb
  have htop := hD₂.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hD₂.aestronglyMeasurable] at htop
  simp only [ENNReal.toReal_ofNat] at *
  refine (ENNReal.rpow_le_rpow (lintegral_mono hle) (by norm_num)).trans_lt ?_
  rw [← lintegral_prod _ (hD.enorm.pow_const (2 : ℝ)).aemeasurable]
  exact htop

private theorem memLp_cubic_product {B : Type*} [MeasurableSpace B] {ν : Measure B}
    {X Y Z : B → ℝ} (hX : MemLp X 6 ν) (hY : MemLp Y 6 ν) (hZ : MemLp Z 6 ν) :
    MemLp (fun a => X a * Y a * Z a) 2 ν := by
  have holder {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
      (h : p⁻¹ + q⁻¹ = r⁻¹) : HolderTriple (ofReal p) (ofReal q) (ofReal r) := by
    constructor
    rw [← ofReal_inv_of_pos hp, ← ofReal_inv_of_pos hq, ← ofReal_inv_of_pos hr,
      ← ofReal_add (by positivity) (by positivity), h]
  let : HolderTriple (6 : ℝ≥0∞) 6 3 := by
    convert holder (p := 6) (q := 6) (r := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1 <;> norm_num
  let : HolderTriple (3 : ℝ≥0∞) 6 2 := by
    convert holder (p := 3) (q := 6) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1 <;> norm_num
  have hXY : MemLp (fun a => X a * Y a) 3 ν := hX.fun_mul hY
  exact hXY.fun_mul hZ

/-- Internal. The centered parameter integral of three tested Gaussian factors is represented
in the closed third chaos. All three copy integrals involved are genuine almost surely. -/
theorem cutoffWick_integral_testedTriple (hW : IsCylindricalWiener 𝓕 P W)
    {X Y Z : A × Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hX₆ : MemLp X 6 (μ.prod P)) (hY₆ : MemLp Y 6 (μ.prod P))
    (hZ₆ : MemLp Z 6 (μ.prod P))
    (f g h : A → cylindricalIntervalClosure E)
    (hRows : ∀ᵐ a ∂μ,
      (fun ω => X (a, ω)) =ᵐ[P] hW.cylindricalIntegration (f a) ∧
      (fun ω => Y (a, ω)) =ᵐ[P] hW.cylindricalIntegration (g a) ∧
      (fun ω => Z (a, ω)) =ᵐ[P] hW.cylindricalIntegration (h a)) :
    let F (u v w : Ω) := ∫ a, X (a, u) * Y (a, v) * Z (a, w) ∂μ
    (∀ᵐ ω ∂P, Integrable (fun η => F η η ω) P ∧
      Integrable (fun η => F η ω η) P ∧ Integrable (fun η => F ω η η) P) ∧
    ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
      ((fun ω => F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
        (∫ η, F ω η η ∂P)) =ᵐ[P] U) ∧
      (Integrable (fun a => wickCubicLp hW (f a) (g a) (h a)) μ →
        U = ∫ a, wickCubicLp hW (f a) (g a) (h a) ∂μ) := by
  intro F
  let ν := μ.prod P
  let s (p : (A × Ω) × Ω) := (p.1.1, p.2)
  have hs : MeasurePreserving s (ν.prod P) ν := by
    have h₁ := measurePreserving_prodAssoc μ P P
    have h₂ : MeasurePreserving (fun p : A × (Ω × Ω) => (p.1, p.2.2))
        (μ.prod (P.prod P)) (μ.prod P) := by
      exact (MeasurePreserving.id μ).prod measurePreserving_snd
    exact h₂.comp h₁
  let F₀ (p : A × Ω) := X p * Y p * Z p
  let F₁₂ (p : (A × Ω) × Ω) := X (s p) * Y (s p) * Z p.1
  let F₁₃ (p : (A × Ω) × Ω) := X (s p) * Y p.1 * Z (s p)
  let F₂₃ (p : (A × Ω) × Ω) := X p.1 * Y (s p) * Z (s p)
  have h₁₂ : MemLp F₁₂ 2 (ν.prod P) :=
    memLp_cubic_product (hX₆.comp_measurePreserving hs) (hY₆.comp_measurePreserving hs)
      (hZ₆.comp_fst P)
  have h₁₃ : MemLp F₁₃ 2 (ν.prod P) :=
    memLp_cubic_product (hX₆.comp_measurePreserving hs) (hY₆.comp_fst P)
      (hZ₆.comp_measurePreserving hs)
  have h₂₃ : MemLp F₂₃ 2 (ν.prod P) :=
    memLp_cubic_product (hX₆.comp_fst P) (hY₆.comp_measurePreserving hs)
      (hZ₆.comp_measurePreserving hs)
  have hm₀ : Measurable F₀ := (hXm.mul hYm).mul hZm
  have hm₁₂ : Measurable F₁₂ :=
    ((hXm.comp hs.measurable).mul (hYm.comp hs.measurable)).mul (hZm.comp measurable_fst)
  have hm₁₃ : Measurable F₁₃ :=
    ((hXm.comp hs.measurable).mul (hYm.comp measurable_fst)).mul (hZm.comp hs.measurable)
  have hm₂₃ : Measurable F₂₃ :=
    ((hXm.comp measurable_fst).mul (hYm.comp hs.measurable)).mul (hZm.comp hs.measurable)
  let R (p : A × Ω) := F₀ p - (∫ η, F₁₂ (p, η) ∂P) -
    (∫ η, F₁₃ (p, η) ∂P) - (∫ η, F₂₃ (p, η) ∂P)
  have hm : Measurable R :=
    ((hm₀.sub hm₁₂.stronglyMeasurable.integral_prod_right'.measurable).sub
      hm₁₃.stronglyMeasurable.integral_prod_right'.measurable).sub
      hm₂₃.stronglyMeasurable.integral_prod_right'.measurable
  have hR : MemLp R 2 ν :=
    (((memLp_cubic_product hX₆ hY₆ hZ₆).sub (memLp_two_average hm₁₂ h₁₂)).sub
      (memLp_two_average hm₁₃ h₁₃)).sub (memLp_two_average hm₂₃ h₂₃)
  let J (a : A) := wickCubicLp hW (f a) (g a) (h a)
  have hJ : ∀ᵐ a ∂μ, (fun ω => R (a, ω)) =ᵐ[P] J a := by
    filter_upwards [hRows] with a ha
    exact (cutoffWick_testedTriple hW ha.1 ha.2.1 ha.2.2).2
  obtain ⟨U, hU, hUE, _, _⟩ :=
    integral_thirdChaos_moment_bound hW hm hR
      (hJ.mono fun a ha => ⟨J a, wickCubicLp_mem_thirdChaos hW _ _ _, ha⟩) (p := 2) le_rfl
  have b₁₂ := h₁₂.integrable (by norm_num)
  have b₁₃ := h₁₃.integrable (by norm_num)
  have b₂₃ := h₂₃.integrable (by norm_num)
  have c₁₂ := cutoffWick_copyIntegral (G := fun a ω η => F₁₂ ((a, ω), η)) b₁₂
  have c₁₃ := cutoffWick_copyIntegral (G := fun a ω η => F₁₃ ((a, ω), η)) b₁₃
  have c₂₃ := cutoffWick_copyIntegral (G := fun a ω η => F₂₃ ((a, ω), η)) b₂₃
  refine ⟨?_, U, hU, ?_, ?_⟩
  · filter_upwards [c₁₂, c₁₃, c₂₃] with ω ht₁₂ ht₁₃ ht₂₃
    exact ⟨ht₁₂.1, ht₁₃.1, ht₂₃.1⟩
  · have i₀ := ((memLp_cubic_product hX₆ hY₆ hZ₆).integrable (by norm_num)).prod_left_ae
    filter_upwards [hUE, c₁₂, c₁₃, c₂₃, i₀, b₁₂.integral_prod_left.prod_left_ae,
      b₁₃.integral_prod_left.prod_left_ae, b₂₃.integral_prod_left.prod_left_ae]
      with ω hw ht₁₂ ht₁₃ ht₂₃ h₀ h₁ h₂ h₃
    change (∫ a, F₀ (a, ω) ∂μ) -
      (∫ η, ∫ a, F₁₂ ((a, ω), η) ∂μ ∂P) -
      (∫ η, ∫ a, F₁₃ ((a, ω), η) ∂μ ∂P) -
      (∫ η, ∫ a, F₂₃ ((a, ω), η) ∂μ ∂P) = U ω
    rw [ht₁₂.2, ht₁₃.2, ht₂₃.2, ← hw]
    change Integrable (fun a => F₀ (a, ω)) μ at h₀
    symm
    exact (integral_sub ((h₀.sub h₁).sub h₂) h₃).trans
      (congrArg (· - ∫ a, ∫ η, F₂₃ ((a, ω), η) ∂P ∂μ)
        ((integral_sub (h₀.sub h₁) h₂).trans
          (congrArg (· - ∫ a, ∫ η, F₁₃ ((a, ω), η) ∂P ∂μ) (integral_sub h₀ h₁))))
  · intro hInt
    have hEq := (integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hm hJ).2
    exact Lp.ext (hUE.symm.trans hEq)

end IntegratedScalar

section TwoNoiseKernel

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Z" => ℝ × Torus2
local notation "Cover" => Fin 2 → ℝ
local notation "Lift" => ℝ × Cover × ℝ × Cover

private def twoNoiseDomain (T : ℝ) : Set (Z × Z) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ T}

private theorem measurableSet_twoNoiseDomain (T : ℝ) : MeasurableSet (twoNoiseDomain T) :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_lt (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const))

/-- Internal. The actual value or first covariant derivative of a cutoff kernel, restricted
to positive source times before its terminal point. The terminal argument comes first. -/
@[expose] noncomputable def cutoffDerivativeSourceKernel (I : Inputs S χ Ω) (m j : ℕ)
    (w : Option (Fin 2)) (z v : Z) : Y →L[ℝ] Y :=
  {p : Z × Z | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ I.T}.indicator
    (fun p : Z × Z =>
      cutoffLinearWordKernel I m j (w.elim [] fun k => [some k])
        p.1.1 p.1.2 p.2.1 p.2.2) (z, v)

/-- Internal. The unsymmetrized two-noise kernel, evaluated on two input vectors. -/
@[expose] noncomputable def cutoffDerivativeTwoNoiseKernel (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i j l : ℕ) (t : ℝ) (x : Torus2)
    (a b : Y) (p : Z × Z) : Y :=
  ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
    dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2
      (Q (cutoffDerivativeSourceKernel I m j none z p.1 a)
        (cutoffDerivativeSourceKernel I m l (some k) z p.2 b))

private noncomputable def derivativeTorusLift (x : Torus2) : Cover :=
  fun i => ((AddCircle.measurableEquivIoc (2 * Real.pi) (0 : ℝ) (x i)).1 : ℝ)

private theorem measurable_derivativeTorusLift : Measurable derivativeTorusLift :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp (measurable_pi_apply i))

private theorem torusProj_derivativeTorusLift (x : Torus2) :
    torusProj (derivativeTorusLift x) = x := by
  funext i
  exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0)

private theorem stronglyMeasurable_windowedKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : OperatorKernel E} {T : ℝ} (hK : IsPositiveGapSmooth K T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    StronglyMeasurable ((twoNoiseDomain T).indicator (fun p : Z × Z =>
      g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 p.1.2)) := by
  let : MeasurableSpace (E →L[ℝ] E) := borel _
  let : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  let D := twoNoiseDomain T
  let L (p : D) : Lift :=
    (p.1.2.1, derivativeTorusLift p.1.2.2, p.1.1.1, derivativeTorusLift p.1.1.2)
  let K' (p : Lift) := K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let A := {p : Lift | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}
  have hm : Measurable L := by
    have hm₀ := measurable_snd.comp (measurable_subtype_coe : Measurable ((↑) : D → Z × Z))
    have hm₁ := measurable_fst.comp (measurable_subtype_coe : Measurable ((↑) : D → Z × Z))
    exact (measurable_fst.comp hm₀).prodMk
      ((measurable_derivativeTorusLift.comp (measurable_snd.comp hm₀)).prodMk
        ((measurable_fst.comp hm₁).prodMk
          (measurable_derivativeTorusLift.comp (measurable_snd.comp hm₁))))
  have hL : ∀ p : D, L p ∈ A := fun p => p.2
  have hL' : Measurable (fun p : D => (⟨L p, hL p⟩ : A)) := hm.subtype_mk
  have hmK : Measurable (fun p : D => K p.1.2.1 p.1.2.2 p.1.1.1 p.1.1.2) := by
    have h := (continuousOn_iff_continuous_domRestrict.1
      (show ContinuousOn K' A from hK.continuousOn)).measurable.comp hL'
    convert h using 1
    funext p
    change _ = K p.1.2.1 (torusProj (derivativeTorusLift p.1.2.2)) p.1.1.1
      (torusProj (derivativeTorusLift p.1.1.2))
    rw [torusProj_derivativeTorusLift, torusProj_derivativeTorusLift]
  have hmG : Measurable (fun p : D => g (p.1.1.1 - p.1.2.1)) :=
    hg.measurable.comp (((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)).comp measurable_subtype_coe)
  apply Measurable.stronglyMeasurable
  apply measurable_of_restrict_of_restrict_compl (measurableSet_twoNoiseDomain T)
  · convert hmG.smul hmK using 1
    funext p
    exact indicator_of_mem p.2 _
  · have hzero : ∀ p : (↑(Dᶜ : Set (Z × Z))), (twoNoiseDomain T).indicator (fun p : Z × Z =>
        g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 p.1.2) p.1 = 0 :=
      fun p => indicator_of_notMem p.2 _
    change Measurable (fun p : (↑(Dᶜ : Set (Z × Z))) =>
      (twoNoiseDomain T).indicator (fun p : Z × Z =>
        g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 p.1.2) p.1)
    simp only [hzero]
    exact measurable_const

private theorem derivative_torusProj_translate (x : Cover) (k : Fin 2) (r : ℝ) :
    torusProj (x + r • Pi.single k 1) =
      torusProj x + Pi.single k (r : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases h : i = k
  · subst i
    simp [torusProj]
  · simp [torusProj, h]

private theorem stronglyMeasurable_windowedKernel_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : OperatorKernel E} {T : ℝ} (hK : IsPositiveGapSmooth K T)
    {g : ℝ → ℝ} (hg : Continuous g) (k : Fin 2) :
    StronglyMeasurable ((twoNoiseDomain T).indicator (fun p : Z × Z =>
      torusPartial k (fun y => g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 y) p.1.2)) := by
  let : MeasurableSpace (E →L[ℝ] E) := borel _
  let : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  let D := twoNoiseDomain T
  let F := D.indicator (fun p : Z × Z => g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 p.1.2)
  have hF : Measurable F := (stronglyMeasurable_windowedKernel hK hg).measurable
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => (show r i ≠ 0 from by dsimp [r]; positivity)⟩
  let A (i : ℕ) (p : Z × Z) := (r i)⁻¹ •
    (F ((p.1.1, p.1.2 + Pi.single k (r i : AddCircle (2 * Real.pi))), p.2) - F p)
  have hA (i : ℕ) : Measurable (A i) := by
    have hm : Measurable (fun p : Z × Z =>
        ((p.1.1, p.1.2 + Pi.single k (r i : AddCircle (2 * Real.pi))), p.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk measurable_snd
    exact ((hF.comp hm).sub hF).const_smul (r i)⁻¹
  apply Measurable.stronglyMeasurable
  apply measurable_of_tendsto_metrizable hA
  refine tendsto_pi_nhds.2 fun p => ?_
  by_cases hp : p ∈ D
  · let f (y : Torus2) := g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 y
    obtain ⟨x, hx⟩ := torusProj_surjective p.1.2
    obtain ⟨y, hy⟩ := torusProj_surjective p.2.2
    let L (z : Cover) : Lift := (p.2.1, y, p.1.1, z)
    have hL : ContDiff ℝ 1 L :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hSmooth : ContDiff ℝ 1 (f ∘ torusProj) := by
      apply contDiffOn_univ.1
      have hK₁ : ContDiffOn ℝ 1 (fun p : Lift =>
          K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
          {p : Lift | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} := hK.of_le (by simp)
      have h₁ := hK₁.comp (s := univ) hL.contDiffOn
        (fun _ _ => hp)
      change ContDiffOn ℝ 1 (fun z => f (torusProj z)) univ
      simpa only [f, Function.comp_apply, L, hy] using h₁.const_smul (g (p.1.1 - p.2.1))
    have hCurve : DifferentiableAt ℝ
        (fun a : ℝ => f (p.1.2 + Pi.single k (a : AddCircle (2 * Real.pi)))) 0 := by
      have hLine : HasDerivAt (fun t : ℝ => x + t • Pi.single k (1 : ℝ))
          (Pi.single k 1) 0 := by
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x)
      have h₁ := (hSmooth.differentiable (by simp)).differentiableAt.comp 0 hLine.differentiableAt
      simpa only [Function.comp_def, derivative_torusProj_translate, hx] using h₁
    have hder := (hasDerivAt_iff_tendsto_slope.1 hCurve.hasDerivAt).comp hr
    rw [indicator_of_mem hp]
    refine hder.congr' (Eventually.of_forall fun i => ?_)
    have hi : ((p.1.1, p.1.2 + Pi.single k (r i : AddCircle (2 * Real.pi))), p.2) ∈ D := hp
    simp only [A, F, indicator_of_mem hp, indicator_of_mem hi, slope_def_module,
      sub_zero, AddCircle.coe_zero, Pi.single_zero, add_zero, Function.comp_apply, f]
  · rw [indicator_of_notMem hp]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have hi : ((p.1.1, p.1.2 + Pi.single k (r i : AddCircle (2 * Real.pi))), p.2) ∉ D := hp
    simp only [A, F, indicator_of_notMem hp, indicator_of_notMem hi, sub_self, smul_zero]

private theorem stronglyMeasurable_bilinear {A E F G : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {e : A → E} {f : A → F} (he : StronglyMeasurable e) (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun a => B (e a) (f a)) :=
  B.continuous₂.comp_stronglyMeasurable (he.prodMk hf)

/-- Internal. The actual restricted value and covariant derivative kernels are jointly
strongly measurable in both space-time points, including the right terminal face. -/
theorem stronglyMeasurable_cutoffDerivativeSourceKernel (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : Option (Fin 2)) :
    StronglyMeasurable (fun p : Z × Z => cutoffDerivativeSourceKernel I m j w p.1 p.2) := by
  classical
  let K := yKernel I.q I.p
  let g (r : ℝ) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) r * χ (((2 : ℝ) ^ j) ^ 2 * r)
  let D := twoNoiseDomain I.T
  let F := D.indicator (fun p : Z × Z => g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 p.1.2)
  have hK : IsPositiveGapSmooth K I.T :=
    isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hg : Continuous g :=
    (hI.2.2.2.1.1.continuous.comp (continuous_const.mul continuous_id)).mul
      (hχ.1.continuous.comp (continuous_const.mul continuous_id))
  have hF : StronglyMeasurable F := stronglyMeasurable_windowedKernel hK hg
  have hKernel (p : Z × Z) (y : Torus2) :
      lagLocalizedCovariantHeatKernel K I.ρ χ (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j)
        p.1.1 y p.2.1 p.2.2 = g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 y := rfl
  cases w with
  | none =>
    simpa only [cutoffDerivativeSourceKernel, Option.elim_none, cutoffLinearWordKernel,
      mixedKernelRow, List.replicate_zero, List.map_nil, List.nil_append,
      spaceTimeDerivativeWord, hKernel, F, D, twoNoiseDomain, K] using hF
  | some k =>
    let A := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
    let B := A.piecewise (fun p : Z => I.B p.1 p.2 k) (fun _ => 0)
    let : MeasurableSpace 𝔤 := borel 𝔤
    let : BorelSpace 𝔤 := ⟨rfl⟩
    have hbLift := hI.2.2.2.2.1.1.2.1.1
    have hb : ContinuousOn (fun p : Z => I.B p.1 p.2) A :=
      continuousOn_torus_slab_of_lift hbLift.continuousOn
    have hB : StronglyMeasurable B := by
      have hBk : ContinuousOn (fun p : Z => I.B p.1 p.2 k) A :=
        (PiLp.continuous_apply 2 _ k).comp_continuousOn hb
      exact (hBk.measurable_piecewise (continuousOn_const (c := (0 : 𝔤)))
        (measurableSet_Ioc.prod MeasurableSet.univ)).stronglyMeasurable
    let P := D.indicator (fun p : Z × Z =>
      torusPartial k (fun y => g (p.1.1 - p.2.1) • K p.2.1 p.2.2 p.1.1 y) p.1.2)
    have hP : StronglyMeasurable P := stronglyMeasurable_windowedKernel_partial hK hg k
    let BAct := (kernelTerminalAction (yAct S)).toContinuousBilinearMap
    have hAct : StronglyMeasurable (fun p : Z × Z => BAct (B p.1) (F p)) :=
      stronglyMeasurable_bilinear BAct (hB.comp_measurable measurable_fst) hF
    convert hP.add hAct using 1
    symm
    funext p
    change P p + BAct (B p.1) (F p) = _
    by_cases hp : p ∈ D
    · have hp' : p.1 ∈ A := ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, mem_univ _⟩
      rw [show P p = _ from indicator_of_mem hp _, show F p = _ from indicator_of_mem hp _,
        show B p.1 = I.B p.1.1 p.1.2 k by simp only [B, Set.piecewise_eq_of_mem _ _ _ hp']]
      change _ = D.indicator (fun p : Z × Z =>
        cutoffLinearWordKernel I m j [some k] p.1.1 p.1.2 p.2.1 p.2.2) p
      rw [indicator_of_mem hp]
      simp only [cutoffLinearWordKernel, mixedKernelRow, List.replicate_zero, List.map_nil,
        List.nil_append, spaceTimeDerivativeWord, covD, hKernel, K, BAct,
        LinearMap.toContinuousBilinearMap_apply]
    · rw [show P p = 0 from indicator_of_notMem hp _, show F p = 0 from indicator_of_notMem hp _]
      change _ = D.indicator (fun p : Z × Z =>
        cutoffLinearWordKernel I m j [some k] p.1.1 p.1.2 p.2.1 p.2.2) p
      rw [indicator_of_notMem hp]
      simp

/-- Internal. The two legs of the unsymmetrized kernel are the adjoints of the actual
cylindrical value and covariant derivative rows on the time-space noise domain. -/
theorem exists_ae_cutoffDerivative_sourceRows (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : Option (Fin 2)) (z : Z) (hz : z.1 ∈ Ioc 0 I.T) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ a, (F a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
        (cutoffDerivativeSourceKernel I m j w z v).adjoint (stdOrthonormalBasis ℝ Y a)) ∧
      (fun ω => w.elim ((I.D ϰ ω m).ansatz.linear j z.1 z.2)
        (fun k => covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2))
        =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral F := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, hF, hEq⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j
    (w.elim [] fun k => [some k]) hz z.2
  refine ⟨F, fun a => ?_, ?_⟩
  · have hne : ∀ᵐ v ∂(volume : Measure Z), v.1 ≠ z.1 := by
      rw [ae_iff]
      rw [show {a : Z | ¬a.1 ≠ z.1} = ({z.1} : Set ℝ) ×ˢ (univ : Set Torus2) by
        ext a
        simp]
      simp [Measure.volume_eq_prod]
    filter_upwards [hF a, hne] with v hv hnot
    rw [hv, cylindricalKernelRowOn]
    change _ = ((twoNoiseDomain I.T).indicator (fun p : Z × Z =>
      cutoffLinearWordKernel I m j (w.elim [] fun k => [some k])
        p.1.1 p.1.2 p.2.1 p.2.2) (z, v)).adjoint _
    by_cases hs : v.1 ∈ Ioc 0 z.1
    · have hd : (z, v) ∈ twoNoiseDomain I.T :=
        ⟨hs.1, lt_of_le_of_ne hs.2 hnot, hz.2⟩
      rw [indicator_of_mem hd, indicator_of_mem
        (show v ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1 from hs), cylindricalKernelRow_eq_adjoint]
    · have hd : (z, v) ∉ twoNoiseDomain I.T := fun h => hs ⟨h.1, h.2.1.le⟩
      rw [indicator_of_notMem hd, indicator_of_notMem
        (show v ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1 from hs)]
      simp
  · cases w <;> exact hEq

/-- Internal. Expand the unsymmetrized kernel into products of the two tested
adjoint columns, with the actual outer Duhamel operator as the coefficient. -/
theorem cutoffDerivativeTwoNoiseKernel_eq_adjointSum (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i j l : ℕ) (t : ℝ) (x : Torus2)
    (a b : Y) (p : Z × Z) :
    let e := stdOrthonormalBasis ℝ Y
    cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b p =
      ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
        ∑ r, ∑ s,
          (inner ℝ ((cutoffDerivativeSourceKernel I m j none z p.1).adjoint (e r)) a *
            inner ℝ ((cutoffDerivativeSourceKernel I m l (some k) z p.2).adjoint (e s)) b) •
          dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2 (Q (e r) (e s)) := by
  classical
  intro e
  apply integral_congr_ae
  apply ae_of_all
  intro z
  let F := cutoffDerivativeSourceKernel I m j none z p.1
  let G := cutoffDerivativeSourceKernel I m l (some k) z p.2
  let K := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2
  change K (Q (F a) (G b)) = ∑ r, ∑ s,
    (inner ℝ (F.adjoint (e r)) a * inner ℝ (G.adjoint (e s)) b) • K (Q (e r) (e s))
  simp_rw [ContinuousLinearMap.adjoint_inner_left]
  conv_lhs => rw [← e.sum_repr' (F a), ← e.sum_repr' (G b)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [mul_comm]

private noncomputable def derivativeBandGaussian (c N : ℝ) (p : Z × Z) : ℝ≥0∞ :=
  (Icc 0 (16 / N ^ 2)).indicator (fun _ => 1) (p.1.1 - p.2.1) *
    ofReal (Real.exp (-(c * N ^ 2 * dist p.1.2 p.2.2 ^ 2)))

private theorem measurable_derivativeBandGaussian (c N : ℝ) :
    Measurable (derivativeBandGaussian c N) := by
  have ht : Measurable (fun p : Z × Z => p.1.1 - p.2.1) :=
    (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hx : Measurable (fun p : Z × Z => dist p.1.2 p.2.2) :=
    (measurable_snd.comp measurable_fst).dist (measurable_snd.comp measurable_snd)
  exact ((measurable_const.indicator measurableSet_Icc).comp ht).mul
    (measurable_ofReal.comp (((hx.pow_const 2).const_mul (c * N ^ 2)).neg.exp))

private theorem derivativeBandGaussian_le_one {c N : ℝ} (hc : 0 ≤ c) (p : Z × Z) :
    derivativeBandGaussian c N p ≤ 1 := by
  unfold derivativeBandGaussian
  have h₁ : (Icc 0 (16 / N ^ 2)).indicator (fun _ => (1 : ℝ≥0∞))
      (p.1.1 - p.2.1) ≤ 1 := by
    by_cases h : p.1.1 - p.2.1 ∈ Icc 0 (16 / N ^ 2)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact zero_le_one
  refine (mul_le_mul_left h₁ _).trans ?_
  rw [one_mul, ← ofReal_one]
  exact ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private theorem derivativeBandGaussian_mass {c N : ℝ} (hc : 0 < c) (hN : 0 < N) :
    (∀ z, (∫⁻ v, derivativeBandGaussian c N (z, v)) ≤ ofReal ((32 * Real.pi / c) / N ^ 4)) ∧
    (∀ v, (∫⁻ z, derivativeBandGaussian c N (z, v)) ≤ ofReal ((32 * Real.pi / c) / N ^ 4)) := by
  let D := (16 : ℝ) / N ^ 2
  let G (x y : Torus2) := ofReal (Real.exp (-(c * N ^ 2 * dist x y ^ 2)))
  have hg (x : Torus2) : Measurable (G x) := by
    exact measurable_ofReal.comp
      (Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2)
        |>.const_mul (c * N ^ 2) |>.neg)).measurable
  have hG (x : Torus2) : (∫⁻ y, G x y) ≤ ofReal (2 * Real.pi / (c * N ^ 2)) := by
    obtain ⟨hInt, hBound, _⟩ := integral_exp_neg_mul_dist_sq_rpow_le hc
      (q := 1) zero_lt_one hN x
    simp only [Real.rpow_one, one_mul] at hInt hBound
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ofReal_le_ofReal hBound
  have hProd (a b : ℝ) (hab : b - a = D) (x : Torus2) :
      (∫⁻ v : Z, (Icc a b).indicator (fun _ => (1 : ℝ≥0∞)) v.1 * G x v.2) ≤
        ofReal ((32 * Real.pi / c) / N ^ 4) := by
    rw [Measure.volume_eq_prod, lintegral_prod_mul
      (measurable_const.indicator measurableSet_Icc).aemeasurable (hg x).aemeasurable,
      lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, hab, one_mul]
    refine (mul_le_mul_right (hG x) _).trans_eq ?_
    rw [← ofReal_mul (show 0 ≤ D from by dsimp [D]; positivity)]
    congr 1
    dsimp only [D]
    field_simp [hN.ne', hc.ne']
    ring
  constructor
  · intro z
    refine le_trans ?_ (hProd (z.1 - D) z.1 (by ring) z.2)
    apply lintegral_mono
    intro v
    have he : z.1 - v.1 ∈ Icc 0 D ↔ v.1 ∈ Icc (z.1 - D) z.1 := by
      change (0 ≤ z.1 - v.1 ∧ z.1 - v.1 ≤ D) ↔ z.1 - D ≤ v.1 ∧ v.1 ≤ z.1
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    unfold derivativeBandGaussian
    change (Icc 0 D).indicator _ (z.1 - v.1) * G z.2 v.2 ≤
      (Icc (z.1 - D) z.1).indicator _ v.1 * G z.2 v.2
    by_cases hv : v.1 ∈ Icc (z.1 - D) z.1
    · rw [indicator_of_mem (he.mpr hv), indicator_of_mem hv]
    · rw [indicator_of_notMem (he.not.mpr hv), indicator_of_notMem hv]
  · intro v
    refine le_trans ?_ (hProd v.1 (v.1 + D) (by ring) v.2)
    apply lintegral_mono
    intro z
    have he : z.1 - v.1 ∈ Icc 0 D ↔ z.1 ∈ Icc v.1 (v.1 + D) := by
      change (0 ≤ z.1 - v.1 ∧ z.1 - v.1 ≤ D) ↔ v.1 ≤ z.1 ∧ z.1 ≤ v.1 + D
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    unfold derivativeBandGaussian
    change (Icc 0 D).indicator _ (z.1 - v.1) * G z.2 v.2 ≤
      (Icc v.1 (v.1 + D)).indicator _ z.1 * G v.2 z.2
    have hd : G z.2 v.2 = G v.2 z.2 := by dsimp only [G]; rw [dist_comm]
    rw [hd]
    by_cases hz : z.1 ∈ Icc v.1 (v.1 + D)
    · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (he.not.mpr hz), indicator_of_notMem hz]

private theorem twoNoise_real_min_le {K M N B : ℝ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    (_hB : 0 ≤ B) :
    min ((B / K ^ 2) ^ 2 * B * (B * N ^ 2))
      (min (B * (B / M ^ 2) ^ 2 * (B * N ^ 2)) (B * B * (B / N) ^ 2)) ≤
      B ^ 4 / (max K (max M N)) ^ 2 := by
  have ha {R : ℝ} (hR : 0 < R) (hNR : N ≤ R) :
      (B / R ^ 2) ^ 2 * B * (B * N ^ 2) ≤ B ^ 4 / R ^ 2 := by
    calc
      _ = (B ^ 4 / R ^ 2) * (N / R) ^ 2 := by field_simp [hR.ne']
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) ((div_le_one hR).2 hNR))
  rcases le_total (max M N) K with h | h
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (ha hK ((le_max_right _ _).trans h))
  · rw [max_eq_right h]
    rcases le_total N M with h' | h'
    · rw [max_eq_left h']
      refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
      rw [mul_comm B ((B / M ^ 2) ^ 2)]
      exact ha hM h'
    · rw [max_eq_right h']
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq
        (by field_simp [hN.ne'])

private theorem scaledBandGaussian_mass {c N L : ℝ} (hc : 0 < c) (hN : 0 < N) (hL : 0 ≤ L) :
    let B := 32 * Real.pi / c
    let H := fun p : Z × Z => ofReal L * derivativeBandGaussian c N p
    (∀ z, (∫⁻ v, H (z, v)) ≤ ofReal (L * (B / N ^ 4))) ∧
    (∀ v, (∫⁻ z, H (z, v)) ≤ ofReal (L * (B / N ^ 4))) ∧
    (∀ z, (∫⁻ v, H (z, v) ^ 2) ≤ ofReal (L ^ 2 * (B / N ^ 4))) := by
  intro B H
  obtain ⟨hRight, hLeft⟩ := derivativeBandGaussian_mass hc hN
  have hMeas := measurable_derivativeBandGaussian c N
  have hMeasRight (z : Z) : Measurable (fun v : Z => derivativeBandGaussian c N (z, v)) :=
    hMeas.comp (measurable_prodMk_left (x := z))
  have hMeasLeft (v : Z) : Measurable (fun z : Z => derivativeBandGaussian c N (z, v)) :=
    hMeas.comp (measurable_prodMk_right (y := v))
  refine ⟨fun z => ?_, fun v => ?_, fun z => ?_⟩
  · dsimp only [H]
    rw [lintegral_const_mul _ (hMeasRight z), ofReal_mul hL]
    exact mul_le_mul_right (hRight z) _
  · dsimp only [H]
    rw [lintegral_const_mul _ (hMeasLeft v), ofReal_mul hL]
    exact mul_le_mul_right (hLeft v) _
  · dsimp only [H]
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ ((hMeasRight z).pow_const 2),
      ofReal_mul (sq_nonneg L), ofReal_pow hL]
    exact mul_le_mul_right ((lintegral_mono fun v => by
      rw [pow_two]
      exact mul_le_of_le_one_right' (derivativeBandGaussian_le_one hc.le (z, v))).trans
        (hRight z)) _

private theorem twoNoise_bandGaussian_sq_le {c K M N : ℝ} (hc : 0 < c)
    (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    (μ : Measure Z) (hμ : μ ≤ volume) [SFinite μ] (tx : Z) :
    let B := 32 * Real.pi / c
    let A := fun z : Z => ofReal (K ^ 2) * derivativeBandGaussian c K (tx, z)
    let F := fun p : Z × Z => ofReal (M ^ 2) * derivativeBandGaussian c M p
    let G := fun p : Z × Z => ofReal (N ^ 3) * derivativeBandGaussian c N p
    (∫⁻ p : Z × Z, (∫⁻ z, A z * F (z, p.1) * G (z, p.2) ∂μ) ^ 2
      ∂(volume : Measure Z).prod volume) ≤ ofReal (B ^ 4 / max K (max M N) ^ 2) := by
  intro B A F G
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hK₁, _, hK₂⟩ := scaledBandGaussian_mass hc hK (sq_nonneg K)
  obtain ⟨hM₁, hM₁', hM₂⟩ := scaledBandGaussian_mass hc hM (sq_nonneg M)
  obtain ⟨hN₁, hN₁', hN₂⟩ := scaledBandGaussian_mass hc hN
    (show 0 ≤ N ^ (3 : ℕ) from by positivity)
  have hA : Measurable A := measurable_const.mul
    ((measurable_derivativeBandGaussian c K).comp measurable_prodMk_left)
  have hF : Measurable F := measurable_const.mul (measurable_derivativeBandGaussian c M)
  have hG : Measurable G := measurable_const.mul (measurable_derivativeBandGaussian c N)
  have h₁ {R : ℝ} (hR : 0 < R) : R ^ 2 * (B / R ^ 4) = B / R ^ 2 := by
    field_simp [hR.ne']
  have h₂ {R : ℝ} (hR : 0 < R) : (R ^ 2) ^ 2 * (B / R ^ 4) = B := by
    field_simp [hR.ne']
  have h₃ : N ^ 3 * (B / N ^ 4) = B / N := by field_simp [hN.ne']
  have h₄ : (N ^ 3) ^ 2 * (B / N ^ 4) = B * N ^ 2 := by field_simp [hN.ne']
  simp only [B] at h₁ h₂ h₃ h₄
  have h := cutoffQuadratic_threeKernel_sq_le μ volume volume A F G hA hF hG
    (ofReal (B / K ^ 2)) (ofReal B) (ofReal (B / M ^ 2)) (ofReal B)
    (ofReal (B / N)) (ofReal (B * N ^ 2))
    ((lintegral_mono' hμ le_rfl).trans (by simpa only [h₁ hK] using hK₁ tx))
    ((lintegral_mono' hμ le_rfl).trans (by simpa only [h₂ hK] using hK₂ tx))
    ⟨fun z => (lintegral_mono' hμ le_rfl).trans (by simpa only [h₁ hM] using hM₁' z),
      fun z => by simpa only [h₁ hM] using hM₁ z⟩
    ⟨fun z => (lintegral_mono' hμ le_rfl).trans (by simpa only [h₃] using hN₁' z),
      fun z => by simpa only [h₃] using hN₁ z⟩
    (fun z => by simpa only [h₂ hM] using hM₂ z)
    (fun z => by simpa only [h₄] using hN₂ z)
  refine h.trans ?_
  rw [← ofReal_pow (div_nonneg hB (sq_nonneg K)),
    ← ofReal_pow (div_nonneg hB (sq_nonneg M)),
    ← ofReal_pow (div_nonneg hB hN.le)]
  rw [← ofReal_mul (sq_nonneg (B / K ^ 2)),
    ← ofReal_mul (mul_nonneg (sq_nonneg _) hB), ← ofReal_mul hB,
    ← ofReal_mul (mul_nonneg hB (sq_nonneg _)), ← ofReal_mul hB,
    ← ofReal_mul (mul_nonneg hB hB), ← ofReal_min, ← ofReal_min]
  exact ofReal_le_ofReal (twoNoise_real_min_le hK hM hN hB)

private theorem norm_le_scaledBandGaussian {E : Type*} [SeminormedAddCommGroup E]
    {c N D : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (d : ℕ) (z v : Z) {a : E}
    (h : ‖a‖ ≤ D * N ^ d * (Icc (1 / 16 : ℝ) 16).indicator
      (fun _ => Real.exp (-(c * N ^ 2 * dist z.2 v.2 ^ 2))) (N ^ 2 * (z.1 - v.1))) :
    ‖a‖ₑ ≤ ofReal D * (ofReal (N ^ d) * derivativeBandGaussian c N (z, v)) := by
  by_cases hLag : N ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
  · have hWide : z.1 - v.1 ∈ Icc 0 (16 / N ^ 2) := by
      refine ⟨?_, (le_div_iff₀ (pow_pos hN 2)).2 ((mul_comm _ _).trans_le hLag.2)⟩
      exact nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ (1 / 16 : ℝ)).trans hLag.1)
        (pow_pos hN 2)
    rw [derivativeBandGaussian, indicator_of_mem hWide, one_mul, ← ofReal_norm,
      ← ofReal_mul (pow_nonneg hN.le _), ← ofReal_mul hD]
    rw [indicator_of_mem hLag, mul_assoc] at h
    exact ofReal_le_ofReal h
  · have hz : ‖a‖ ≤ 0 := by simpa only [indicator_of_notMem hLag, mul_zero] using h
    rw [← ofReal_norm]
    exact (ofReal_le_ofReal hz).trans (by simp)

/-- Internal. The zero-order word kernel on the cutoff plateau is the unregulated
dyadic Duhamel kernel. -/
theorem cutoffDerivativeWordKernel_empty_eq_dyadic (I : Inputs S χ Ω) {m j : ℕ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass) (hm : j + 3 ≤ m)
    (t s : ℝ) (x y : Torus2) :
    cutoffLinearWordKernel I m j [] t x s y =
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x s y := by
  change lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x s y = _
  rw [show ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m by rw [← inv_pow, one_div]]
  rw [lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated _ hρ hχ.2.2.1 hm]
  rfl

private theorem cutoffDerivativeSourceKernel_enorm_le_of_window (I : Inputs S χ Ω)
    (m j : ℕ) (w : Option (Fin 2)) {D c N : ℝ} (hD : 0 ≤ D) (hN : 0 < N) (d : ℕ)
    (h : ∀ z v : Z, 0 < v.1 → z.1 ∈ Ioc 0 I.T →
      ‖cutoffLinearWordKernel I m j (w.elim [] fun k => [some k]) z.1 z.2 v.1 v.2‖ ≤
        D * N ^ d * (Icc (1 / 16 : ℝ) 16).indicator
          (fun _ => Real.exp (-(c * N ^ 2 * dist z.2 v.2 ^ 2))) (N ^ 2 * (z.1 - v.1)))
    (z v : Z) :
    ‖cutoffDerivativeSourceKernel I m j w z v‖ₑ ≤
      ofReal D * (ofReal (N ^ d) * derivativeBandGaussian c N (z, v)) := by
  change ‖(twoNoiseDomain I.T).indicator (fun p : Z × Z =>
    cutoffLinearWordKernel I m j (w.elim [] fun k => [some k])
      p.1.1 p.1.2 p.2.1 p.2.2) (z, v)‖ₑ ≤ _
  by_cases hv : (z, v) ∈ twoNoiseDomain I.T
  · rw [indicator_of_mem hv]
    exact norm_le_scaledBandGaussian (E := Y →L[ℝ] Y) (c := c) hN hD d z v
      (h z v hv.1 ⟨hv.1.trans hv.2.1, hv.2.2⟩)
  · rw [indicator_of_notMem hv, ← ofReal_norm, ContinuousLinearMap.opNorm_zero, ofReal_zero]
    exact zero_le

private theorem stronglyMeasurable_clm_apply {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E →L[ℝ] F} {g : A → E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun a => f a (g a)) :=
  (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (E →L[ℝ] F) × E =>
    p.1 p.2)).comp_stronglyMeasurable (hf.prodMk hg)

/-- Internal. The actual two-noise kernel is strongly measurable in the two noise variables. -/
theorem stronglyMeasurable_cutoffDerivativeTwoNoiseKernel (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i j l : ℕ) {t : ℝ} (ht : t ≤ I.T)
    (x : Torus2) (a b : Y) :
    StronglyMeasurable (cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b) := by
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict D
  let A := (twoNoiseDomain I.T).indicator (fun q : Z × Z =>
    dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) q.1.1 q.1.2 q.2.1 q.2.2)
  have hK : IsPositiveGapSmooth (yKernel I.q I.p) I.T :=
    isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1
  have hA : StronglyMeasurable A := stronglyMeasurable_windowedKernel hK
    (g := fun r => χ (((2 : ℝ) ^ i) ^ 2 * r))
    (hχ.1.continuous.comp (continuous_const.mul continuous_id))
  let W (p : (Z × Z) × Z) :=
    A ((t, x), p.2)
      (Q (cutoffDerivativeSourceKernel I m j none p.2 p.1.1 a)
        (cutoffDerivativeSourceKernel I m l (some k) p.2 p.1.2 b))
  have ha : StronglyMeasurable (fun p : (Z × Z) × Z =>
      cutoffDerivativeSourceKernel I m j none p.2 p.1.1 a) :=
    stronglyMeasurable_clm_apply ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j
      none).comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
      stronglyMeasurable_const
  have hb : StronglyMeasurable (fun p : (Z × Z) × Z =>
      cutoffDerivativeSourceKernel I m l (some k) p.2 p.1.2 b) :=
    stronglyMeasurable_clm_apply ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m l
      (some k)).comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      stronglyMeasurable_const
  have hW : StronglyMeasurable W :=
    stronglyMeasurable_clm_apply (hA.comp_measurable (measurable_const.prodMk measurable_snd))
      (stronglyMeasurable_bilinear Q.toContinuousBilinearMap ha hb)
  have he : cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b =
      fun p => ∫ z, W (p, z) ∂μ := by
    funext p
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Torus2)))] with z hz
    have hz' : ((t, x), z) ∈ twoNoiseDomain I.T := ⟨hz.1.1, hz.1.2, ht⟩
    change _ = W (p, z)
    simp only [W, A, indicator_of_mem hz']
  rw [he]
  exact hW.integral_prod_right'

/-- Internal. Finite-dimensional bilinear maps have a positive operator bound. -/
theorem exists_pos_bilinear_enorm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∃ C > (0 : ℝ), ∀ a b, ‖Q a b‖ₑ ≤ ofReal C * ‖a‖ₑ * ‖b‖ₑ := by
  let q := Q.toContinuousBilinearMap
  refine ⟨1 + ‖q‖, by positivity, fun a b => (q.le_opENorm₂ a b).trans ?_⟩
  rw [← ofReal_norm]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

/-- Internal. Gaussian masses of the actual three legs give reciprocal decay at the
largest of the Duhamel band and the two input bands. -/
theorem eventually_cutoffDerivativeTwoNoiseKernel_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (k : Fin 2) (m i j l : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T → ∀ (x : Torus2) (a b : Y),
          let D := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ j) ((2 : ℝ) ^ l))
          eLpNorm (cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b) 2
              ((volume : Measure Z).prod volume) ≤
            ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * ‖a‖ * ‖b‖ / D) := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hC₀
  obtain ⟨A, c, hA, hc, hKernel⟩ := hC₀
  obtain ⟨Qc, hQc, hQ⟩ := exists_pos_bilinear_enorm_bound Q
  let B := 32 * Real.pi / c
  let C := A ^ 3 * Qc * B ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI k m i j l t ht x a b R
  let K := (2 : ℝ) ^ i
  let M := (2 : ℝ) ^ j
  let N := (2 : ℝ) ^ l
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let H := ofReal (A * Λ)
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict D
  let ν : Measure (Z × Z) := (volume : Measure Z).prod volume
  let P (z : Z) := ofReal (K ^ 2) * derivativeBandGaussian c K ((t, x), z)
  let F (p : Z × Z) := ofReal (M ^ 2) * derivativeBandGaussian c M p
  let G (p : Z × Z) := ofReal (N ^ 3) * derivativeBandGaussian c N p
  let R₀ (p : Z × Z) := ∫⁻ z, P z * F (z, p.1) * G (z, p.2) ∂μ
  let J := cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hI.2.2.1.1 _
  have hR : 0 < R := lt_max_of_lt_left hK
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hp (z : Z) (hz : z ∈ D) :
      ‖dyadicKernel (yKernel I.q I.p) χ K t x z.1 z.2‖ₑ ≤ H * P z := by
    have hh := hKernel I hT₀ hI (i + 3) i [] (by decide) hz.1.1 ht x z.2
    rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl] at hh
    exact norm_le_scaledBandGaussian (c := c) (D := A * Λ) hK (by positivity) 2 (t, x) z hh
  have hf (z v : Z) : ‖cutoffDerivativeSourceKernel I m j none z v‖ₑ ≤ H * F (z, v) := by
    refine cutoffDerivativeSourceKernel_enorm_le_of_window I m j none (D := A * Λ) (c := c)
      (by positivity) hM 2 (fun z v hv hz => ?_) z v
    have hh := hKernel I hT₀ hI m j [] (by decide) hv hz z.2 v.2
    simpa only [Option.elim_none, show parabolicOrder [] = 0 from rfl, Nat.zero_add] using hh
  have hg (z v : Z) : ‖cutoffDerivativeSourceKernel I m l (some k) z v‖ₑ ≤ H * G (z, v) := by
    refine cutoffDerivativeSourceKernel_enorm_le_of_window I m l (some k) (D := A * Λ) (c := c)
      (by positivity) hN 3 (fun z v hv hz => ?_) z v
    have hh := hKernel I hT₀ hI m l [some k] (by change 1 ≤ 13; decide) hv hz z.2 v.2
    simpa only [Option.elim_some, show parabolicOrder [some k] + 2 = 3 from rfl] using hh
  let E₀ := H ^ 3 * ofReal Qc * ‖a‖ₑ * ‖b‖ₑ
  let W (p : Z × Z) (z : Z) :=
    dyadicKernel (yKernel I.q I.p) χ K t x z.1 z.2
      (Q (cutoffDerivativeSourceKernel I m j none z p.1 a)
        (cutoffDerivativeSourceKernel I m l (some k) z p.2 b))
  have hW (p : Z × Z) (z : Z) (hz : z ∈ D) :
      ‖W p z‖ₑ ≤ E₀ * (P z * F (z, p.1) * G (z, p.2)) := by
    let f := cutoffDerivativeSourceKernel I m j none z p.1
    let g := cutoffDerivativeSourceKernel I m l (some k) z p.2
    let P₀ := dyadicKernel (yKernel I.q I.p) χ K t x z.1 z.2
    calc
      _ ≤ ‖P₀‖ₑ * ‖Q (f a) (g b)‖ₑ := P₀.le_opENorm _
      _ ≤ (H * P z) * (ofReal Qc * (H * F (z, p.1) * ‖a‖ₑ) *
          (H * G (z, p.2) * ‖b‖ₑ)) := by
        refine mul_le_mul' (hp z hz) ((hQ (f a) (g b)).trans ?_)
        exact mul_le_mul' (mul_le_mul_right ((f.le_opENorm a).trans
          (mul_le_mul_left (hf z p.1) _)) _) ((g.le_opENorm b).trans (mul_le_mul_left (hg z p.2) _))
      _ = _ := by dsimp only [E₀]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPm : Measurable P := measurable_const.mul
    ((measurable_derivativeBandGaussian c K).comp measurable_prodMk_left)
  have hFm : Measurable F := measurable_const.mul (measurable_derivativeBandGaussian c M)
  have hGm : Measurable G := measurable_const.mul (measurable_derivativeBandGaussian c N)
  have hJ (p : Z × Z) : ‖J p‖ₑ ≤ E₀ * R₀ p := by
    calc
      ‖J p‖ₑ ≤ ∫⁻ z, ‖W p z‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, E₀ * (P z * F (z, p.1) * G (z, p.2)) ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem hD).mono (hW p))
      _ = _ := lintegral_const_mul _ ((hPm.mul (hFm.comp measurable_prodMk_right)).mul
        (hGm.comp measurable_prodMk_right))
  have hMass : (∫⁻ p, R₀ p ^ 2 ∂ν) ≤ ofReal (B ^ 4 / R ^ 2) :=
    twoNoise_bandGaussian_sq_le hc hK hM hN μ Measure.restrict_le_self (t, x)
  have hR₀ : Measurable R₀ := by
    have hm : Measurable (fun q : (Z × Z) × Z => P q.2 * F (q.2, q.1.1) * G (q.2, q.1.2)) :=
      ((hPm.comp measurable_snd).mul
        (hFm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).mul
        (hGm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hm.lintegral_prod_right'
  have hSq : (∫⁻ p, ‖J p‖ₑ ^ (2 : ℕ) ∂ν) ≤
      ofReal ((C * Λ ^ 3 * ‖a‖ * ‖b‖ / R) ^ 2) := by
    calc
      _ ≤ ∫⁻ p, (E₀ * R₀ p) ^ 2 ∂ν := lintegral_mono fun p => pow_le_pow_left' (hJ p) 2
      _ = E₀ ^ 2 * ∫⁻ p, R₀ p ^ 2 ∂ν := by
        simp_rw [mul_pow]
        exact lintegral_const_mul _ (hR₀.pow_const 2)
      _ ≤ E₀ ^ 2 * ofReal (B ^ 4 / R ^ 2) := mul_le_mul_right hMass _
      _ = _ := by
        have hE₀ : E₀ = ofReal ((A * Λ) ^ 3 * Qc * ‖a‖ * ‖b‖) := by
          dsimp only [E₀, H]
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_pow (by positivity : 0 ≤ A * Λ),
            ← ofReal_mul (show 0 ≤ (A * Λ) ^ 3 by positivity),
            ← ofReal_mul (show 0 ≤ (A * Λ) ^ 3 * Qc by positivity),
            ← ofReal_mul (show 0 ≤ (A * Λ) ^ 3 * Qc * ‖a‖ by positivity)]
        rw [hE₀, ← ofReal_pow (by positivity), ← ofReal_mul (by positivity)]
        congr 1
        dsimp only [C]
        field_simp [hR.ne']
  have hmJ := (stronglyMeasurable_cutoffDerivativeTwoNoiseKernel I hχ hI Q k m i j l
    ht.2 x a b).aestronglyMeasurable (μ := ν)
  change eLpNorm J 2 ν ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hmJ,
    ENNReal.toReal_ofNat]
  have hpow (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := ENNReal.rpow_natCast s 2
  simp only [hpow]
  refine (ENNReal.rpow_le_rpow hSq (by positivity)).trans_eq ?_
  rw [ofReal_pow (by positivity), ← ENNReal.rpow_natCast_mul]
  norm_num [Λ]

/-- Internal. Both noise variables of the actual two-noise kernel precede the terminal time. -/
theorem cutoffDerivativeTwoNoiseKernel_eq_zero_of_past (I : Inputs S χ Ω)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m i j l : ℕ) (t : ℝ) (x : Torus2)
    (a b : Y) (p : Z × Z) (h : t ≤ p.1.1 ∨ t ≤ p.2.1) :
    cutoffDerivativeTwoNoiseKernel I Q k m i j l t x a b p = 0 := by
  unfold cutoffDerivativeTwoNoiseKernel
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t ×ˢ (univ : Set Torus2))
    (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
  rcases h with h₁ | h₂
  · have hh : (z, p.1) ∉ twoNoiseDomain I.T :=
      fun he => (not_lt_of_ge (h₁.trans' hz.1.2.le)) he.2.1
    have he : cutoffDerivativeSourceKernel I m j none z p.1 = 0 := indicator_of_notMem hh _
    simp [he]
  · have hh : (z, p.2) ∉ twoNoiseDomain I.T :=
      fun he => (not_lt_of_ge (h₂.trans' hz.1.2.le)) he.2.1
    have he : cutoffDerivativeSourceKernel I m l (some k) z p.2 = 0 := indicator_of_notMem hh _
    simp [he]

private theorem eLpNorm_two_tmul_prod {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure D) [SFinite μ] [SFinite ν]
    {F : A → Y} {G : D → Y} (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    eLpNorm (fun p : A × D => F p.1 ⊗ₜ[ℝ] G p.2) 2 (μ.prod ν) =
      eLpNorm F 2 μ * eLpNorm G 2 ν := by
  have ht : StronglyMeasurable (fun p : A × D => F p.1 ⊗ₜ[ℝ] G p.2) :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hF.comp_measurable measurable_fst).prodMk (hG.comp_measurable measurable_snd))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ht.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hG.aestronglyMeasurable]
  simp only [TensorProduct.enorm_tmul, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  let f (v : A) := ‖F v‖ₑ ^ (2 : ℝ)
  let g (v : D) := ‖G v‖ₑ ^ (2 : ℝ)
  change (∫⁻ z : A × D, f z.1 * g z.2 ∂μ.prod ν) ^ (1 / 2 : ℝ) = _
  have hf : Measurable f := hF.enorm.pow_const _
  have hg : Measurable g := hG.enorm.pow_const _
  rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Internal. The unsymmetrized kernel of all three noises has the two-noise gain times
the order-one (L^2) size of the last row. -/
theorem eventually_cutoffDerivativeThreeNoiseKernel_l2_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j p q : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T →
          ∀ (x : Torus2) (a b d : Y),
            let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
            eLpNorm (fun v : (Z × Z) × Z =>
              cutoffDerivativeTwoNoiseKernel I Q k m i p q t x a b v.1 ⊗ₜ[ℝ]
                cutoffDerivativeSourceKernel I m j (some l) (t, x) v.2 d) 2
                  (((volume : Measure Z).prod volume).prod volume) ≤
              ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * ((2 : ℝ) ^ j / M) * ‖a‖ * ‖b‖ * ‖d‖) := by
  filter_upwards [eventually_cutoffDerivativeTwoNoiseKernel_l2_le S hχ Q,
    eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hTwo hData
  obtain ⟨C, hC, hTwo⟩ := hTwo
  obtain ⟨A, c, hA, hc, hKernel⟩ := hData
  let B := 32 * Real.pi / c
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C * A * Real.sqrt B, by positivity, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI k l m i j p q t ht x a b d M
  let N := (2 : ℝ) ^ j
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let E := A * Λ * N ^ 3 * ‖d‖
  let G (v : Z) := cutoffDerivativeSourceKernel I m j (some l) (t, x) v d
  let H (v : Z) := derivativeBandGaussian c N ((t, x), v)
  have hN : 0 < N := by dsimp [N]; positivity
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg hI.2.2.1.1.le _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  have hG : StronglyMeasurable G :=
    stronglyMeasurable_clm_apply
      ((stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI m j (some l)).comp_measurable
        measurable_prodMk_left) stronglyMeasurable_const
  have hH : Measurable H :=
    (measurable_derivativeBandGaussian c N).comp measurable_prodMk_left
  have hGH (v : Z) : ‖G v‖ₑ ≤ ofReal E * H v := by
    have h := cutoffDerivativeSourceKernel_enorm_le_of_window I m j (some l)
      (c := c) (mul_nonneg hA.le hΛ) hN 3 (fun z v hz hv => by
        simpa only [Option.elim_some, show parabolicOrder [some l] = 1 from rfl] using
          hKernel I hT₀ hI m j [some l] (by change 1 ≤ 13; decide) hz hv z.2 v.2) (t, x) v
    calc
      _ ≤ ‖cutoffDerivativeSourceKernel I m j (some l) (t, x) v‖ₑ * ‖d‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
      _ ≤ (ofReal (A * Λ) * (ofReal (N ^ 3) * H v)) * ‖d‖ₑ := mul_le_mul_left h _
      _ = (ofReal (A * Λ) * ofReal (N ^ 3) * ofReal ‖d‖) * H v := by
        rw [ofReal_norm]
        ac_rfl
      _ = _ := by
        dsimp only [E]
        rw [← ofReal_mul (by positivity : 0 ≤ A * Λ),
          ← ofReal_mul (by positivity : 0 ≤ A * Λ * N ^ 3)]
  have hRen : E ^ 2 * (B / N ^ 4) = (A * Λ * N * ‖d‖ * Real.sqrt B) ^ 2 := by
    dsimp only [E]
    simp only [mul_pow, Real.sq_sqrt hB.le]
    field_simp [hN.ne']
  have hSq : (∫⁻ v, ‖G v‖ₑ ^ (2 : ℕ)) ≤ ofReal ((A * Λ * N * ‖d‖ * Real.sqrt B) ^ 2) := by
    calc
      _ ≤ ∫⁻ v, (ofReal E * H v) ^ (2 : ℕ) :=
        lintegral_mono fun v => pow_le_pow_left' (hGH v) 2
      _ = ofReal E ^ (2 : ℕ) * ∫⁻ v, H v ^ (2 : ℕ) := by
        simp_rw [mul_pow]
        exact lintegral_const_mul _ (hH.pow_const 2)
      _ ≤ ofReal E ^ (2 : ℕ) * ofReal (B / N ^ 4) := by
        apply mul_le_mul_right
        simpa only [ofReal_one, one_mul, one_pow] using
          (scaledBandGaussian_mass hc hN zero_le_one).2.2 (t, x)
      _ = _ := by rw [← ofReal_pow hE, ← ofReal_mul (sq_nonneg E), hRen]
  have hBnd : eLpNorm G 2 volume ≤ ofReal (A * Λ * N * ‖d‖ * Real.sqrt B) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hG.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    have hpow (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := ENNReal.rpow_natCast s 2
    simp only [hpow]
    refine (ENNReal.rpow_le_rpow hSq (by positivity)).trans_eq ?_
    rw [ofReal_pow (by positivity), ← ENNReal.rpow_natCast_mul]
    norm_num
  rw [eLpNorm_two_tmul_prod _ _
    (stronglyMeasurable_cutoffDerivativeTwoNoiseKernel I hχ hI Q k m i p q ht.2 x a b) hG]
  refine (mul_le_mul' (hTwo I hT₀ hI k m i p q ht x a b) hBnd).trans_eq ?_
  rw [← ofReal_mul (by positivity)]
  congr 1
  dsimp only [N]
  ring

/-- Internal. At a fixed terminal point the actual dyadic Duhamel operator has a bounded
strongly measurable version on its source domain. -/
theorem eventually_exists_cutoffDerivative_dyadicOperator (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (j : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T → ∀ x : Torus2,
          ∃ A : Z → Y →L[ℝ] Y, StronglyMeasurable A ∧
            (∀ z, ‖A z‖ ≤ C * I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ j) ^ 2) ∧
            ∀ z ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
              A z = dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x z.1 z.2 := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hData
  obtain ⟨C, c, hC, hc, hK⟩ := hData
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI j t ht x
  let A := cutoffDerivativeSourceKernel I (j + 3) j none (t, x)
  have hA : StronglyMeasurable A :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (j + 3) j none).comp_measurable
      measurable_prodMk_left
  refine ⟨A, hA, fun z => ?_, fun z hz => ?_⟩
  · let N := (2 : ℝ) ^ j
    let D := C * I.T ^ (-deltaLossOf ϰ)
    have hD : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg hI.2.2.1.1.le _)
    have hp := cutoffDerivativeSourceKernel_enorm_le_of_window I (j + 3) j none
      (c := c) hD (by positivity : 0 < N) 2 (fun r v hv hr => ?_) (t, x) z
    · have hp' := hp.trans (mul_le_mul_right
        (mul_le_of_le_one_right' (derivativeBandGaussian_le_one hc.le ((t, x), z))) _)
      rw [← ofReal_norm, ← ofReal_mul hD] at hp'
      exact (ofReal_le_ofReal_iff (by positivity)).mp hp'
    · have hh := hK I hT₀ hI (j + 3) j [] (by decide) hv hr r.2 v.2
      simpa only [Option.elim_none, show parabolicOrder [] = 0 from rfl, Nat.zero_add] using hh
  · have hz' : ((t, x), z) ∈ twoNoiseDomain I.T := ⟨hz.1.1, hz.1.2, ht.2⟩
    change (twoNoiseDomain I.T).indicator (fun p : Z × Z =>
      cutoffLinearWordKernel I (j + 3) j [] p.1.1 p.1.2 p.2.1 p.2.2) ((t, x), z) = _
    rw [indicator_of_mem hz']
    exact cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl t z.1 x z.2

/-- Internal. The windowed operator vanishes outside its causal source slab. -/
theorem cutoffDerivativeSourceKernel_eq_zero_of_notMem (I : Inputs S χ Ω) (m j : ℕ)
    (w : Option (Fin 2)) (z v : Z) (h : ¬ (0 < v.1 ∧ v.1 < z.1 ∧ z.1 ≤ I.T)) :
    cutoffDerivativeSourceKernel I m j w z v = 0 :=
  indicator_of_notMem (show (z, v) ∉ twoNoiseDomain I.T from h) _

/-- Internal. The actual cutoff operator has a uniform norm bound with its lag indicator. -/
theorem eventually_cutoffDerivativeSourceKernel_norm_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (m j : ℕ) (w : Option (Fin 2)) (z v : Z),
          let N := (2 : ℝ) ^ j
          ‖cutoffDerivativeSourceKernel I m j w z v‖ ≤
            C * I.T ^ (-deltaLossOf ϰ) * N ^ (w.elim 2 (fun _ => 3)) *
              (Icc (1 / 16 : ℝ) 16).indicator (fun _ => 1) (N ^ 2 * (z.1 - v.1)) := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hData
  obtain ⟨C, c, hC, hc, hData⟩ := hData
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI m j w z v N
  let f := w.elim [] (fun k => [some k])
  have hf : parabolicOrder f ≤ 13 := by cases w <;> decide +revert
  have he : parabolicOrder f + 2 = w.elim 2 (fun _ => 3) := by cases w <;> rfl
  have hC₁ : 0 ≤ C * I.T ^ (-deltaLossOf ϰ) * N ^ (w.elim 2 (fun _ => 3)) := by
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hI.2.2.1.1.le _))
      (pow_nonneg (by dsimp only [N]; positivity) _)
  by_cases h : (z, v) ∈ twoNoiseDomain I.T
  · have ht : z.1 ∈ Ioc 0 I.T := ⟨h.1.trans h.2.1, h.2.2⟩
    have hb := hData I hT₀ hI m j f hf h.1 ht z.2 v.2
    change ‖(twoNoiseDomain I.T).indicator _ (z, v)‖ ≤ _
    rw [indicator_of_mem h]
    apply (hb.trans ?_)
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hC₁
    by_cases hv : N ^ 2 * (z.1 - v.1) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]
  · rw [cutoffDerivativeSourceKernel_eq_zero_of_notMem I m j w z v h,
      ContinuousLinearMap.opNorm_zero]
    apply mul_nonneg hC₁
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end TwoNoiseKernel

section IntegratedTrilinear

variable {A E Ω H : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {μ : Measure A} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ H] [CompleteSpace H] in
/-- Internal. A measurable field dominated by three sixth-moment factors has a second moment. -/
theorem memLp_two_of_triple_bound {D : Type*} [MeasurableSpace D] {ν : Measure D}
    {F : D → H} {X Y Z : D → E} (hF : StronglyMeasurable F)
    (hX : MemLp X 6 ν) (hY : MemLp Y 6 ν) (hZ : MemLp Z 6 ν) {C : ℝ}
    (h : ∀ a, ‖F a‖ ≤ C * ‖X a‖ * ‖Y a‖ * ‖Z a‖) : MemLp F 2 ν := by
  have hNorm := (memLp_cubic_product hX.norm hY.norm hZ.norm).const_mul C
  exact hNorm.mono' hF.aestronglyMeasurable (ae_of_all _ fun a => by
    simpa only [mul_assoc] using h a)

/-- Internal. A centered trilinear integral has a joint square-integrable section version
with the exact finite basis expansion in cubic Wick products. -/
theorem cutoffWick_integral_trilinear_sections [MeasurableSpace E] [BorelSpace E]
    (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (B : A → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] H)
    (hBm : StronglyMeasurable (fun p : A × E × E × E => B p.1 p.2.1 p.2.2.1 p.2.2.2))
    {C : ℝ} (hB : ∀ a x y z, ‖B a x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖)
    {X Y Z : A × Ω → E} (hXm : StronglyMeasurable X) (hYm : StronglyMeasurable Y)
    (hZm : StronglyMeasurable Z) (hX : MemLp X 6 (μ.prod P)) (hY : MemLp Y 6 (μ.prod P))
    (hZ : MemLp Z 6 (μ.prod P))
    (hRows : ∀ᵐ a ∂μ, ∃ f g h : ι → cylindricalIntervalClosure E,
      (∀ i, (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.cylindricalIntegration (f i)) ∧
      (∀ i, (fun ω => inner ℝ (e i) (Y (a, ω))) =ᵐ[P] hW.cylindricalIntegration (g i)) ∧
      (∀ i, (fun ω => inner ℝ (e i) (Z (a, ω))) =ᵐ[P] hW.cylindricalIntegration (h i))) :
    let F (x y z : Ω) := ∫ a, B a (X (a, x)) (Y (a, y)) (Z (a, z)) ∂μ
    (∀ᵐ ω ∂P, Integrable (fun η => F η η ω) P ∧ Integrable (fun η => F η ω η) P ∧
      Integrable (fun η => F ω η η) P) ∧
    ∀ ℓ : H →L[ℝ] ℝ, ∃ (R : A × Ω → ℝ) (U : Lp ℝ 2 P),
      Measurable R ∧ MemLp R 2 (μ.prod P) ∧ U ∈ thirdChaos hW ∧
      ((fun ω => ∫ a, R (a, ω) ∂μ) =ᵐ[P] U) ∧
      ((fun ω => ℓ (F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
        (∫ η, F ω η η ∂P))) =ᵐ[P] U) ∧
      ∀ᵐ a ∂μ, ∀ f g h : ι → cylindricalIntervalClosure E,
        (∀ i, (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.cylindricalIntegration (f i)) →
        (∀ i, (fun ω => inner ℝ (e i) (Y (a, ω))) =ᵐ[P] hW.cylindricalIntegration (g i)) →
        (∀ i, (fun ω => inner ℝ (e i) (Z (a, ω))) =ᵐ[P] hW.cylindricalIntegration (h i)) →
        let V : Lp ℝ 2 P := ∑ j : ι × ι × ι, ℓ (B a (e j.1) (e j.2.1) (e j.2.2)) •
          wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2)
        (fun ω => R (a, ω)) =ᵐ[P] V := by
  intro F
  let ν := μ.prod P
  let D := (A × Ω) × Ω
  let s (p : D) := (p.1.1, p.2)
  have hs : MeasurePreserving s (ν.prod P) ν := by
    have hf : MeasurePreserving (fun q : A × (Ω × Ω) => (q.1, q.2.2))
        (μ.prod (P.prod P)) ν :=
      (MeasurePreserving.id μ).prod measurePreserving_snd
    exact hf.comp (measurePreserving_prodAssoc μ P P)
  let D₀ (p : A × Ω) := B p.1 (X p) (Y p) (Z p)
  let D₁₂ (p : D) := B p.1.1 (X (s p)) (Y (s p)) (Z p.1)
  let D₁₃ (p : D) := B p.1.1 (X (s p)) (Y p.1) (Z (s p))
  let D₂₃ (p : D) := B p.1.1 (X p.1) (Y (s p)) (Z (s p))
  have hm₀ : StronglyMeasurable D₀ :=
    hBm.comp_measurable (measurable_fst.prodMk
      (hXm.measurable.prodMk (hYm.measurable.prodMk hZm.measurable)))
  have hMX := hXm.comp_measurable hs.measurable
  have hMY := hYm.comp_measurable hs.measurable
  have hMZ := hZm.comp_measurable hs.measurable
  have hm₁₂ : StronglyMeasurable D₁₂ :=
    hBm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
      (hMX.measurable.prodMk (hMY.measurable.prodMk (hZm.measurable.comp measurable_fst))))
  have hm₁₃ : StronglyMeasurable D₁₃ :=
    hBm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
      (hMX.measurable.prodMk ((hYm.measurable.comp measurable_fst).prodMk hMZ.measurable)))
  have hm₂₃ : StronglyMeasurable D₂₃ :=
    hBm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
      ((hXm.measurable.comp measurable_fst).prodMk (hMY.measurable.prodMk hMZ.measurable)))
  have h₀ : MemLp D₀ 2 ν := memLp_two_of_triple_bound hm₀ hX hY hZ fun _ => hB _ _ _ _
  have hKX := hX.comp_measurePreserving hs
  have hKY := hY.comp_measurePreserving hs
  have hKZ := hZ.comp_measurePreserving hs
  have h₁₂ : MemLp D₁₂ 2 (ν.prod P) :=
    memLp_two_of_triple_bound hm₁₂ hKX hKY (hZ.comp_fst P) fun _ => hB _ _ _ _
  have h₁₃ : MemLp D₁₃ 2 (ν.prod P) :=
    memLp_two_of_triple_bound hm₁₃ hKX (hY.comp_fst P) hKZ fun _ => hB _ _ _ _
  have h₂₃ : MemLp D₂₃ 2 (ν.prod P) :=
    memLp_two_of_triple_bound hm₂₃ (hX.comp_fst P) hKY hKZ fun _ => hB _ _ _ _
  have i₀ := h₀.integrable (by norm_num)
  have i₁₂ := h₁₂.integrable (by norm_num)
  have i₁₃ := h₁₃.integrable (by norm_num)
  have i₂₃ := h₂₃.integrable (by norm_num)
  have c₁₂ := cutoffWick_copyIntegral (G := fun a ω η => D₁₂ ((a, ω), η)) i₁₂
  have c₁₃ := cutoffWick_copyIntegral (G := fun a ω η => D₁₃ ((a, ω), η)) i₁₃
  have c₂₃ := cutoffWick_copyIntegral (G := fun a ω η => D₂₃ ((a, ω), η)) i₂₃
  refine ⟨?_, fun ℓ => ?_⟩
  · filter_upwards [c₁₂, c₁₃, c₂₃] with ω h₁ h₂ h₃
    exact ⟨h₁.1, h₂.1, h₃.1⟩
  let R (p : A × Ω) := ℓ (D₀ p) - (∫ η, ℓ (D₁₂ (p, η)) ∂P) -
    (∫ η, ℓ (D₁₃ (p, η)) ∂P) - (∫ η, ℓ (D₂₃ (p, η)) ∂P)
  have hℓ₀ := ℓ.continuous.comp_stronglyMeasurable hm₀
  have hℓ₁₂ := ℓ.continuous.comp_stronglyMeasurable hm₁₂
  have hℓ₁₃ := ℓ.continuous.comp_stronglyMeasurable hm₁₃
  have hℓ₂₃ := ℓ.continuous.comp_stronglyMeasurable hm₂₃
  have hRm : Measurable R := (((hℓ₀.sub hℓ₁₂.integral_prod_right').sub
    hℓ₁₃.integral_prod_right').sub hℓ₂₃.integral_prod_right').measurable
  have hR₂ : MemLp R 2 ν := (((ℓ.comp_memLp' h₀).sub
    (memLp_two_average hℓ₁₂.measurable (ℓ.comp_memLp' h₁₂))).sub
      (memLp_two_average hℓ₁₃.measurable (ℓ.comp_memLp' h₁₃))).sub
        (memLp_two_average hℓ₂₃.measurable (ℓ.comp_memLp' h₂₃))
  have hPoint : ∀ᵐ a ∂μ, ∀ ω,
      Integrable (fun η => D₁₂ ((a, ω), η)) P ∧ Integrable (fun η => D₁₃ ((a, ω), η)) P ∧
      Integrable (fun η => D₂₃ ((a, ω), η)) P := by
    filter_upwards [hRows] with a ha
    obtain ⟨f, g, h, ha₁, ha₂, ha₃⟩ := ha
    exact (cutoffWick_trilinearPointwise hW e (B a) f g h ha₁ ha₂ ha₃).1
  have hs (a : A) (f g h : ι → cylindricalIntervalClosure E)
      (ha₁ : ∀ i, (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.cylindricalIntegration (f i))
      (ha₂ : ∀ i, (fun ω => inner ℝ (e i) (Y (a, ω))) =ᵐ[P] hW.cylindricalIntegration (g i))
      (ha₃ : ∀ i, (fun ω => inner ℝ (e i) (Z (a, ω))) =ᵐ[P] hW.cylindricalIntegration (h i)) :
      let V : Lp ℝ 2 P := ∑ j : ι × ι × ι, ℓ (B a (e j.1) (e j.2.1) (e j.2.2)) •
        wickCubicLp hW (f j.1) (g j.2.1) (h j.2.2)
      V ∈ thirdChaos hW ∧ (fun ω => R (a, ω)) =ᵐ[P] V := by
    intro V
    have hi := (cutoffWick_trilinearPointwise hW e (B a) f g h ha₁ ha₂ ha₃).1
    have hr := (cutoffWick_trilinearPointwise hW e (B a) f g h ha₁ ha₂ ha₃).2 ℓ
    refine ⟨hr.1, hr.2.mono fun ω hw => ?_⟩
    change ℓ (D₀ (a, ω) - (∫ η, D₁₂ ((a, ω), η) ∂P) -
      (∫ η, D₁₃ ((a, ω), η) ∂P) - (∫ η, D₂₃ ((a, ω), η) ∂P)) = _ at hw
    rw [map_sub, map_sub, map_sub, ← ℓ.integral_comp_comm (hi ω).1,
      ← ℓ.integral_comp_comm (hi ω).2.1, ← ℓ.integral_comp_comm (hi ω).2.2] at hw
    exact hw
  have hsR : ∀ᵐ a ∂μ, ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
      (fun ω => R (a, ω)) =ᵐ[P] U := by
    filter_upwards [hRows] with a ha
    obtain ⟨f, g, h, ha₁, ha₂, ha₃⟩ := ha
    exact ⟨_, hs a f g h ha₁ ha₂ ha₃⟩
  obtain ⟨U, hU, hUE, _, _⟩ :=
    integral_thirdChaos_moment_bound hW hRm hR₂ hsR (p := 2) le_rfl
  refine ⟨R, U, hRm, hR₂, hU, hUE, ?_, ae_of_all _ fun a f g h hf hg hh =>
    (hs a f g h hf hg hh).2⟩
  filter_upwards [hUE, c₁₂, c₁₃, c₂₃, i₀.prod_left_ae,
    i₁₂.integral_prod_left.prod_left_ae, i₁₃.integral_prod_left.prod_left_ae,
    i₂₃.integral_prod_left.prod_left_ae] with ω hu h₁ h₂ h₃ j₀ j₁ j₂ j₃
  change ℓ ((∫ a, D₀ (a, ω) ∂μ) - (∫ η, ∫ a, D₁₂ ((a, ω), η) ∂μ ∂P) -
    (∫ η, ∫ a, D₁₃ ((a, ω), η) ∂μ ∂P) - (∫ η, ∫ a, D₂₃ ((a, ω), η) ∂μ ∂P)) = U ω
  rw [h₁.2, h₂.2, h₃.2, ← hu, map_sub, map_sub, map_sub, ← ℓ.integral_comp_comm j₀,
    ← ℓ.integral_comp_comm j₁, ← ℓ.integral_comp_comm j₂, ← ℓ.integral_comp_comm j₃]
  let a₀ := ℓ.integrable_comp j₀
  let a₁ := ℓ.integrable_comp j₁
  let a₂ := ℓ.integrable_comp j₂
  let a₃ := ℓ.integrable_comp j₃
  have he : ∀ᵐ a ∂μ, R (a, ω) = ℓ (D₀ (a, ω)) -
      ℓ (∫ η, D₁₂ ((a, ω), η) ∂P) - ℓ (∫ η, D₁₃ ((a, ω), η) ∂P) -
      ℓ (∫ η, D₂₃ ((a, ω), η) ∂P) := by
    filter_upwards [hPoint] with a ha
    simp only [R, ℓ.integral_comp_comm (ha ω).1, ℓ.integral_comp_comm (ha ω).2.1,
      ℓ.integral_comp_comm (ha ω).2.2]
  rw [integral_congr_ae he]
  symm
  exact (integral_sub ((a₀.sub a₁).sub a₂) a₃).trans
    (congrArg (· - ∫ a, ℓ (∫ η, D₂₃ ((a, ω), η) ∂P) ∂μ)
      ((integral_sub (a₀.sub a₁) a₂).trans
        (congrArg (· - ∫ a, ℓ (∫ η, D₁₃ ((a, ω), η) ∂P) ∂μ) (integral_sub a₀ a₁))))

/-- Internal. Integrating a trilinear field and its three genuine copy expectations
commutes with Wick centering. Every scalar test has a third-chaos representative. -/
theorem cutoffWick_integral_trilinear [MeasurableSpace E] [BorelSpace E]
    (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (B : A → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] H)
    (hBm : StronglyMeasurable (fun p : A × E × E × E => B p.1 p.2.1 p.2.2.1 p.2.2.2))
    {C : ℝ} (hB : ∀ a x y z, ‖B a x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖)
    {X Y Z : A × Ω → E} (hXm : StronglyMeasurable X) (hYm : StronglyMeasurable Y)
    (hZm : StronglyMeasurable Z) (hX : MemLp X 6 (μ.prod P)) (hY : MemLp Y 6 (μ.prod P))
    (hZ : MemLp Z 6 (μ.prod P))
    (hRows : ∀ᵐ a ∂μ, ∃ f g h : ι → cylindricalIntervalClosure E,
      (∀ i, (fun ω => inner ℝ (e i) (X (a, ω))) =ᵐ[P] hW.cylindricalIntegration (f i)) ∧
      (∀ i, (fun ω => inner ℝ (e i) (Y (a, ω))) =ᵐ[P] hW.cylindricalIntegration (g i)) ∧
      (∀ i, (fun ω => inner ℝ (e i) (Z (a, ω))) =ᵐ[P] hW.cylindricalIntegration (h i))) :
    let F (x y z : Ω) := ∫ a, B a (X (a, x)) (Y (a, y)) (Z (a, z)) ∂μ
    (∀ᵐ ω ∂P, Integrable (fun η => F η η ω) P ∧ Integrable (fun η => F η ω η) P ∧
      Integrable (fun η => F ω η η) P) ∧
    ∀ ℓ : H →L[ℝ] ℝ, ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
      (fun ω => ℓ (F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
        (∫ η, F ω η η ∂P))) =ᵐ[P] U := by
  intro F
  obtain ⟨hInt, h⟩ := cutoffWick_integral_trilinear_sections hW e B hBm hB
    hXm hYm hZm hX hY hZ hRows
  refine ⟨hInt, fun ℓ => ?_⟩
  obtain ⟨_, U, _, _, hU, _, he, _⟩ := h ℓ
  exact ⟨U, hU, he⟩

end IntegratedTrilinear

end YangMillsGlobal.Proofs.CutoffEnhancement
