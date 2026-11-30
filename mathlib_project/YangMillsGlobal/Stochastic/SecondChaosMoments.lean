/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.ResonantObjects
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Higher moments on the second Gaussian chaos

The exponential integral of a centered Gaussian square controls
weighted sums in a way that depends on the squared sum of the weights.
Diagonalization transfers this bound to finite sums of cylindrical Wick
products. Fatou's lemma preserves it on their closed span in `L²(P)`.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem exp_neg_div_sqrt_one_sub_two_mul_le {a : ℝ} (ha : |a| ≤ 1 / 4) :
    Real.exp (-a) / Real.sqrt (1 - 2 * a) ≤ Real.exp (4 * a ^ 2) := by
  have hle := abs_le.1 ha
  have hpos : 0 < 1 - 2 * a := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : 1 - (1 - 2 * a)⁻¹ = -(2 * (a / (1 - 2 * a))) := by
    field_simp
    ring
  rw [hinv] at hlog
  have hsqrt : Real.sqrt (1 - 2 * a) = Real.exp (Real.log (1 - 2 * a) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [hsqrt, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  have hkey : -a + a / (1 - 2 * a) ≤ 4 * a ^ 2 := by
    have hEq : -a + a / (1 - 2 * a) = 2 * a ^ 2 / (1 - 2 * a) := by
      rw [eq_div_iff hpos.ne', add_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    rw [hEq, div_le_iff₀ hpos]
    nlinarith only [mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ 1 - 4 * a)]
  linarith only [hlog, hkey]

private theorem rpow_abs_le_mul_exp_add_exp {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (y : ℝ) :
    |y| ^ p ≤ (c * p) ^ p * (Real.exp (y / c) + Real.exp (-y / c)) := by
  have hcp : 0 < c * p := mul_pos hc hp
  let r := |y| / (c * p)
  have hr : 0 ≤ r := div_nonneg (abs_nonneg y) hcp.le
  have hy : |y| = c * p * r := by
    dsimp only [r]
    field_simp
  have hrexp : r ≤ Real.exp r := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r)
  have h1 : r ^ p ≤ Real.exp (|y| / c) := by
    calc
      _ ≤ Real.exp r ^ p := Real.rpow_le_rpow hr hrexp hp.le
      _ = Real.exp (r * p) := (Real.exp_mul r p).symm
      _ = _ := by
        congr 1
        dsimp only [r]
        field_simp
  have h2 : Real.exp (|y| / c) ≤ Real.exp (y / c) + Real.exp (-y / c) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  calc
    _ = (c * p) ^ p * r ^ p := by
      conv_lhs => rw [hy]
      exact Real.mul_rpow hcp.le hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hcp.le p)

private theorem integrable_exp_mul_centeredSquare_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    let F (x : ℝ) := Real.exp (a * (x ^ 2 - 1))
    Integrable F (gaussianReal 0 1) ∧
      (∫ x, F x ∂gaussianReal 0 1) = Real.exp (-a) / Real.sqrt (1 - 2 * a) := by
  intro F
  let b := (1 / 2 : ℝ) - a
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a)
  have hb : 0 < b := sub_pos.2 ha
  have hpt (x : ℝ) : gaussianPDFReal 0 1 x * F x = C * Real.exp (-b * x ^ 2) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, F, C]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [b]
    ring
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    refine (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).2 ?_
    refine ((integrable_exp_neg_mul_sq hb).const_mul C).congr (ae_of_all _ fun x => ?_)
    change _ = (gaussianPDF 0 1 x).toReal • F x
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hpt]
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    calc
      _ = ∫ x, C * Real.exp (-b * x ^ 2) :=
        integral_congr_ae (ae_of_all _ fun x => hpt x)
      _ = C * Real.sqrt (Real.pi / b) := by rw [integral_const_mul, integral_gaussian]
      _ = _ := by
        have he : Real.pi / b = 2 * Real.pi / (1 - 2 * a) := by
          dsimp only [b]
          field_simp
        have hπ : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hpos : 0 < 1 - 2 * a := by linarith
        have hs := (Real.sqrt_pos.2 hpos).ne'
        rw [he, Real.sqrt_div (by positivity)]
        dsimp only [C]
        field_simp

private theorem integrable_exp_weighted_centeredSquares_le
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) {θ : ℝ} (hθ : ∀ i, |θ * μ i| ≤ 1 / 4) :
    let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
    let F (x : ι → ℝ) := Real.exp (θ * ∑ i, μ i * (x i ^ 2 - 1))
    Integrable F ν ∧ (∫ x, F x ∂ν) ≤ Real.exp (4 * θ ^ 2 * ∑ i, μ i ^ 2) := by
  intro ν F
  let f (i : ι) (x : ℝ) := Real.exp ((θ * μ i) * (x ^ 2 - 1))
  have h (i : ι) := integrable_exp_mul_centeredSquare_gaussianReal (a := θ * μ i)
    (by linarith only [(abs_le.1 (hθ i)).2])
  have he (x : ι → ℝ) : (∏ i, f i (x i)) = F x := by
    simp only [F, f, Finset.mul_sum, Real.exp_sum, mul_assoc]
  refine ⟨(Integrable.fintype_prod (fun i => (h i).1)).congr (ae_of_all _ he), ?_⟩
  calc
    _ = ∫ x, ∏ i, f i (x i) ∂ν := integral_congr_ae (ae_of_all _ fun x => (he x).symm)
    _ = ∏ i, ∫ x, f i x ∂gaussianReal 0 1 := integral_fintype_prod_eq_prod f
    _ ≤ ∏ i, Real.exp (4 * (θ * μ i) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg (fun x => Real.exp_nonneg _)) ?_
      intro i _
      exact (le_of_eq (h i).2).trans (exp_neg_div_sqrt_one_sub_two_mul_le (hθ i))
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem lintegral_rpow_weighted_centeredSquares_le
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
    let F (x : ι → ℝ) := ∑ i, μ i * (x i ^ 2 - 1)
    (∫⁻ x, ‖F x‖ₑ ^ p ∂ν) ≤
      ENNReal.ofReal ((4 * Real.sqrt (∑ i, μ i ^ 2) * p) ^ p * (2 * Real.exp (1 / 4))) := by
  intro ν F
  let σ := Real.sqrt (∑ i, μ i ^ 2)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : 0 ≤ ∑ i, μ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hσsq : σ ^ 2 = ∑ i, μ i ^ 2 := Real.sq_sqrt hsum
  by_cases hz : σ = 0
  · have h0 : ∑ i, μ i ^ 2 = 0 := by rw [← hσsq, hz]; norm_num
    have hμ (i : ι) : μ i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (μ j))).1
        h0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 h
    simp [F, hμ, ENNReal.zero_rpow_of_pos hp0]
  let c := 4 * σ
  have hσ : 0 < σ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  have hc : 0 < c := mul_pos (by norm_num) hσ
  have hμ (i : ι) : |μ i| ≤ σ :=
    Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun i => μ i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have hθ (s : ℝ) (hs : |s| = 1) (i : ι) : |s / c * μ i| ≤ 1 / 4 := by
    rw [abs_mul, abs_div, hs, abs_of_pos hc, div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    dsimp only [c]
    linarith only [hμ i]
  have hExp (s : ℝ) (hs : |s| = 1) :
      let H (x : ι → ℝ) := Real.exp (s / c * F x)
      Integrable H ν ∧ (∫ x, H x ∂ν) ≤ Real.exp (1 / 4) := by
    intro H
    have h := integrable_exp_weighted_centeredSquares_le μ (hθ s hs)
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    have he : 4 * (s / c) ^ 2 * ∑ i, μ i ^ 2 = 1 / 4 := by
      rw [div_pow, hs2, ← hσsq]
      dsimp only [c]
      field_simp
    exact ⟨h.1, h.2.trans_eq (congrArg Real.exp he)⟩
  let U (x : ι → ℝ) := Real.exp (F x / c)
  let V (x : ι → ℝ) := Real.exp (-F x / c)
  have eqU : (fun x => Real.exp ((1 : ℝ) / c * F x)) = U := by
    funext x
    dsimp only [U]
    congr 1
    ring
  have eqV : (fun x => Real.exp ((-1 : ℝ) / c * F x)) = V := by
    funext x
    dsimp only [V]
    congr 1
    ring
  have hU := hExp 1 (by norm_num)
  have hV := hExp (-1) (by norm_num)
  dsimp only at hU hV
  rw [eqU] at hU
  rw [eqV] at hV
  let M := (c * p) ^ p
  have hM : 0 ≤ M := Real.rpow_nonneg (mul_nonneg hc.le hp0.le) p
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (M * (U x + V x)) ∂ν := by
      apply lintegral_mono
      intro x
      change ‖F x‖ₑ ^ p ≤ ENNReal.ofReal (M * (U x + V x))
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (rpow_abs_le_mul_exp_add_exp hp0 hc (F x))
    _ = ENNReal.ofReal (M * ((∫ x, U x ∂ν) + ∫ x, V x ∂ν)) := by
      change (∫⁻ x, ENNReal.ofReal (M * ((U + V) x)) ∂ν) = _
      rw [← ofReal_integral_eq_lintegral_ofReal ((hU.1.add hV.1).const_mul M)
        (ae_of_all _ fun x => mul_nonneg hM (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))),
        integral_const_mul]
      exact congrArg (fun z => ENNReal.ofReal (M * z)) (integral_add hU.1 hV.1)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (add_le_add hU.2 hV.2) hM).trans_eq ?_
      rw [← two_mul]

/-- A finite weighted sum of centered squares of independent standard
Gaussians has a dimension-free `Lᵖ` bound linear in `p`. -/
theorem eLpNorm_weighted_centeredSquares_le {ι : Type*} [Fintype ι] (μ : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun x : ι → ℝ => ∑ i, μ i * (x i ^ 2 - 1)) (ENNReal.ofReal p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (24 * p * Real.sqrt (∑ i, μ i ^ 2)) := by
  let σ := Real.sqrt (∑ i, μ i ^ 2)
  let K := 2 * Real.exp (1 / 4)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hK1 : 1 ≤ K := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    dsimp only [K]
    linarith only [h]
  have hK6 : K ≤ 6 := by
    have h := (Real.exp_le_exp.2 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
      Real.exp_one_lt_d9.le
    dsimp only [K]
    linarith only [h]
  have hKp : K ^ (1 / p) ≤ 6 :=
    ((Real.rpow_le_rpow_of_exponent_le hK1 ((div_le_one₀ hp0).2 hp)).trans_eq
      (Real.rpow_one K)).trans hK6
  have hCont : Continuous (fun x : ι → ℝ => ∑ i, μ i * (x i ^ 2 - 1)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2 |>.sub
      continuous_const)
  have hMeas := hCont.aestronglyMeasurable (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hMeas, ENNReal.toReal_ofReal hp0.le]
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hScale : 0 ≤ 4 * σ * p := by positivity
  calc
    _ ≤ ENNReal.ofReal ((4 * σ * p) ^ p * K) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (lintegral_rpow_weighted_centeredSquares_le μ hp) (by positivity)
    _ = ENNReal.ofReal (4 * σ * p * K ^ (1 / p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hScale _) (zero_le_one.trans hK1),
        ← Real.rpow_mul hScale, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left hKp hScale).trans_eq ?_
      dsimp only [σ]
      ring

-- Restrict the symmetrized rank-two sum to the span of the input vectors.
-- Its matrix in an orthonormal eigenbasis gives the coefficients of the same
-- sum under any symmetric bilinear map.
private theorem exists_orthonormal_diagonal
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup F] [Module ℝ F]
    (B : H →ₗ[ℝ] H →ₗ[ℝ] F) (hB : ∀ x y, B x y = B y x)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (f g : ι → H) :
    ∃ (d : ℕ) (e : Fin d → H) (μ : Fin d → ℝ), Orthonormal ℝ e ∧
      ∑ k, c k • B (f k) (g k) = ∑ i, μ i • B (e i) (e i) := by
  classical
  let E := Submodule.span ℝ (range f ∪ range g)
  let : FiniteDimensional ℝ E :=
    FiniteDimensional.span_of_finite ℝ ((finite_range f).union (finite_range g))
  let u (k : ι) : E := ⟨f k, Submodule.subset_span (Or.inl ⟨k, rfl⟩)⟩
  let v (k : ι) : E := ⟨g k, Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
  let T : E →ₗ[ℝ] E := ∑ k, (c k / 2) •
    ((innerSL ℝ (u k)).toLinearMap.smulRight (v k) +
      (innerSL ℝ (v k)).toLinearMap.smulRight (u k))
  have happ (x : E) : T x =
      ∑ k, (c k / 2) • (inner ℝ (u k) x • v k + inner ℝ (v k) x • u k) := by
    simp [T, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hT : T.IsSymmetric := by
    intro x y
    rw [happ, happ, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    rw [real_inner_comm x (v k), real_inner_comm x (u k)]
    ring
  let d := Module.finrank ℝ E
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = d)
  let μ := hT.eigenvalues (rfl : Module.finrank ℝ E = d)
  let e (i : Fin d) := (b i : H)
  refine ⟨d, e, μ, b.orthonormal.comp_linearIsometry E.subtypeₗᵢ, ?_⟩
  have hexp (x : E) : (x : H) = ∑ i, inner ℝ (b i) x • e i := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, e] using
      congrArg (fun y : E => (y : H)) (b.sum_repr' x).symm
  let a (i j : Fin d) : ℝ := ∑ k, c k * inner ℝ (b i) (u k) * inner ℝ (b j) (v k)
  have hterm (k : ι) : B (f k) (g k) =
      ∑ i, ∑ j, (inner ℝ (b i) (u k) * inner ℝ (b j) (v k)) • B (e i) (e j) := by
    conv_lhs => change B ((u k : E) : H) ((v k : E) : H)
    conv_lhs => rw [hexp (u k), hexp (v k)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun z : ℝ => z • B (e i) (e j)) (mul_comm _ _)
  have hexpand : ∑ k, c k • B (f k) (g k) = ∑ i, ∑ j, a i j • B (e i) (e j) := by
    simp only [hterm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (fun z : ℝ => z • B (e i) (e j))
      (Finset.sum_congr rfl fun k _ => by ring)
  have hswap : ∑ i, ∑ j, a j i • B (e i) (e j) = ∑ i, ∑ j, a i j • B (e i) (e j) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun x => a i j • x) (hB _ _)
  have hcoef (i j : Fin d) : (a i j + a j i) / 2 = if i = j then μ j else 0 := by
    have hmat : inner ℝ (b i) (T (b j)) = (a i j + a j i) / 2 := by
      rw [happ, inner_sum]
      simp only [a, real_inner_smul_right, inner_add_right, ← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm (u k) (b j), real_inner_comm (v k) (b j)]
      ring
    rw [← hmat, hT.apply_eigenvectorBasis, real_inner_smul_right,
      orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs <;> simp [μ]
  rw [hexpand]
  calc
    _ = (1 / 2 : ℝ) • ((∑ i, ∑ j, a i j • B (e i) (e j)) +
        (∑ i, ∑ j, a j i • B (e i) (e j))) := by
      rw [hswap, ← two_smul ℝ, smul_smul]
      norm_num
    _ = ∑ i, ∑ j, ((a i j + a j i) / 2) • B (e i) (e j) := by
      simp only [← Finset.sum_add_distrib, ← add_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun x : ℝ => x • B (e i) (e j)) (by ring)
    _ = _ := by simp only [hcoef, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

section Cylindrical

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

/-- Any finite orthonormal family of deterministic integrands gives jointly
independent standard real Gaussian integrals. -/
theorem IsCylindricalWiener.hasLaw_orthonormal_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) {ι : Type*} [Fintype ι]
    {e : ι → cylindricalIntervalClosure Y} (he : Orthonormal ℝ e) :
    HasLaw (fun ω i => hW.cylindricalIntegration (e i) ω)
      (Measure.pi fun _ : ι => gaussianReal 0 1) P := by
  let I := hW.cylindricalIntegration
  let X (ω : Ω) (i : ι) := I (e i) ω
  let toE := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hX : Measurable X := Measurable.of_eval fun i => (Lp.stronglyMeasurable (I (e i))).measurable
  let Z := toE ∘ X
  have hZ : Measurable Z := toE.measurable.comp hX
  let : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  refine ⟨hX.aemeasurable, toE.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map toE.measurable hX]
  change P.map Z = (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2)
  rw [map_pi_eq_stdGaussian]
  apply Measure.ext_of_charFun
  funext t
  let v := ∑ i, t i • e i
  have hlin : (fun ω => inner ℝ (Z ω) t) =ᵐ[P] (I v : Ω → ℝ) := by
    dsimp only [v]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => t i • I (e i)),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (t i) (I (e i)))] with ω hsum hsmul
    rw [hsum, PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [hsmul i, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      simp only [Z, Function.comp_apply, toE, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, X])
  have hnorm : ‖v‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    dsimp only [v]
    simpa only [conj_trivial, pow_two] using he.inner_sum (fun i => t i) (fun i => t i) Finset.univ
  rw [charFun_map_eq_charFun_map_inner_one hZ.aemeasurable, Measure.map_congr hlin,
    (hW.hasLaw_cylindricalIntegration v).map_eq, hnorm, charFun_gaussianReal, charFun_stdGaussian]
  simp [Real.coe_toNNReal _ (sq_nonneg ‖t‖), neg_div]

private theorem memLp_centeredPair (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    MemLp (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω -
      inner ℝ f g) 2 P := by
  let : HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4 : ℝ)),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have h (u : cylindricalIntervalClosure Y) :
      MemLp (hW.cylindricalIntegration u : Ω → ℝ) 4 P :=
    (hW.hasLaw_cylindricalIntegration u).memLp (memLp_id_gaussianReal 4)
  exact ((h f).fun_mul (h g)).sub (memLp_const _)

/-- The same-noise Wick product of two deterministic cylindrical integrals
as an element of the real Hilbert space of random variables. -/
noncomputable def IsCylindricalWiener.centeredPairLp
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) : Lp ℝ 2 P :=
  (memLp_centeredPair hW f g).toLp _

/-- The `L²` class gives the centered product almost surely. -/
theorem IsCylindricalWiener.ae_centeredPairLp
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    (hW.centeredPairLp f g : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g :=
  (memLp_centeredPair hW f g).coeFn_toLp

private theorem centeredPairLp_add_left (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    hW.centeredPairLp (f + g) u = hW.centeredPairLp f u + hW.centeredPairLp g u := by
  let I := hW.cylindricalIntegration
  have hI : (I (f + g) : Ω → ℝ) =ᵐ[P] fun ω => I f ω + I g ω := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  apply Lp.ext
  filter_upwards [hW.ae_centeredPairLp (f + g) u, hW.ae_centeredPairLp f u,
    hW.ae_centeredPairLp g u, Lp.coeFn_add (hW.centeredPairLp f u) (hW.centeredPairLp g u), hI]
    with ω hfg hf hg hsum hω
  rw [hfg, hsum, Pi.add_apply, hf, hg, hω, inner_add_left]
  ring

private theorem centeredPairLp_smul_left (hW : IsCylindricalWiener 𝓕 P W)
    (c : ℝ) (f g : cylindricalIntervalClosure Y) :
    hW.centeredPairLp (c • f) g = c • hW.centeredPairLp f g := by
  let I := hW.cylindricalIntegration
  have hI : (I (c • f) : Ω → ℝ) =ᵐ[P] fun ω => c • I f ω := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  apply Lp.ext
  filter_upwards [hW.ae_centeredPairLp (c • f) g, hW.ae_centeredPairLp f g,
    Lp.coeFn_smul c (hW.centeredPairLp f g), hI] with ω hcf hf hsm hω
  rw [hcf, hsm, Pi.smul_apply, hf, hω, real_inner_smul_left f g c]
  simp only [smul_eq_mul]
  ring

private theorem centeredPairLp_comm (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) : hW.centeredPairLp f g = hW.centeredPairLp g f := by
  apply Lp.ext
  filter_upwards [hW.ae_centeredPairLp f g, hW.ae_centeredPairLp g f] with ω hf hg
  rw [hf, hg, real_inner_comm f g, mul_comm]

private noncomputable def centeredPairBilin (hW : IsCylindricalWiener 𝓕 P W) :
    cylindricalIntervalClosure Y →ₗ[ℝ] cylindricalIntervalClosure Y →ₗ[ℝ] Lp ℝ 2 P :=
  LinearMap.mk₂ ℝ hW.centeredPairLp (centeredPairLp_add_left hW) (centeredPairLp_smul_left hW)
    (fun f g u => by
      rw [centeredPairLp_comm hW f (g + u), centeredPairLp_add_left,
        centeredPairLp_comm hW g f, centeredPairLp_comm hW u f])
    (fun c f g => by
      rw [centeredPairLp_comm hW f (c • g), centeredPairLp_smul_left,
        centeredPairLp_comm hW g f])

private theorem inner_centeredPairLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u v : cylindricalIntervalClosure Y) :
    inner ℝ (hW.centeredPairLp f g) (hW.centeredPairLp u v) =
      inner ℝ f u * inner ℝ g v + inner ℝ f v * inner ℝ g u := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, (hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g) *
        (hW.cylindricalIntegration u ω * hW.cylindricalIntegration v ω - inner ℝ u v) ∂P := by
      apply integral_congr_ae
      filter_upwards [hW.ae_centeredPairLp f g, hW.ae_centeredPairLp u v] with ω hf hu
      rw [hf, hu, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![f, g, u, v]

private theorem eLpNorm_sum_centeredPairLp_self_le (hW : IsCylindricalWiener 𝓕 P W)
    {ι : Type*} [Fintype ι] {e : ι → cylindricalIntervalClosure Y}
    (he : Orthonormal ℝ e) (c : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    let Z : Lp ℝ 2 P := ∑ i, c i • hW.centeredPairLp (e i) (e i)
    eLpNorm (Z : Ω → ℝ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * ‖Z‖) := by
  classical
  intro Z
  let X (ω : Ω) (i : ι) := hW.cylindricalIntegration (e i) ω
  let F (x : ι → ℝ) := ∑ i, c i * (x i ^ 2 - 1)
  let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hX : HasLaw X ν P := hW.hasLaw_orthonormal_cylindricalIntegration he
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2 |>.sub continuous_const)
  have hae : (Z : Ω → ℝ) =ᵐ[P] F ∘ X := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i => c i • hW.centeredPairLp (e i) (e i)),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (hW.centeredPairLp (e i) (e i))),
      ae_all_iff.2 (fun i => hW.ae_centeredPairLp (e i) (e i))] with ω hsum hsmul hprod
    change _ = ∑ i, c i * ((X ω i) ^ 2 - 1)
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul i, Pi.smul_apply, hprod i, smul_eq_mul,
      real_inner_self_eq_norm_sq, he.1 i, one_pow, pow_two]
  have horth (i j : ι) : inner ℝ (hW.centeredPairLp (e i) (e i))
      (hW.centeredPairLp (e j) (e j)) = if i = j then 2 else 0 := by
    rw [inner_centeredPairLp, orthonormal_iff_ite.1 he i j]
    split_ifs <;> norm_num
  have hsq : ‖Z‖ ^ 2 = 2 * ∑ i, c i ^ 2 := by
    change ‖∑ i, c i • hW.centeredPairLp (e i) (e i)‖ ^ 2 = _
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, horth, mul_ite, mul_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring)
  have hσ : Real.sqrt (∑ i, c i ^ 2) ≤ ‖Z‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [hsq]
    have hsum : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
    linarith
  rw [eLpNorm_congr_ae hae, ← eLpNorm_map_measure hF.aestronglyMeasurable hX.aemeasurable,
    hX.map_eq]
  exact (eLpNorm_weighted_centeredSquares_le c hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσ (by positivity)))

/-- Finite sums of same-noise centered products satisfy the dimension-free
second-chaos moment estimate. -/
theorem IsCylindricalWiener.eLpNorm_sum_centeredPairLp_le
    (hW : IsCylindricalWiener 𝓕 P W) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (f g : ι → cylindricalIntervalClosure Y) {p : ℝ} (hp : 1 ≤ p) :
    let Z : Lp ℝ 2 P := ∑ i, c i • hW.centeredPairLp (f i) (g i)
    eLpNorm (Z : Ω → ℝ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * ‖Z‖) := by
  dsimp only
  obtain ⟨d, e, μ, he, hEq⟩ := exists_orthonormal_diagonal (centeredPairBilin hW)
    (centeredPairLp_comm hW) c f g
  change (∑ i, c i • hW.centeredPairLp (f i) (g i)) =
    (∑ j, μ j • hW.centeredPairLp (e j) (e j)) at hEq
  rw [hEq]
  exact eLpNorm_sum_centeredPairLp_self_le hW he μ hp

/-- The closed second Gaussian chaos generated by the cylindrical integrals. -/
@[expose] noncomputable def IsCylindricalWiener.secondChaos (hW : IsCylindricalWiener 𝓕 P W) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (range fun q : cylindricalIntervalClosure Y × cylindricalIntervalClosure Y =>
    hW.centeredPairLp q.1 q.2)).topologicalClosure

/-- Every individual centered pair belongs to the second chaos. -/
theorem IsCylindricalWiener.centeredPairLp_mem_secondChaos
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    hW.centeredPairLp f g ∈ hW.secondChaos :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(f, g), rfl⟩)

private theorem eLpNorm_le_of_mem_span_centeredPairLp
    (hW : IsCylindricalWiener 𝓕 P W) {Z : Lp ℝ 2 P}
    (hZ : Z ∈ Submodule.span ℝ (range fun q : cylindricalIntervalClosure Y ×
      cylindricalIntervalClosure Y => hW.centeredPairLp q.1 q.2))
    {p : ℝ} (hp : 1 ≤ p) : eLpNorm (Z : Ω → ℝ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (24 * p * ‖Z‖) := by
  let U := cylindricalIntervalClosure Y
  let B (q : U × U) := hW.centeredPairLp q.1 q.2
  change Z ∈ Submodule.span ℝ (range B) at hZ
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hZ
  let f (q : c.support) : U := q.val.1
  let g (q : c.support) : U := q.val.2
  let a (q : c.support) : ℝ := c q.val
  have hsum : (∑ q, a q • hW.centeredPairLp (f q) (g q)) = Z := by
    change (∑ q : c.support, c q.val • B q.val) = Z
    calc
      _ = ∑ q ∈ c.support, c q • B q := Finset.sum_coe_sort _ _
      _ = Z := hc
  rw [← hsum]
  exact hW.eLpNorm_sum_centeredPairLp_le a f g hp

/-- The second-chaos moment estimate persists under Hilbert-space limits. -/
theorem IsCylindricalWiener.eLpNorm_le_of_mem_secondChaos
    (hW : IsCylindricalWiener 𝓕 P W) {Z : Lp ℝ 2 P} (hZ : Z ∈ hW.secondChaos)
    {p : ℝ} (hp : 1 ≤ p) : eLpNorm (Z : Ω → ℝ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (24 * p * ‖Z‖) := by
  rw [IsCylindricalWiener.secondChaos, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hZ
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hZ
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun k => Lp.aestronglyMeasurable (u (ns k))) (Z : Ω → ℝ) (Lp.aestronglyMeasurable Z) hae
  have hconv : Tendsto (fun k => ENNReal.ofReal (24 * p * ‖u (ns k)‖)) atTop
      (𝓝 (ENNReal.ofReal (24 * p * ‖Z‖))) :=
    ENNReal.tendsto_ofReal
      (((continuous_norm.tendsto Z).comp (hlim.comp hns.tendsto_atTop)).const_mul _)
  exact hle.trans ((liminf_le_liminf (Eventually.of_forall fun k =>
    eLpNorm_le_of_mem_span_centeredPairLp hW (hu (ns k)) hp)).trans_eq hconv.liminf_eq)

/-- Bochner integration in `L²(P)` preserves the closed second chaos. -/
theorem IsCylindricalWiener.integral_mem_secondChaos
    (hW : IsCylindricalWiener 𝓕 P W) {α : Type*} [MeasurableSpace α] {η : Measure α}
    {V : α → Lp ℝ 2 P} (hV : Integrable V η) (h : ∀ᵐ t ∂η, V t ∈ hW.secondChaos) :
    (∫ t, V t ∂η) ∈ hW.secondChaos := by
  have hclosed : IsClosed (hW.secondChaos : Set (Lp ℝ 2 P)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro w hw
  rw [← integral_inner hV w]
  exact integral_eq_zero_of_ae (h.mono fun t ht => Submodule.inner_left_of_mem_orthogonal ht hw)

end Cylindrical

end YangMillsGlobal
