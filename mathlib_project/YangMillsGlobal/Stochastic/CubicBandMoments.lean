module

public import YangMillsGlobal.Stochastic.ResonantObjects
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Cubic moments of cylindrical Wiener integrals

Polarizing the Gaussian sixth moment gives the covariance of diagonal
cubic Wick products. Polarizing each triple then gives exactly the six
pairings between the triples.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The cubic Wick subtraction with the three pair covariances in the
order `xy`, `xz`, `yz`. -/
@[expose] def wickCubic (x y z cxy cxz cyz : ℝ) : ℝ :=
  x * y * z - cxy * z - cxz * y - cyz * x

section Gaussian

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem holderTriple_of_pos_real {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) : HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q)
      (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (by positivity) (by positivity), h]

private theorem holderTriple_six_six_three : HolderTriple (6 : ℝ≥0∞) 6 3 := by
  convert holderTriple_of_pos_real (p := 6) (q := 6) (r := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

private theorem holderTriple_three_six_two : HolderTriple (3 : ℝ≥0∞) 6 2 := by
  convert holderTriple_of_pos_real (p := 3) (q := 6) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

private theorem holderTriple_two_two_one : HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩

private theorem memLp_two_cylindricalTriple (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    MemLp (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω *
      hW.cylindricalIntegration u ω) 2 P := by
  let := holderTriple_six_six_three
  let := holderTriple_three_six_two
  have h6 (a : cylindricalIntervalClosure Y) :
      MemLp (hW.cylindricalIntegration a : Ω → ℝ) 6 P :=
    (hW.hasLaw_cylindricalIntegration a).memLp (memLp_id_gaussianReal 6)
  have hfg : MemLp (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω)
      3 P := (h6 f).fun_mul (h6 g)
  exact hfg.fun_mul (h6 u)

private theorem memLp_wickCylindricalTriple (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    MemLp (fun ω => wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
      (hW.cylindricalIntegration u ω) (inner ℝ f g) (inner ℝ f u) (inner ℝ g u)) 2 P :=
  (((memLp_two_cylindricalTriple hW f g u).sub
      ((Lp.memLp (hW.cylindricalIntegration u)).const_mul _)).sub
      ((Lp.memLp (hW.cylindricalIntegration g)).const_mul _)).sub
      ((Lp.memLp (hW.cylindricalIntegration f)).const_mul _)

private noncomputable def wickTripleLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) : Lp ℝ 2 P :=
  (memLp_wickCylindricalTriple hW f g u).toLp _

private theorem ae_wickTripleLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    (wickTripleLp hW f g u : Ω → ℝ) =ᵐ[P] fun ω =>
      wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
        (hW.cylindricalIntegration u ω) (inner ℝ f g) (inner ℝ f u) (inner ℝ g u) :=
  (memLp_wickCylindricalTriple hW f g u).coeFn_toLp

private theorem integral_pow_six_cylindricalIntegration (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) :
    (∫ ω, (hW.cylindricalIntegration f ω) ^ 6 ∂P) = 15 * ‖f‖ ^ 6 := by
  have h := hW.integral_norm_even_pow_sub_cylindricalIntegration f 0 3
  rw [sub_zero] at h
  have hZero : (hW.cylindricalIntegration 0 : Ω → ℝ) =ᵐ[P] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 P
  have he : (fun ω => ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration 0 ω‖ ^
      (2 * 3 : ℕ)) =ᵐ[P] fun ω => (hW.cylindricalIntegration f ω) ^ 6 := by
    filter_upwards [hZero] with ω hω
    rw [hω, Pi.zero_apply, sub_zero, Real.norm_eq_abs, pow_mul, sq_abs]
    ring
  rw [integral_congr_ae he] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

private theorem ae_cylindricalIntegration_add (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    (hW.cylindricalIntegration (f + g) : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω + hW.cylindricalIntegration g ω := by
  rw [map_add]
  exact Lp.coeFn_add _ _

private theorem ae_cylindricalIntegration_sub (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    (hW.cylindricalIntegration (f - g) : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω := by
  rw [map_sub]
  exact Lp.coeFn_sub _ _

private theorem ae_cylindricalIntegration_smul (hW : IsCylindricalWiener 𝓕 P W)
    (a : ℝ) (f : cylindricalIntervalClosure Y) :
    (hW.cylindricalIntegration (a • f) : Ω → ℝ) =ᵐ[P]
      fun ω => a * hW.cylindricalIntegration f ω := by
  rw [map_smul]
  exact Lp.coeFn_smul _ _

private theorem sixth_moment_polarization (x y : ℝ) :
    34 * ((x + y) ^ 6 - (x - y) ^ 6) -
        ((2 * x + y) ^ 6 - (2 * x - y) ^ 6) -
        ((x + 2 * y) ^ 6 - (x - 2 * y) ^ 6) = 720 * (x ^ 3 * y ^ 3) := by
  ring

private theorem sixth_variance_polarization (a b c : ℝ) :
    34 * (15 * (a + b + 2 * c) ^ 3 - 15 * (a + b - 2 * c) ^ 3) -
        (15 * (4 * a + b + 4 * c) ^ 3 - 15 * (4 * a + b - 4 * c) ^ 3) -
        (15 * (a + 4 * b + 4 * c) ^ 3 - 15 * (a + 4 * b - 4 * c) ^ 3) =
      720 * (9 * a * b * c + 6 * c ^ 3) := by
  ring

private theorem integrable_pow_six_cylindrical (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) :
    Integrable (fun ω => (hW.cylindricalIntegration f ω) ^ 6) P := by
  let := holderTriple_two_two_one
  have h := memLp_two_cylindricalTriple hW f f f
  exact (h.integrable_mul h).congr (ae_of_all _ fun ω => by
    change _ * _ = (hW.cylindricalIntegration f ω) ^ 6
    ring)

private theorem integral_pow_six_linearComb
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (s t : ℝ) :
    let H ω := (s * hW.cylindricalIntegration f ω + t * hW.cylindricalIntegration g ω) ^ 6
    Integrable H P ∧ (∫ ω, H ω ∂P) =
      15 * (s ^ 2 * ‖f‖ ^ 2 + t ^ 2 * ‖g‖ ^ 2 + 2 * s * t * inner ℝ f g) ^ 3 := by
  intro H
  let u := s • f + t • g
  have hn : ‖u‖ ^ 2 = s ^ 2 * ‖f‖ ^ 2 + t ^ 2 * ‖g‖ ^ 2 + 2 * s * t * inner ℝ f g := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm f g, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have he : (fun ω => (hW.cylindricalIntegration u ω) ^ 6) =ᵐ[P] H := by
    filter_upwards [ae_cylindricalIntegration_add hW (s • f) (t • g),
      ae_cylindricalIntegration_smul hW s f, ae_cylindricalIntegration_smul hW t g] with ω huv hf hg
    change (hW.cylindricalIntegration (s • f + t • g) ω) ^ 6 =
      (s * hW.cylindricalIntegration f ω + t * hW.cylindricalIntegration g ω) ^ 6
    rw [huv, hf, hg]
  refine ⟨(integrable_pow_six_cylindrical hW u).congr he, ?_⟩
  rw [integral_congr_ae he.symm, integral_pow_six_cylindricalIntegration,
    show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hn]

private theorem integral_pow_three_mul_pow_three
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    (∫ ω, (hW.cylindricalIntegration f ω) ^ 3 * (hW.cylindricalIntegration g ω) ^ 3 ∂P) =
      9 * ‖f‖ ^ 2 * ‖g‖ ^ 2 * inner ℝ f g + 6 * (inner ℝ f g) ^ 3 := by
  let X := hW.cylindricalIntegration f
  let Z := hW.cylindricalIntegration g
  let A (s t : ℝ) (ω : Ω) := (s * X ω + t * Z ω) ^ 6
  let D (s t : ℝ) (ω : Ω) := A s t ω - A s (-t) ω
  have hInt (s t : ℝ) : Integrable (D s t) P :=
    (integral_pow_six_linearComb hW f g s t).1.sub
      (integral_pow_six_linearComb hW f g s (-t)).1
  have hVal (s t : ℝ) :
      (∫ ω, D s t ω ∂P) =
        15 * (s ^ 2 * ‖f‖ ^ 2 + t ^ 2 * ‖g‖ ^ 2 + 2 * s * t * inner ℝ f g) ^ 3 -
          15 * (s ^ 2 * ‖f‖ ^ 2 + (-t) ^ 2 * ‖g‖ ^ 2 + 2 * s * (-t) * inner ℝ f g) ^ 3 := by
    calc
      _ = (∫ ω, A s t ω ∂P) - ∫ ω, A s (-t) ω ∂P :=
        integral_sub (integral_pow_six_linearComb hW f g s t).1
          (integral_pow_six_linearComb hW f g s (-t)).1
      _ = _ := congrArg₂ (· - ·) (integral_pow_six_linearComb hW f g s t).2
        (integral_pow_six_linearComb hW f g s (-t)).2
  have hPoint (ω : Ω) :
      34 * D 1 1 ω - D 2 1 ω - D 1 2 ω = 720 * (X ω ^ 3 * Z ω ^ 3) := by
    simpa only [D, A, one_mul, neg_mul, sub_eq_add_neg] using sixth_moment_polarization (X ω) (Z ω)
  have h := calc
    720 * (∫ ω, X ω ^ 3 * Z ω ^ 3 ∂P) = ∫ ω, 34 * D 1 1 ω - D 2 1 ω - D 1 2 ω ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω => (hPoint ω).symm)
    _ = (∫ ω, 34 * D 1 1 ω - D 2 1 ω ∂P) - ∫ ω, D 1 2 ω ∂P :=
      integral_sub (((hInt 1 1).const_mul 34).sub (hInt 2 1)) (hInt 1 2)
    _ = (34 * (∫ ω, D 1 1 ω ∂P) - ∫ ω, D 2 1 ω ∂P) - ∫ ω, D 1 2 ω ∂P := by
      have he : (∫ ω, 34 * D 1 1 ω - D 2 1 ω ∂P) =
          (∫ ω, 34 * D 1 1 ω ∂P) - ∫ ω, D 2 1 ω ∂P :=
        integral_sub ((hInt 1 1).const_mul 34) (hInt 2 1)
      rw [he, integral_const_mul]
    _ = 720 * (9 * ‖f‖ ^ 2 * ‖g‖ ^ 2 * inner ℝ f g + 6 * (inner ℝ f g) ^ 3) := by
      rw [hVal, hVal, hVal]
      linear_combination sixth_variance_polarization (‖f‖ ^ 2) (‖g‖ ^ 2) (inner ℝ f g)
  linarith only [h]

private theorem integral_pow_three_mul_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    (∫ ω, (hW.cylindricalIntegration f ω) ^ 3 * hW.cylindricalIntegration g ω ∂P) =
      3 * ‖f‖ ^ 2 * inner ℝ f g := by
  let X := hW.cylindricalIntegration f
  let Z := hW.cylindricalIntegration g
  have h := hW.integral_four_cylindricalIntegration ![f, f, f, g]
  change (∫ ω, X ω * X ω * (X ω * Z ω) ∂P) =
    inner ℝ f f * inner ℝ f g + inner ℝ f f * inner ℝ f g + inner ℝ f g * inner ℝ f f at h
  calc
    _ = ∫ ω, X ω * X ω * (X ω * Z ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by
        change X ω ^ 3 * Z ω = X ω * X ω * (X ω * Z ω)
        ring)
    _ = _ := by rw [h, real_inner_self_eq_norm_sq]; ring

private theorem memLp_pow_three_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalClosure Y) :
    MemLp (fun ω => (hW.cylindricalIntegration f ω) ^ 3) 2 P := by
  have he : (fun ω => hW.cylindricalIntegration f ω *
      hW.cylindricalIntegration f ω * hW.cylindricalIntegration f ω) =ᵐ[P]
      fun ω => (hW.cylindricalIntegration f ω) ^ 3 := ae_of_all _ fun ω => by
    change _ * _ * _ = (hW.cylindricalIntegration f ω) ^ 3
    ring
  exact MemLp.ae_eq he (memLp_two_cylindricalTriple hW f f f)

private theorem inner_wickTripleLp_diagonal
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    inner ℝ (wickTripleLp hW f f f) (wickTripleLp hW g g g) = 6 * (inner ℝ f g) ^ 3 := by
  let X := hW.cylindricalIntegration f
  let Z := hW.cylindricalIntegration g
  let a := ‖f‖ ^ 2
  let b := ‖g‖ ^ 2
  let c := inner ℝ f g
  let A (ω : Ω) := X ω ^ 3
  let B (ω : Ω) := Z ω ^ 3
  let U (ω : Ω) := 3 * a * X ω
  let V (ω : Ω) := 3 * b * Z ω
  let := holderTriple_two_two_one
  have hA : MemLp A 2 P := memLp_pow_three_cylindricalIntegration hW f
  have hB : MemLp B 2 P := memLp_pow_three_cylindricalIntegration hW g
  have hU : MemLp U 2 P := (Lp.memLp X).const_mul _
  have hV : MemLp V 2 P := (Lp.memLp Z).const_mul _
  have hAB : Integrable (fun ω => A ω * B ω) P := hA.integrable_mul hB
  have hAV : Integrable (fun ω => A ω * V ω) P := hA.integrable_mul hV
  have hUB : Integrable (fun ω => U ω * B ω) P := hU.integrable_mul hB
  have hUV : Integrable (fun ω => U ω * V ω) P := hU.integrable_mul hV
  have hLp : inner ℝ (wickTripleLp hW f f f) (wickTripleLp hW g g g) =
      ∫ ω, ((A ω - U ω) * (B ω - V ω)) ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_wickTripleLp hW f f f, ae_wickTripleLp hW g g g] with ω hf hg
    rw [hf, hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      RCLike.inner_apply, conj_trivial]
    dsimp only [wickCubic, A, B, U, V, a, b, X, Z]
    ring
  have hAV' : (∫ ω, A ω * V ω ∂P) = (3 * b) * (3 * a * c) := by
    calc
      _ = ∫ ω, (3 * b) * (X ω ^ 3 * Z ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          change X ω ^ 3 * (3 * b * Z ω) = 3 * b * (X ω ^ 3 * Z ω)
          ring)
      _ = _ := by rw [integral_const_mul, integral_pow_three_mul_cylindricalIntegration]
  have hUB' : (∫ ω, U ω * B ω ∂P) = (3 * a) * (3 * b * c) := by
    calc
      _ = ∫ ω, (3 * a) * (Z ω ^ 3 * X ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          change 3 * a * X ω * Z ω ^ 3 = 3 * a * (Z ω ^ 3 * X ω)
          ring)
      _ = _ := by
        rw [integral_const_mul, integral_pow_three_mul_cylindricalIntegration, real_inner_comm f g]
  have hUV' : (∫ ω, U ω * V ω ∂P) = (3 * a) * (3 * b) * c := by
    calc
      _ = ∫ ω, ((3 * a) * (3 * b)) * (X ω * Z ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          change (3 * a * X ω) * (3 * b * Z ω) = (3 * a * (3 * b)) * (X ω * Z ω)
          ring)
      _ = _ := by rw [integral_const_mul, hW.integral_mul_cylindricalIntegration]
  rw [hLp]
  calc
    _ = ∫ ω, A ω * B ω - A ω * V ω - U ω * B ω + U ω * V ω ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by
        change (A ω - U ω) * (B ω - V ω) = A ω * B ω - A ω * V ω - U ω * B ω + U ω * V ω
        ring)
    _ = (∫ ω, A ω * B ω - A ω * V ω - U ω * B ω ∂P) + ∫ ω, U ω * V ω ∂P :=
      integral_add ((hAB.sub hAV).sub hUB) hUV
    _ = ((∫ ω, A ω * B ω - A ω * V ω ∂P) - ∫ ω, U ω * B ω ∂P) + ∫ ω, U ω * V ω ∂P :=
      congrArg (fun x : ℝ => x + ∫ ω, U ω * V ω ∂P) (integral_sub (hAB.sub hAV) hUB)
    _ = ((∫ ω, A ω * B ω ∂P) - (∫ ω, A ω * V ω ∂P) - ∫ ω, U ω * B ω ∂P) +
        ∫ ω, U ω * V ω ∂P :=
      congrArg (fun x : ℝ => x - (∫ ω, U ω * B ω ∂P) + ∫ ω, U ω * V ω ∂P)
        (integral_sub hAB hAV)
    _ = _ := by
      have h := integral_pow_three_mul_pow_three hW f g
      change (∫ ω, A ω * B ω ∂P) = 9 * a * b * c + 6 * c ^ 3 at h
      rw [h, hAV', hUB', hUV']
      change _ = 6 * c ^ 3
      ring

private theorem ae_wickTripleLp_diagonal_add_smul_smul
    (hW : IsCylindricalWiener 𝓕 P W) (f g u : cylindricalIntervalClosure Y) (s t : ℝ) :
    let a := f + s • g + t • u
    (wickTripleLp hW a a a : Ω → ℝ) =ᵐ[P] fun ω =>
      let X := hW.cylindricalIntegration f ω + s * hW.cylindricalIntegration g ω +
        t * hW.cylindricalIntegration u ω
      X ^ 3 - 3 * inner ℝ a a * X := by
  intro a
  filter_upwards [ae_wickTripleLp hW a a a, ae_cylindricalIntegration_add hW (f + s • g) (t • u),
    ae_cylindricalIntegration_add hW f (s • g), ae_cylindricalIntegration_smul hW s g,
    ae_cylindricalIntegration_smul hW t u] with ω hWick h₁ h₂ hg hu
  rw [hWick]
  change wickCubic (hW.cylindricalIntegration (f + s • g + t • u) ω)
    (hW.cylindricalIntegration (f + s • g + t • u) ω)
    (hW.cylindricalIntegration (f + s • g + t • u) ω)
    (inner ℝ a a) (inner ℝ a a) (inner ℝ a a) = _
  rw [h₁, h₂, hg, hu]
  dsimp only [wickCubic]
  ring

private theorem wickTripleLp_polarization
    (hW : IsCylindricalWiener 𝓕 P W) (f g u : cylindricalIntervalClosure Y) :
    let a := f + (1 : ℝ) • g + (1 : ℝ) • u
    let b := f + (1 : ℝ) • g + (-1 : ℝ) • u
    let c := f + (-1 : ℝ) • g + (1 : ℝ) • u
    let d := f + (-1 : ℝ) • g + (-1 : ℝ) • u
    (wickTripleLp hW a a a - wickTripleLp hW b b b) -
      (wickTripleLp hW c c c - wickTripleLp hW d d d) = (24 : ℝ) • wickTripleLp hW f g u := by
  intro a b c d
  let A := wickTripleLp hW a a a
  let B := wickTripleLp hW b b b
  let C := wickTripleLp hW c c c
  let D := wickTripleLp hW d d d
  change (A - B) - (C - D) = (24 : ℝ) • wickTripleLp hW f g u
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (A - B) (C - D), Lp.coeFn_sub A B, Lp.coeFn_sub C D,
    Lp.coeFn_smul (24 : ℝ) (wickTripleLp hW f g u), ae_wickTripleLp hW f g u,
    ae_wickTripleLp_diagonal_add_smul_smul hW f g u 1 1,
    ae_wickTripleLp_diagonal_add_smul_smul hW f g u 1 (-1),
    ae_wickTripleLp_diagonal_add_smul_smul hW f g u (-1) 1,
    ae_wickTripleLp_diagonal_add_smul_smul hW f g u (-1) (-1)] with ω h₁ h₂ h₃ h₄ hfg ha hb hc hd
  rw [h₁, h₄, Pi.sub_apply, Pi.smul_apply, h₂, h₃, Pi.sub_apply, Pi.sub_apply, hfg]
  change A ω - B ω - (C ω - D ω) = _
  have ha' := ha
  have hb' := hb
  have hc' := hc
  have hd' := hd
  change A ω = _ at ha'
  change B ω = _ at hb'
  change C ω = _ at hc'
  change D ω = _ at hd'
  rw [ha', hb', hc', hd']
  simp only [wickCubic, one_smul, neg_smul, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, real_inner_comm f g, real_inner_comm f u, real_inner_comm g u,
    smul_eq_mul]
  ring

private theorem inner_wickTripleLp_right_diagonal
    (hW : IsCylindricalWiener 𝓕 P W) (f g u v : cylindricalIntervalClosure Y) :
    inner ℝ (wickTripleLp hW f g u) (wickTripleLp hW v v v) =
      6 * inner ℝ f v * inner ℝ g v * inner ℝ u v := by
  have h := congrArg (fun Q : Lp ℝ 2 P => inner ℝ Q (wickTripleLp hW v v v))
    (wickTripleLp_polarization hW f g u)
  simp only [inner_sub_left, real_inner_smul_left, inner_wickTripleLp_diagonal,
    one_smul, neg_smul, inner_add_left, inner_neg_left] at h
  linear_combination -h / 24

private theorem inner_wickTripleLp
    (hW : IsCylindricalWiener 𝓕 P W) (f g u a b c : cylindricalIntervalClosure Y) :
    inner ℝ (wickTripleLp hW f g u) (wickTripleLp hW a b c) =
      inner ℝ f a * inner ℝ g b * inner ℝ u c + inner ℝ f a * inner ℝ g c * inner ℝ u b +
      inner ℝ f b * inner ℝ g a * inner ℝ u c + inner ℝ f b * inner ℝ g c * inner ℝ u a +
      inner ℝ f c * inner ℝ g a * inner ℝ u b + inner ℝ f c * inner ℝ g b * inner ℝ u a := by
  have h := congrArg (fun Q : Lp ℝ 2 P => inner ℝ (wickTripleLp hW f g u) Q)
    (wickTripleLp_polarization hW a b c)
  simp only [inner_sub_right, real_inner_smul_right, inner_wickTripleLp_right_diagonal,
    one_smul, neg_smul, inner_add_right, inner_neg_right] at h
  linear_combination -h / 24

private theorem inner_wickTripleLp_eq_zero_of_column
    (hW : IsCylindricalWiener 𝓕 P W) (f g : Fin 3 → cylindricalIntervalClosure Y) (j : Fin 3)
    (h : ∀ i, inner ℝ (f i) (g j) = 0) :
    inner ℝ (wickTripleLp hW (f 0) (f 1) (f 2)) (wickTripleLp hW (g 0) (g 1) (g 2)) = 0 := by
  rw [inner_wickTripleLp]
  fin_cases j
  · change ∀ i, inner ℝ (f i) (g 0) = 0 at h
    simp only [h, zero_mul, mul_zero, add_zero]
  · change ∀ i, inner ℝ (f i) (g 1) = 0 at h
    simp only [h, zero_mul, mul_zero, add_zero]
  · change ∀ i, inner ℝ (f i) (g 2) = 0 at h
    simp only [h, zero_mul, mul_zero, add_zero]

private theorem integral_cube_cylindricalIntegration_zero
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalClosure Y) :
    (∫ ω, (hW.cylindricalIntegration f ω) ^ 3 ∂P) = 0 := by
  have h := hW.hasLaw_cylindricalIntegration f
  have hNeg : HasLaw (fun ω => -hW.cylindricalIntegration f ω)
      (gaussianReal 0 (Real.toNNReal (‖f‖ ^ 2))) P := by
    simpa only [neg_zero, Pi.neg_def] using gaussianReal_neg h
  have hm (μ : Measure ℝ) : AEStronglyMeasurable (fun x : ℝ => x ^ 3) μ :=
    (continuous_id.pow 3).aestronglyMeasurable
  have he : (∫ ω, (hW.cylindricalIntegration f ω) ^ 3 ∂P) =
      -∫ ω, (hW.cylindricalIntegration f ω) ^ 3 ∂P := by
    calc
      _ = ∫ x, x ^ 3 ∂gaussianReal 0 (Real.toNNReal (‖f‖ ^ 2)) := h.integral_comp (hm _)
      _ = ∫ ω, (-hW.cylindricalIntegration f ω) ^ 3 ∂P := (hNeg.integral_comp (hm _)).symm
      _ = ∫ ω, -((hW.cylindricalIntegration f ω) ^ 3) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          change (-hW.cylindricalIntegration f ω) ^ 3 = -((hW.cylindricalIntegration f ω) ^ 3)
          ring)
      _ = _ := integral_neg (fun ω => (hW.cylindricalIntegration f ω) ^ 3)
  linarith only [he]

private theorem integral_wickTripleLp_diagonal_zero
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalClosure Y) :
    (∫ ω, wickTripleLp hW f f f ω ∂P) = 0 := by
  let X := hW.cylindricalIntegration f
  let a := inner ℝ f f
  have hA : Integrable (fun ω => X ω ^ 3) P :=
    (memLp_pow_three_cylindricalIntegration hW f).integrable (by norm_num)
  have hX : Integrable (X : Ω → ℝ) P := (Lp.memLp X).integrable (by norm_num)
  have hMean : (∫ ω, X ω ∂P) = 0 := by
    have h := hW.hasLaw_cylindricalIntegration f
    exact h.integral_eq.trans integral_id_gaussianReal
  calc
    _ = ∫ ω, X ω ^ 3 - (3 * a) * X ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_wickTripleLp hW f f f] with ω hw
      rw [hw]
      change wickCubic (X ω) (X ω) (X ω) a a a = _
      unfold wickCubic
      ring
    _ = (∫ ω, X ω ^ 3 ∂P) - ∫ ω, (3 * a) * X ω ∂P :=
      integral_sub hA (hX.const_mul _)
    _ = _ := by rw [integral_cube_cylindricalIntegration_zero, integral_const_mul, hMean]; ring

private theorem integral_wickTripleLp_zero
    (hW : IsCylindricalWiener 𝓕 P W) (f g u : cylindricalIntervalClosure Y) :
    (∫ ω, wickTripleLp hW f g u ω ∂P) = 0 := by
  let c : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ)
  have hRep (V : Lp ℝ 2 P) : inner ℝ c V = ∫ ω, V ω ∂P := by
    simpa only [setIntegral_univ] using
      (L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P univ) V)
  have hDiag (v : cylindricalIntervalClosure Y) : inner ℝ c (wickTripleLp hW v v v) = 0 :=
    (hRep _).trans (integral_wickTripleLp_diagonal_zero hW v)
  have h := congrArg (fun V : Lp ℝ 2 P => inner ℝ c V) (wickTripleLp_polarization hW f g u)
  simp only [inner_sub_right, hDiag, real_inner_smul_right, sub_zero] at h
  rw [← hRep]
  linarith only [h]

/-- For six real integrals against one cylindrical Wiener process,
the expectation of the product of cubic Wick polynomials is exactly the
sum of the six cross-pairings of their time-space rows. -/
theorem IsCylindricalWiener.integral_wickCubic_mul_wickCubic_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g u a b c : cylindricalIntervalClosure Y) :
    let X := hW.cylindricalIntegration
    (∫ ω, wickCubic (X f ω) (X g ω) (X u ω) (inner ℝ f g) (inner ℝ f u) (inner ℝ g u) *
      wickCubic (X a ω) (X b ω) (X c ω) (inner ℝ a b) (inner ℝ a c) (inner ℝ b c) ∂P) =
      inner ℝ f a * inner ℝ g b * inner ℝ u c + inner ℝ f a * inner ℝ g c * inner ℝ u b +
      inner ℝ f b * inner ℝ g a * inner ℝ u c + inner ℝ f b * inner ℝ g c * inner ℝ u a +
      inner ℝ f c * inner ℝ g a * inner ℝ u b + inner ℝ f c * inner ℝ g b * inner ℝ u a := by
  intro X
  refine Eq.trans ?_ (inner_wickTripleLp hW f g u a b c)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_wickTripleLp hW f g u, ae_wickTripleLp hW a b c] with ω hf ha
  rw [hf, ha, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem mul_three_le_of_abs_le {a b c A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    a * b * c ≤ A * B * C := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    hc (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))

private theorem norm_sq_wickTripleLp_le
    (hW : IsCylindricalWiener 𝓕 P W) (f g u : cylindricalIntervalClosure Y) :
    ‖wickTripleLp hW f g u‖ ^ 2 ≤ 6 * ‖f‖ ^ 2 * ‖g‖ ^ 2 * ‖u‖ ^ 2 := by
  let M := ‖f‖ ^ 2 * ‖g‖ ^ 2 * ‖u‖ ^ 2
  have h (i j k : cylindricalIntervalClosure Y)
      (hM : (‖f‖ * ‖i‖) * (‖g‖ * ‖j‖) * (‖u‖ * ‖k‖) = M) :
      inner ℝ f i * inner ℝ g j * inner ℝ u k ≤ M :=
    (mul_three_le_of_abs_le (abs_real_inner_le_norm f i) (abs_real_inner_le_norm g j)
      (abs_real_inner_le_norm u k)).trans_eq hM
  rw [← real_inner_self_eq_norm_sq, inner_wickTripleLp]
  have h1 := h f g u (by dsimp only [M]; ring)
  have h2 := h f u g (by dsimp only [M]; ring)
  have h3 := h g f u (by dsimp only [M]; ring)
  have h4 := h g u f (by dsimp only [M]; ring)
  have h5 := h u f g (by dsimp only [M]; ring)
  have h6 := h u g f (by dsimp only [M]; ring)
  dsimp only [M] at h1 h2 h3 h4 h5 h6
  linarith only [h1, h2, h3, h4, h5, h6]

private theorem continuousOn_of_continuousOn_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : ℝ → E} {D : Set ℝ}
    (h : ContinuousOn (fun p : ℝ × ℝ => inner ℝ (V p.1) (V p.2)) (D ×ˢ D)) :
    ContinuousOn V D := by
  have hdiag : ContinuousOn (fun t => inner ℝ (V t) (V t)) D :=
    h.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ ht => ⟨ht, ht⟩)
  intro t ht
  have hm : ContinuousOn (fun s => inner ℝ (V s) (V t)) D :=
    h.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, ht⟩)
  have hs := (hdiag.sub ((continuousOn_const (c := (2 : ℝ))).mul hm)).add
    (continuousOn_const (c := inner ℝ (V t) (V t)))
  have hsq : ContinuousOn (fun s => ‖V s - V t‖ ^ 2) D := by
    refine hs.congr ?_
    intro s _
    change ‖V s - V t‖ ^ 2 = inner ℝ (V s) (V s) - 2 * inner ℝ (V s) (V t) +
      inner ℝ (V t) (V t)
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnorm : ContinuousOn (fun s => ‖V s - V t‖) D := by
    refine (Real.continuous_sqrt.comp_continuousOn hsq).congr ?_
    intro s _
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have htend := hnorm t ht
  change Tendsto (fun s => ‖V s - V t‖) (𝓝[D] t) (𝓝 ‖V t - V t‖) at htend
  simpa only [sub_self, norm_zero] using htend

private theorem continuousOn_wickTripleLp
    (hW : IsCylindricalWiener 𝓕 P W) (f : Fin 3 → ℝ → cylindricalIntervalClosure Y)
    {D : Set ℝ} (hf : ∀ i, ContinuousOn (f i) D) :
    ContinuousOn (fun t => wickTripleLp hW (f 0 t) (f 1 t) (f 2 t)) D := by
  apply continuousOn_of_continuousOn_inner
  let c (i j : Fin 3) (p : ℝ × ℝ) := inner ℝ (f i p.1) (f j p.2)
  have hc (i j : Fin 3) : ContinuousOn (c i j) (D ×ˢ D) :=
    ((hf i).comp' (s := D ×ˢ D) continuous_fst.continuousOn (fun _ hp => hp.1)).inner
      ((hf j).comp' (s := D ×ˢ D) continuous_snd.continuousOn (fun _ hp => hp.2))
  have term (j k l : Fin 3) : ContinuousOn (fun p => c 0 j p * c 1 k p * c 2 l p) (D ×ˢ D) :=
    ((hc 0 j).mul (hc 1 k)).mul (hc 2 l)
  refine (((((term 0 1 2).add (term 0 2 1)).add (term 1 0 2)).add
    (term 1 2 0)).add (term 2 0 1)).add (term 2 1 0) |>.congr ?_
  intro p _
  exact inner_wickTripleLp hW (f 0 p.1) (f 1 p.1) (f 2 p.1) (f 0 p.2) (f 1 p.2) (f 2 p.2)

end Gaussian

section Rows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem norm_sq_testedKernelRow_le
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {v : Y} {t Q : ℝ}
    (hQ : 0 ≤ Q) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z : ℝ × Torus2 => (K z.1 z.2).adjoint v))
    (hVar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤ ENNReal.ofReal Q) :
    ‖F‖ ^ 2 ≤ ‖v‖ ^ 2 * Q := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := F
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) t
  let R := D.indicator (fun z : ℝ × Torus2 => (K z.1 z.2).adjoint v)
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hNorm : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hm : μ = (volume : Measure ℝ).prod (volume : Measure Torus2) :=
    Measure.volume_eq_prod _ _
  have hProd : AEMeasurable (fun z => ‖R z‖ₑ ^ (2 : ℕ))
      ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← hm]
    exact (hR.enorm : AEMeasurable (fun z => ‖R z‖ₑ) μ).pow_const _
  let c := ‖v‖ₑ ^ (2 : ℕ)
  have hc : c ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hPt (s : ℝ) :
      (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Ioc (0 : ℝ) t).indicator (fun s => c * ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs, ← lintegral_const_mul' _ _ hc]
      apply lintegral_mono
      intro y
      change ‖R (s, y)‖ₑ ^ 2 ≤ c * ‖K s y‖ₑ ^ 2
      rw [show R (s, y) = (K s y).adjoint v from indicator_of_mem (show (s, y) ∈ D from hs) _]
      have h : ‖(K s y).adjoint v‖ ≤ ‖v‖ * ‖K s y‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map, mul_comm] using
          (K s y).adjoint.le_opNorm v
      have he : ‖(K s y).adjoint v‖ₑ ≤ ‖v‖ₑ * ‖K s y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h
      rw [← mul_pow]
      exact pow_le_pow_left' he 2
    · rw [indicator_of_notMem hs]
      have h (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ D from hs) _
      simp only [h, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
  have hBound : ‖f‖ₑ ^ (2 : ℕ) ≤ c * ENNReal.ofReal Q := by
    rw [hNorm, hm, lintegral_prod _ hProd]
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ hc]
    exact mul_le_mul' le_rfl hVar
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hQ)).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hBound

private theorem inner_eq_zero_of_later_lagLocalized_test
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (L : ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {s t : ℝ} (x : Torus2) (u v : Y)
    {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) s).indicator (fun z : ℝ × Torus2 => (L z.1 z.2).adjoint u))
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        (lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2).adjoint v))
    (hGap : 16 * (N ^ 2)⁻¹ < t - s) : inner ℝ F G = 0 := by
  change inner ℝ (F : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hf hg
  rw [hf, hg]
  by_cases hs : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) s
  · by_cases ht : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · have hLag : 16 * (N ^ 2)⁻¹ < t - z.1 :=
        hGap.trans_le (sub_le_sub_left (show z.1 ≤ s from hs.2) t)
      have hb : 16 < N ^ 2 * (t - z.1) := by
        rw [← div_eq_mul_inv] at hLag
        simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hN 2)).1 hLag
      rw [indicator_of_mem ht,
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x z.1 z.2
          (fun hl => (not_le_of_gt hb) hl.2)]
      simp
    · rw [indicator_of_notMem ht, inner_zero_right]
  · rw [indicator_of_notMem hs, inner_zero_left]

end Rows

section TimeMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem integral_sq_of_ae_eq_Lp {X : Ω → ℝ} {F : Lp ℝ 2 P}
    (hX : X =ᵐ[P] F) : (∫ ω, X ω ^ 2 ∂P) = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX] with ω h
  change X ω ^ 2 = inner ℝ (F ω) (F ω)
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem cubicProductMoments_of_joint
    {T R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {V : ℝ → Lp ℝ 2 P} (hVCont : ContinuousOn V (Icc (0 : ℝ) T))
    {Q : ℝ × Ω → ℝ} (hMeasQ : Measurable Q)
    (hAe : ∀ t ∈ Icc (0 : ℝ) T, (fun ω => Q (t, ω)) =ᵐ[P] V t)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ‖V t‖ ^ 2 ≤ M)
    (hZero : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
      inner ℝ (V s) (V t) = 0) :
    (∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun ω => Q (t, ω)) 2 P ∧ (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
      (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
    ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
      MemLp (fun ω => ∫ t in a..b, Q (t, ω)) 2 P ∧
      (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M := by
  let D := Icc (0 : ℝ) T
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨MemLp.ae_eq (hAe t ht).symm (Lp.memLp (V t)),
      (integral_sq_of_ae_eq_Lp (hAe t ht)).trans_le (hV t ht)⟩
  · intro s hs t ht hGap
    have hEq : (fun ω => Q (s, ω) * Q (t, ω)) =ᵐ[P] fun ω => V s ω * V t ω :=
      (hAe s hs).mul (hAe t ht)
    exact (integral_congr_ae hEq).trans
      (by simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using
        hZero s hs t ht hGap)
  · intro a b ha hab hb
    let η : Measure ℝ := volume.restrict (Ioc a b)
    have hSub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ D := ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hInt : Integrable V η :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        ((hVCont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    have hAeη : ∀ᵐ t ∂η, (fun ω => Q (t, ω)) =ᵐ[P] V t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      exact hAe t (hSub t ht)
    obtain ⟨hProd, hEq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hMeasQ hAeη
    have hTimeEq : (fun ω => ∫ t in a..b, Q (t, ω)) =ᵐ[P]
        ((∫ t in Ioc a b, V t : Lp ℝ 2 P) : Ω → ℝ) := by
      simpa only [intervalIntegral.integral_of_le hab] using hEq
    have hBound : ‖∫ t in Ioc a b, V t‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * M := by
      refine norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hM hInt
        (fun t ht => hV t (hSub t ht)) (fun s hs t ht => hZero s (hSub s hs) t (hSub t ht))
    exact ⟨hProd.prod_left_ae.mono fun _ h =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h,
      MemLp.ae_eq hTimeEq.symm (Lp.memLp _), (integral_sq_of_ae_eq_Lp hTimeEq).trans_le hBound⟩

end TimeMoments

section Joint

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem exists_joint_wickTriple_of_rows
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 ≤ T)
    (f : Fin 3 → ℝ → cylindricalIntervalClosure Y) (Z : Fin 3 → ℝ × Ω → ℝ)
    (hfCont : ∀ i, ContinuousOn (f i) (Icc (0 : ℝ) T))
    (hMeasZ : ∀ i, Measurable (Z i))
    (hTest : ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => Z i (t, ω)) =ᵐ[P] hW.cylindricalIntegration (f i t)) :
    ∃ Q : ℝ × Ω → ℝ, Measurable Q ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ ω, Q (t, ω) =
        wickCubic (Z 0 (t, ω)) (Z 1 (t, ω)) (Z 2 (t, ω))
          (∫ ξ, Z 0 (t, ξ) * Z 1 (t, ξ) ∂P)
          (∫ ξ, Z 0 (t, ξ) * Z 2 (t, ξ) ∂P)
          (∫ ξ, Z 1 (t, ξ) * Z 2 (t, ξ) ∂P)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (fun ω => Q (t, ω)) =ᵐ[P]
        wickTripleLp hW (f 0 t) (f 1 t) (f 2 t) := by
  let D := Icc (0 : ℝ) T
  let c := projIcc (0 : ℝ) T hT
  let g (i j : Fin 3) (t : ℝ) := inner ℝ (f i (c t)) (f j (c t))
  have hg (i j : Fin 3) : Continuous (g i j) := by
    have hi : Continuous (fun t : D => f i t) :=
      continuousOn_iff_continuous_domRestrict.1 (hfCont i)
    have hj : Continuous (fun t : D => f j t) :=
      continuousOn_iff_continuous_domRestrict.1 (hfCont j)
    exact (hi.inner hj).comp continuous_projIcc
  have hProj (i j : Fin 3) (t : ℝ) (ht : t ∈ D) : g i j t = inner ℝ (f i t) (f j t) := by
    have ht' : (c t : ℝ) = t := by
      change (projIcc (0 : ℝ) T hT t : ℝ) = t
      rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
    simp only [g, ht']
  let Q (u : ℝ × Ω) := wickCubic (Z 0 u) (Z 1 u) (Z 2 u)
    (g 0 1 u.1) (g 0 2 u.1) (g 1 2 u.1)
  have hMean (i j : Fin 3) (t : ℝ) (ht : t ∈ D) :
      (∫ ω, Z i (t, ω) * Z j (t, ω) ∂P) = g i j t := by
    rw [hProj i j t ht]
    have he : (fun ω => Z i (t, ω) * Z j (t, ω)) =ᵐ[P]
        fun ω => hW.cylindricalIntegration (f i t) ω * hW.cylindricalIntegration (f j t) ω :=
      (hTest i t ht).mul (hTest j t ht)
    exact (integral_congr_ae he).trans (hW.integral_mul_cylindricalIntegration (f i t) (f j t))
  have hmg (i j : Fin 3) : Measurable (fun p : ℝ × Ω => g i j p.1) :=
    (hg i j).measurable.comp measurable_fst
  have hMeas : Measurable Q :=
    ((((hMeasZ 0).mul (hMeasZ 1)).mul (hMeasZ 2)).sub ((hmg 0 1).mul (hMeasZ 2))).sub
      ((hmg 0 2).mul (hMeasZ 1)) |>.sub ((hmg 1 2).mul (hMeasZ 0))
  refine ⟨Q, hMeas, fun t ht ω => ?_, fun t ht => ?_⟩
  · change wickCubic (Z 0 (t, ω)) (Z 1 (t, ω)) (Z 2 (t, ω)) (g 0 1 t) (g 0 2 t) (g 1 2 t) = _
    rw [← hMean 0 1 t ht, ← hMean 0 2 t ht, ← hMean 1 2 t ht]
  · filter_upwards [ae_all_iff.2 (fun i => hTest i t ht),
      ae_wickTripleLp hW (f 0 t) (f 1 t) (f 2 t)] with ω hω hw
    change wickCubic (Z 0 (t, ω)) (Z 1 (t, ω)) (Z 2 (t, ω)) (g 0 1 t) (g 0 2 t) (g 1 2 t) = _
    rw [hw, hω 0, hω 1, hω 2, hProj 0 1 t ht, hProj 0 2 t ht, hProj 1 2 t ht]

end Joint

section Curvature

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Order-zero second moments for Wick products of three tested curvature
bands. The time integral gains the narrowest lag bandwidth. Both the
product and the pathwise band limits use the original Wiener process. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvature_cubicBand_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) (N : Fin 3 → ℝ), (∀ i, 0 < N i) →
      ∀ (x : Fin 3 → Torus2) (v : Fin 3 → OneFormVal 𝔤),
      let R := 16 * min ((N 0 ^ 2)⁻¹) (min ((N 1 ^ 2)⁻¹) ((N 2 ^ 2)⁻¹))
      let M := 6 * (‖v 0‖ ^ 2 * (C * G ^ 2)) * (‖v 1‖ ^ 2 * (C * G ^ 2)) *
        (‖v 2‖ ^ 2 * (C * G ^ 2))
      ∃ (X : Fin 3 → ℝ × Ω → OneFormVal 𝔤) (Q : ℝ × Ω → ℝ),
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) t (x i)) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (t, ω)))) ∧
        let Z (i : Fin 3) (t : ℝ) (ω : Ω) := inner ℝ (v i) (X i (t, ω))
        let c (i j : Fin 3) (t : ℝ) := ∫ ω, Z i t ω * Z j t ω ∂P
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ ω, Q (t, ω) = wickCubic (Z 0 t ω) (Z 1 t ω) (Z 2 t ω)
            (c 0 1 t) (c 0 2 t) (c 1 2 t)) ∧
          (∫ ω, Q (t, ω) ∂P) = 0 ∧
          MemLp (fun ω => Q (t, ω)) 2 P ∧ (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
          (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
          MemLp (fun ω => ∫ t in a..b, Q (t, ω)) 2 P ∧
          (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M := by
  intro G
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedCurvature_le hκ hT hq
  obtain ⟨_, _, hContinuity⟩ :=
    hI.exists_continuous_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  obtain ⟨_, _, hVersion⟩ :=
    hI.exists_measurable_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN x v R M
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  let D := Icc (0 : ℝ) T
  let J (i : Fin 3) (t : ℝ) := lagLocalizedCovariantHeatKernel q ρ χ ε (N i) t (x i)
  choose F X hX hRows hFixed hRaw _hTime using
    fun i : Fin 3 => hVersion hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  choose F' hCont hRows' _hTime' using
    fun i : Fin 3 => hContinuity hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  have hF (i : Fin 3) (t : ℝ) (ht : t ∈ D) : F i t = F' i t :=
    funext fun j => Subtype.ext (Lp.ext ((hRows i t ht j).trans (hRows' i t ht j).symm))
  let f (i : Fin 3) (t : ℝ) := cylindricalVectorTest (F i t) (innerSL ℝ (v i))
  have hfCont (i : Fin 3) : ContinuousOn (f i) D := by
    change ContinuousOn (fun t => ∑ j : I, (innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j) •
      F i t j) D
    refine continuousOn_finsetSum _ fun j _ => ?_
    have h : ContinuousOn (fun t => F i t j) D :=
      (hCont i j).congr (fun t ht => congrFun (hF i t ht) j)
    exact h.const_smul ((innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j))
  have hf (i : Fin 3) (t : ℝ) (ht : t ∈ D) :
      (f i t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        (J i t z.1 z.2).adjoint (v i)) :=
    ae_cylindricalVectorTest_eq_adjoint (J i t) 0 t (F i t) (v i) (hRows i t ht)
  have hfSq (i : Fin 3) (t : ℝ) (ht : t ∈ D) : ‖f i t‖ ^ 2 ≤ ‖v i‖ ^ 2 * (C * G ^ 2) :=
    norm_sq_testedKernelRow_le (mul_nonneg hC.le (sq_nonneg _)) (hf i t ht)
      (hVar hρ hχ hSupp ε (N i) (hN i) t ht (x i))
  let Z (i : Fin 3) (u : ℝ × Ω) := (innerSL ℝ (v i)) (X i u)
  let V (t : ℝ) := wickTripleLp hW (f 0 t) (f 1 t) (f 2 t)
  have hTest (i : Fin 3) (t : ℝ) (ht : t ∈ D) :
      (fun ω => Z i (t, ω)) =ᵐ[P] hW.cylindricalIntegration (f i t) := by
    have h : (fun ω => Z i (t, ω)) =ᵐ[P]
        fun ω => (innerSL ℝ (v i)) (hW.cylindricalVectorIntegral (F i t) ω) :=
      (hFixed i t ht).mono (fun _ h => congrArg (innerSL ℝ (v i)) h)
    exact h.trans (hW.ae_apply_cylindricalVectorIntegral (F i t) (innerSL ℝ (v i)))
  have hV (t : ℝ) (ht : t ∈ D) : ‖V t‖ ^ 2 ≤ M := by
    have hh (i : Fin 3) : 0 ≤ ‖v i‖ ^ 2 * (C * G ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hC.le (sq_nonneg _))
    refine (norm_sq_wickTripleLp_le hW (f 0 t) (f 1 t) (f 2 t)).trans ?_
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hfSq 0 t ht) (by norm_num))
      (hfSq 1 t ht) (sq_nonneg _) (mul_nonneg (by norm_num) (hh 0))) (hfSq 2 t ht)
      (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hh 0)) (hh 1))
  have hLater (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D) (i j : Fin 3)
      (hGap : 16 * (N j ^ 2)⁻¹ < t - s) : inner ℝ (f i s) (f j t) = 0 :=
    inner_eq_zero_of_later_lagLocalized_test q (J i s) ρ hSupp ε (hN j) (x j) (v i) (v j)
      (hf i s hs) (hf j t ht) hGap
  have hRchoice : ∃ j : Fin 3, R = 16 * (N j ^ 2)⁻¹ := by
    let r (i : Fin 3) := (N i ^ 2)⁻¹
    change ∃ j : Fin 3, 16 * min (r 0) (min (r 1) (r 2)) = 16 * r j
    rcases min_choice (r 0) (min (r 1) (r 2)) with h | h
    · exact ⟨0, congrArg (fun x : ℝ => 16 * x) h⟩
    · rcases min_choice (r 1) (r 2) with h' | h'
      · exact ⟨1, congrArg (fun x : ℝ => 16 * x) (h.trans h')⟩
      · exact ⟨2, congrArg (fun x : ℝ => 16 * x) (h.trans h')⟩
  obtain ⟨j, hj⟩ := hRchoice
  have hOrdered (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < t - s) : inner ℝ (V s) (V t) = 0 := by
    have hz (i : Fin 3) : inner ℝ (f i s) (f j t) = 0 :=
      hLater s hs t ht i j (hj ▸ hGap)
    exact inner_wickTripleLp_eq_zero_of_column hW (fun i => f i s) (fun i => f i t) j hz
  have hZero (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < |t - s|) : inner ℝ (V s) (V t) = 0 := by
    rcases le_total s t with h | h
    · exact hOrdered s hs t ht (by simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hGap)
    · rw [real_inner_comm (V t) (V s)]
      exact hOrdered t ht s hs (by simpa only [abs_of_nonpos (sub_nonpos.2 h), neg_sub] using hGap)
  have hMeasZ (i : Fin 3) : Measurable (Z i) :=
    (innerSL ℝ (v i)).continuous.measurable.comp (hX i)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨Q, hMeasQ, hValue, hAe⟩ :=
    exists_joint_wickTriple_of_rows hW hI.1.1.le f Z hfCont hMeasZ hTest
  have hVCont : ContinuousOn V D := continuousOn_wickTripleLp hW f hfCont
  obtain ⟨hPoint, hCov, hInt⟩ := cubicProductMoments_of_joint hR hM hVCont hMeasQ hAe hV hZero
  have hMean (t : ℝ) (ht : t ∈ D) : (∫ ω, Q (t, ω) ∂P) = 0 :=
    (integral_congr_ae (hAe t ht)).trans (integral_wickTripleLp_zero hW (f 0 t) (f 1 t) (f 2 t))
  refine ⟨X, Q, hX, hMeasQ, hRaw, ?_, hCov, hInt⟩
  intro t ht
  exact ⟨hValue t ht, hMean t ht, hPoint t ht⟩

end Curvature

end YangMillsGlobal
