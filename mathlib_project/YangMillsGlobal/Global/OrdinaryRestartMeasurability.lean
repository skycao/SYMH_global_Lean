module

public import YangMillsGlobal.Global.OrdinaryRestart
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel
public import YangMillsGlobal.Gauge.FourierDensity

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Restart limits of jointly measurable approximants

Internal support for representing the restarted state of L13657–13666 by a measurable kernel.
If jointly measurable approximants converge for almost every fixed input under the fresh
cylindrical Wiener law, they converge almost surely along the restart. The resulting kernel
has the conditional law of the corresponding fixed-input limit. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω Y H E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace H]
  [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  {σ : Ω → WithTop ℝ≥0} {θ : Ω → H}

/-- The restart inputs at which a sequence of kernels converges. -/
@[expose] def restartConvergenceSet (F : ℕ → H × TestedWienerPath Y → E) :
    Set (H × TestedWienerPath Y) :=
  {z | ∃ v, Tendsto (fun n => F n z) atTop (𝓝 v)}

/-- The pointwise limit of a sequence of restart kernels, and `0` where it does not exist. -/
@[expose] noncomputable def restartLimitKernel (F : ℕ → H × TestedWienerPath Y → E) :
    H × TestedWienerPath Y → E :=
  (restartConvergenceSet F).indicator fun z => limUnder atTop fun n => F n z

theorem measurableSet_restartConvergenceSet {F : ℕ → H × TestedWienerPath Y → E}
    (hF : ∀ n, Measurable (F n)) : MeasurableSet (restartConvergenceSet F) := by
  unfold restartConvergenceSet
  exact StronglyMeasurable.measurableSet_exists_tendsto fun n => (hF n).stronglyMeasurable

theorem measurable_restartLimitKernel {F : ℕ → H × TestedWienerPath Y → E}
    (hF : ∀ n, Measurable (F n)) : Measurable (restartLimitKernel F) := by
  unfold restartLimitKernel
  exact (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (hF n).stronglyMeasurable)).measurable.indicator
    (measurableSet_restartConvergenceSet hF)

theorem restartLimitKernel_eq_of_tendsto {F : ℕ → H × TestedWienerPath Y → E}
    {z : H × TestedWienerPath Y} {v : E} (h : Tendsto (fun n => F n z) atTop (𝓝 v)) :
    restartLimitKernel F z = v :=
  (indicator_of_mem (show ∃ v, Tendsto (fun n => F n z) atTop (𝓝 v) from ⟨v, h⟩) _).trans
    h.limUnder_eq

/-- A pathwise limit of the approximants is a.e. the limit kernel. No measurability needed. -/
theorem ae_eq_restartLimitKernel_of_tendsto {F : ℕ → H × TestedWienerPath Y → E}
    {X : Ω → TestedWienerPath Y} {U : Ω → E}
    (hU : ∀ᵐ ω ∂P, Tendsto (fun n => F n (θ ω, X ω)) atTop (𝓝 (U ω))) :
    U =ᵐ[P] fun ω => restartLimitKernel F (θ ω, X ω) := by
  filter_upwards [hU] with ω hω
  exact (restartLimitKernel_eq_of_tendsto hω).symm

/-- A measurable set of inputs whose fixed-input sections are fresh-law null for a.e. input
in the incoming law is avoided by the restart almost surely. -/
theorem IsCylindricalWiener.ae_ordinaryRestart_mem_of_ae_ae
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {C : Set (H × TestedWienerPath Y)} (hC : MeasurableSet C)
    (hsec : ∀ᵐ b ∂(P.map θ), ∀ᵐ x ∂(P.map (testedWienerPath W)), (b, x) ∈ C) :
    ∀ᵐ ω ∂P, (θ ω, testedWienerPath (shiftNoise W σ) ω) ∈ C := by
  have hθ' : Measurable θ := hθ.mono hσ.measurableSpace_le le_rfl
  have hZ : Measurable (fun ω => (θ ω, testedWienerPath (shiftNoise W σ) ω)) :=
    hθ'.prodMk (hW.measurable_testedWienerPath_shiftNoise hσ)
  have hlaw : P.map (fun ω => (θ ω, testedWienerPath (shiftNoise W σ) ω)) =
      (P.map θ).prod (P.map (testedWienerPath W)) := by
    have h := hW.map_restrict_ordinaryRestart hσ hfin hθ (K := id) measurable_id
      MeasurableSet.univ
    simpa only [Measure.restrict_univ, Measure.map_id, id_eq] using h
  have hnull : (P.map θ).prod (P.map (testedWienerPath W)) Cᶜ = 0 := by
    rw [Measure.prod_apply hC.compl]
    have h0 : (fun b => P.map (testedWienerPath W) (Prod.mk b ⁻¹' Cᶜ)) =ᵐ[P.map θ] 0 := by
      filter_upwards [hsec] with b hb
      exact ae_iff.1 hb
    exact (lintegral_congr_ae h0).trans lintegral_zero
  rw [← hlaw, Measure.map_apply hZ hC.compl] at hnull
  exact ae_iff.2 hnull

/-- Internal restart transfer lemma. Jointly measurable approximants converging for a.e. fixed input
under the fresh law converge almost surely along the restart, to the measurable limit kernel. -/
theorem IsCylindricalWiener.ae_tendsto_restartLimitKernel_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {F : ℕ → H × TestedWienerPath Y → E} (hF : ∀ n, Measurable (F n))
    {G : H → TestedWienerPath Y → E}
    (hfix : ∀ᵐ b ∂(P.map θ), ∀ᵐ x ∂(P.map (testedWienerPath W)),
      Tendsto (fun n => F n (b, x)) atTop (𝓝 (G b x))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => F n (θ ω, testedWienerPath (shiftNoise W σ) ω)) atTop
      (𝓝 (restartLimitKernel F (θ ω, testedWienerPath (shiftNoise W σ) ω))) := by
  have hC := hW.ae_ordinaryRestart_mem_of_ae_ae hσ hfin hθ
    (measurableSet_restartConvergenceSet hF)
    (hfix.mono fun b hb => hb.mono fun x hx =>
      (show ∃ v, Tendsto (fun n => F n (b, x)) atTop (𝓝 v) from ⟨G b x, hx⟩))
  filter_upwards [hC] with ω hω
  have hω' : ∃ v, Tendsto (fun n => F n (θ ω, testedWienerPath (shiftNoise W σ) ω))
      atTop (𝓝 v) := hω
  obtain ⟨v, hv⟩ := hω'
  rw [restartLimitKernel_eq_of_tendsto hv]
  exact hv

/-- Internal stopped-law lemma. The conditional law of a nonnegative functional of the
restart limit is the fixed-input integral of the fixed-input limit `G`. `G` need not be
measurable in either variable. -/
theorem IsCylindricalWiener.condLExp_restartLimitKernel_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {F : ℕ → H × TestedWienerPath Y → E} (hF : ∀ n, Measurable (F n))
    {G : H → TestedWienerPath Y → E}
    (hfix : ∀ᵐ b ∂(P.map θ), ∀ᵐ x ∂(P.map (testedWienerPath W)),
      Tendsto (fun n => F n (b, x)) atTop (𝓝 (G b x)))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    condLExp hσ.measurableSpace P
        (fun ω => g (restartLimitKernel F (θ ω, testedWienerPath (shiftNoise W σ) ω))) =ᵐ[P]
      fun ω => ∫⁻ x, g (G (θ ω) x) ∂(P.map (testedWienerPath W)) := by
  have hθ' : Measurable θ := hθ.mono hσ.measurableSpace_le le_rfl
  have h := hW.condLExp_ordinaryRestart hσ hfin hθ
    (K := fun z => g (restartLimitKernel F z)) (hg.comp (measurable_restartLimitKernel hF))
  filter_upwards [h, ae_of_ae_map hθ'.aemeasurable hfix] with ω hω hfixω
  refine hω.trans (lintegral_congr_ae ?_)
  filter_upwards [hfixω] with x hx
  exact congrArg g (restartLimitKernel_eq_of_tendsto hx)

/-- Internal (conditional helper, not a source result): an observable that is the pathwise
limit of the approximants along the restart has the fixed-input conditional law. -/
theorem IsCylindricalWiener.condLExp_ordinaryRestart_of_tendsto_approx
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {F : ℕ → H × TestedWienerPath Y → E} (hF : ∀ n, Measurable (F n))
    {G : H → TestedWienerPath Y → E}
    (hfix : ∀ᵐ b ∂(P.map θ), ∀ᵐ x ∂(P.map (testedWienerPath W)),
      Tendsto (fun n => F n (b, x)) atTop (𝓝 (G b x)))
    {U : Ω → E} (hU : ∀ᵐ ω ∂P, Tendsto
      (fun n => F n (θ ω, testedWienerPath (shiftNoise W σ) ω)) atTop (𝓝 (U ω)))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    condLExp hσ.measurableSpace P (fun ω => g (U ω)) =ᵐ[P]
      fun ω => ∫⁻ x, g (G (θ ω) x) ∂(P.map (testedWienerPath W)) :=
  (condLExp_congr_ae (mΩ := hσ.measurableSpace)
    ((ae_eq_restartLimitKernel_of_tendsto hU).fun_comp g)).trans
    (hW.condLExp_restartLimitKernel_ordinaryRestart hσ hfin hθ hF hfix hg)

end YangMillsGlobal

end

/-! # Moving test evaluation through fixed Fourier modes

Internal support for the stopped Wiener law at L13650–13668. A tested path is
evaluated at a parameter-dependent test through Fourier partial sums with fixed
trigonometric tests and measurable coefficients. The resulting kernel is jointly
measurable on parameters × `TestedWienerPath`. On paths whose evaluation at the
given time is a distribution, it is the actual evaluation. -/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace YangMillsGlobal

variable {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-! ### Finite Fourier sums with parameter coefficients -/

/-- `∑_{k∈s} (2π)⁻² (a_k x(t, cos k, e) + b_k x(t, sin k, e))`. -/
@[expose] noncomputable def fourierPartialEval (a b : (Fin 2 → ℤ) → ℝ)
    (s : Finset (Fin 2 → ℤ)) (t : ℝ≥0) (e : Y) (x : TestedWienerPath Y) : ℝ :=
  ∑ k ∈ s, (2 * Real.pi)⁻¹ ^ 2 *
    (a k * x (t, trigCos k, e) + b k * x (t, trigSin k, e))

/-- Each finite sum is jointly measurable once its coefficients are measurable. -/
theorem measurable_fourierPartialEval [MeasurableSpace H] {a b : H → (Fin 2 → ℤ) → ℝ}
    (ha : ∀ k, Measurable fun h => a h k) (hb : ∀ k, Measurable fun h => b h k)
    (s : Finset (Fin 2 → ℤ)) (t : ℝ≥0) (e : Y) :
    Measurable fun p : H × TestedWienerPath Y =>
      fourierPartialEval (a p.1) (b p.1) s t e p.2 := by
  unfold fourierPartialEval
  refine Finset.measurable_sum s fun k _ => ?_
  have hc : Measurable fun p : H × TestedWienerPath Y => p.2 (t, trigCos k, e) :=
    (measurable_pi_apply (t, trigCos k, e)).comp measurable_snd
  have hs : Measurable fun p : H × TestedWienerPath Y => p.2 (t, trigSin k, e) :=
    (measurable_pi_apply (t, trigSin k, e)).comp measurable_snd
  exact measurable_const.mul
    ((((ha k).comp measurable_fst).mul hc).add (((hb k).comp measurable_fst).mul hs))

/-- On a path that is linear at time `t` and direction `e`, the Fourier sum is the
evaluation at the trigonometric partial sum. -/
theorem fourierPartialEval_eq_inner {x : TestedWienerPath Y} {t : ℝ≥0} {e : Y}
    {u : TestDual Y} (hx : ∀ ψ : testFunctions, x (t, ψ, e) = inner ℝ (u ψ) e)
    (φ : testFunctions) (s : Finset (Fin 2 → ℤ)) :
    fourierPartialEval (testCosCoeff φ) (testSinCoeff φ) s t e x =
      inner ℝ (u (∑ k ∈ s, testFourierTerm φ k)) e := by
  simp only [fourierPartialEval, hx, map_sum, sum_inner, testFourierTerm, map_add,
    map_smul, map_smulₛₗ, RingHom.id_apply, real_inner_smul_left, inner_add_left]

/-- Convergence to the actual evaluation when the path at time `t` is a distribution. -/
theorem tendsto_fourierPartialEval {x : TestedWienerPath Y} {t : ℝ≥0} {e : Y}
    {u : TestDual Y} (hu : IsDistribution u)
    (hx : ∀ ψ : testFunctions, x (t, ψ, e) = inner ℝ (u ψ) e) (φ : testFunctions) :
    Tendsto (fun s => fourierPartialEval (testCosCoeff φ) (testSinCoeff φ) s t e x)
      atTop (𝓝 (x (t, φ, e))) := by
  obtain ⟨m, C, hC⟩ := hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((tendsto_cNorm_sub_sum_testFourierTerm φ m).const_mul C).mul_const ‖e‖
  simp only [mul_zero, zero_mul] at hlim
  have hb (s : Finset (Fin 2 → ℤ)) :
      ‖fourierPartialEval (testCosCoeff φ) (testSinCoeff φ) s t e x - x (t, φ, e)‖ ≤
        C * cNorm m ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)) *
          ‖e‖ := by
    rw [norm_sub_rev, fourierPartialEval_eq_inner hx φ s, hx, ← inner_sub_left,
      ← map_sub u]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [Submodule.coe_sub, Submodule.coe_sum] using
        hC (φ - ∑ k ∈ s, testFourierTerm φ k)) (norm_nonneg e))
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

/-! ### The limit kernel along frequency boxes -/

/-- The frequency box `[-n, n]²`. -/
@[expose] noncomputable def fourierBox (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem tendsto_fourierBox : Tendsto fourierBox atTop atTop := by
  refine Filter.tendsto_atTop_finset_of_monotone ?_ ?_
  · intro m n hmn
    exact Fintype.piFinset_subset _ _ fun _ =>
      Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast hmn : (m : ℤ) ≤ n))
        (by exact_mod_cast hmn)
  · intro k
    refine ⟨(∑ j, |k j|).toNat, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩⟩ <;>
    · have h₁ : |k i| ≤ ∑ j, |k j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (k j)) (Finset.mem_univ i)
      have h₃ := abs_le.1 (h₁.trans (Int.self_le_toNat _))
      first | exact h₃.1 | exact h₃.2

/-- Evaluation of a tested path at the moving test `φ h`, read through fixed modes. -/
@[expose] noncomputable def fourierTestedEval (φ : H → testFunctions) (t : ℝ≥0) (e : Y)
    (p : H × TestedWienerPath Y) : ℝ :=
  limsup (fun n => fourierPartialEval (testCosCoeff (φ p.1)) (testSinCoeff (φ p.1))
    (fourierBox n) t e p.2) atTop

/-- Minimal prerequisite: measurability of every Fourier coefficient of the moving test. -/
theorem measurable_fourierTestedEval [MeasurableSpace H] {φ : H → testFunctions}
    (hcos : ∀ k, Measurable fun h => testCosCoeff (φ h) k)
    (hsin : ∀ k, Measurable fun h => testSinCoeff (φ h) k) (t : ℝ≥0) (e : Y) :
    Measurable (fourierTestedEval φ t e) := by
  unfold fourierTestedEval
  exact Measurable.limsup fun n => measurable_fourierPartialEval
    (a := fun h => testCosCoeff (φ h)) (b := fun h => testSinCoeff (φ h))
    hcos hsin (fourierBox n) t e

theorem fourierTestedEval_eq {φ : H → testFunctions} {t : ℝ≥0} {e : Y} {h : H}
    {x : TestedWienerPath Y} {u : TestDual Y} (hu : IsDistribution u)
    (hx : ∀ ψ : testFunctions, x (t, ψ, e) = inner ℝ (u ψ) e) :
    fourierTestedEval φ t e (h, x) = x (t, φ h, e) :=
  ((tendsto_fourierPartialEval hu hx (φ h)).comp tendsto_fourierBox).limsup_eq

/-- Sufficient condition for the coefficient hypotheses: joint measurability of the test. -/
theorem measurable_testCosCoeff_of_measurable [MeasurableSpace H] {φ : H → testFunctions}
    (hφ : Measurable fun p : H × Torus2 => (φ p.1 : Torus2 → ℝ) p.2) (k : Fin 2 → ℤ) :
    Measurable fun h => testCosCoeff (φ h) k := by
  have hf : StronglyMeasurable fun p : H × Torus2 =>
      (trigCos k : Torus2 → ℝ) p.2 * (φ p.1 : Torus2 → ℝ) p.2 :=
    (((continuous_testFunction (trigCos k)).measurable.comp measurable_snd).mul
      hφ).stronglyMeasurable
  show Measurable fun h => ∫ x, (trigCos k : Torus2 → ℝ) x * (φ h : Torus2 → ℝ) x
  exact (hf.integral_prod_right' (ν := (volume : Measure Torus2))).measurable

theorem measurable_testSinCoeff_of_measurable [MeasurableSpace H] {φ : H → testFunctions}
    (hφ : Measurable fun p : H × Torus2 => (φ p.1 : Torus2 → ℝ) p.2) (k : Fin 2 → ℤ) :
    Measurable fun h => testSinCoeff (φ h) k := by
  have hf : StronglyMeasurable fun p : H × Torus2 =>
      (trigSin k : Torus2 → ℝ) p.2 * (φ p.1 : Torus2 → ℝ) p.2 :=
    (((continuous_testFunction (trigSin k)).measurable.comp measurable_snd).mul
      hφ).stronglyMeasurable
  show Measurable fun h => ∫ x, (trigSin k : Torus2 → ℝ) x * (φ h : Torus2 → ℝ) x
  exact (hf.integral_prod_right' (ν := (volume : Measure Torus2))).measurable

/-! ### Tie to the cylindrical Wiener history -/

section Wiener

variable [FiniteDimensional ℝ Y] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

/-- Sample-path prerequisite: every `W ω t` is a distribution (field `isDistribution`). -/
theorem IsCylindricalWiener.isDistribution_apply (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) (t : ℝ≥0) : IsDistribution (W ω t) := by
  obtain ⟨k, C, hC⟩ := hW.isDistribution ω t
  exact ⟨k, C, hC t le_rfl⟩

theorem IsCylindricalWiener.isDistribution_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    (σ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) : IsDistribution (shiftNoise W σ ω t) := by
  rcases h : σ ω with _ | r
  · have h0 : shiftNoise W σ ω (t : ℝ) = 0 := by
      unfold shiftNoise
      rw [h]
    rw [h0]
    exact ⟨0, 0, fun φ => by simp⟩
  · have hd := (hW.isDistribution_apply ω (r + t)).sub (hW.isDistribution_apply ω r)
    simpa [shiftNoise, h, NNReal.coe_add] using hd

theorem IsCylindricalWiener.fourierTestedEval_testedWienerPath
    (hW : IsCylindricalWiener 𝓕 P W) (φ : H → testFunctions) (t : ℝ≥0) (e : Y)
    (h : H) (ω : Ω) :
    fourierTestedEval φ t e (h, testedWienerPath W ω) = inner ℝ (W ω t (φ h)) e :=
  fourierTestedEval_eq (hW.isDistribution_apply ω t) (fun _ => rfl)

theorem IsCylindricalWiener.fourierTestedEval_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) (σ : Ω → WithTop ℝ≥0) (φ : H → testFunctions)
    (t : ℝ≥0) (e : Y) (h : H) (ω : Ω) :
    fourierTestedEval φ t e (h, testedWienerPath (shiftNoise W σ) ω) =
      inner ℝ (shiftNoise W σ ω t (φ h)) e :=
  fourierTestedEval_eq (hW.isDistribution_shiftNoise σ ω t) (fun _ => rfl)

/-- Fixed-input side: the fresh-law integral is the integral of the actual evaluation. -/
theorem IsCylindricalWiener.lintegral_map_fourierTestedEval [MeasurableSpace H]
    (hW : IsCylindricalWiener 𝓕 P W) {φ : H → testFunctions}
    (hcos : ∀ k, Measurable fun h => testCosCoeff (φ h) k)
    (hsin : ∀ k, Measurable fun h => testSinCoeff (φ h) k) (t : ℝ≥0) (e : Y)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (h : H) :
    ∫⁻ x, F (fourierTestedEval φ t e (h, x)) ∂(P.map (testedWienerPath W)) =
      ∫⁻ ω, F (inner ℝ (W ω t (φ h)) e) ∂P := by
  rw [lintegral_map (f := fun x => F (fourierTestedEval φ t e (h, x)))
    (hF.comp ((measurable_fourierTestedEval hcos hsin t e).comp measurable_prodMk_left))
    hW.measurable_testedWienerPath]
  exact lintegral_congr fun ω => by rw [hW.fourierTestedEval_testedWienerPath]

/-- The stopped Wiener law for a history-dependent moving test. -/
theorem IsCylindricalWiener.map_restrict_ordinaryRestart_movingTest
    [MeasurableSpace H] {Z : Type*} [MeasurableSpace Z]
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    {θ : Ω → H} (hθ : Measurable[hσ.measurableSpace] θ) {φ : H → testFunctions}
    (hcos : ∀ k, Measurable fun h => testCosCoeff (φ h) k)
    (hsin : ∀ k, Measurable fun h => testSinCoeff (φ h) k) (t : ℝ≥0) (e : Y)
    {G : H × ℝ → Z} (hG : Measurable G)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (P.restrict A).map (fun ω => G (θ ω, inner ℝ (shiftNoise W σ ω t (φ (θ ω))) e)) =
      (((P.restrict A).map θ).prod (P.map (testedWienerPath W))).map
        (fun p => G (p.1, fourierTestedEval φ t e p)) := by
  have hfun : (fun ω => G (θ ω, inner ℝ (shiftNoise W σ ω t (φ (θ ω))) e)) =
      fun ω => G (θ ω, fourierTestedEval φ t e (θ ω, testedWienerPath (shiftNoise W σ) ω)) :=
    funext fun ω => by rw [hW.fourierTestedEval_shiftNoise]
  rw [hfun]
  exact hW.map_restrict_ordinaryRestart hσ hfin hθ
    (K := fun p => G (p.1, fourierTestedEval φ t e p))
    (hG.comp (measurable_fst.prodMk (measurable_fourierTestedEval hcos hsin t e))) hA

/-! ### Finite components of `pairKernel` -/

open Classical in
/-- The `(b, a)` matrix entry of a parameter kernel as a test (zero if not smooth),
matching the `dite` in the frozen `pairKernel`. -/
@[expose] noncomputable def pairKernelEntry (K : H → Torus2 → Y →L[ℝ] Y)
    (a b : Fin (Module.finrank ℝ Y)) (h : H) : testFunctions :=
  if hm : (fun y => inner ℝ (stdOrthonormalBasis ℝ Y b)
      (K h y (stdOrthonormalBasis ℝ Y a))) ∈ testFunctions then ⟨_, hm⟩ else 0

theorem pairKernel_eq_sum_pairKernelEntry (u : TestDual Y) (K : H → Torus2 → Y →L[ℝ] Y)
    (h : H) :
    pairKernel u (K h) = ∑ a, ∑ b,
      inner ℝ (u (pairKernelEntry K a b h)) (stdOrthonormalBasis ℝ Y a) •
        stdOrthonormalBasis ℝ Y b := by
  unfold pairKernel pairKernelEntry
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- The measurable replacement of `(h, x) ↦ pairKernel (x at time t) (K h)`. -/
@[expose] noncomputable def fourierPairKernel (K : H → Torus2 → Y →L[ℝ] Y) (t : ℝ≥0)
    (p : H × TestedWienerPath Y) : Y :=
  ∑ a, ∑ b, fourierTestedEval (pairKernelEntry K a b) t (stdOrthonormalBasis ℝ Y a) p •
    stdOrthonormalBasis ℝ Y b

theorem measurable_fourierPairKernel [MeasurableSpace H] [MeasurableSpace Y] [BorelSpace Y]
    {K : H → Torus2 → Y →L[ℝ] Y}
    (hcos : ∀ a b k, Measurable fun h => testCosCoeff (pairKernelEntry K a b h) k)
    (hsin : ∀ a b k, Measurable fun h => testSinCoeff (pairKernelEntry K a b h) k)
    (t : ℝ≥0) : Measurable (fourierPairKernel K t) := by
  unfold fourierPairKernel
  exact Finset.measurable_sum Finset.univ fun a _ =>
    Finset.measurable_sum Finset.univ fun b _ =>
      (continuous_id.smul (continuous_const (y := stdOrthonormalBasis ℝ Y b))).measurable.comp
        (measurable_fourierTestedEval (hcos a b) (hsin a b) t _)

theorem fourierPairKernel_eq {K : H → Torus2 → Y →L[ℝ] Y} {t : ℝ≥0} {h : H}
    {x : TestedWienerPath Y} {u : TestDual Y} (hu : IsDistribution u)
    (hx : ∀ (ψ : testFunctions) (e : Y), x (t, ψ, e) = inner ℝ (u ψ) e) :
    fourierPairKernel K t (h, x) = pairKernel u (K h) := by
  rw [pairKernel_eq_sum_pairKernelEntry]
  unfold fourierPairKernel
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fourierTestedEval_eq hu (fun ψ => hx ψ _), hx]

theorem IsCylindricalWiener.fourierPairKernel_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    (σ : Ω → WithTop ℝ≥0) (K : H → Torus2 → Y →L[ℝ] Y) (t : ℝ≥0) (h : H) (ω : Ω) :
    fourierPairKernel K t (h, testedWienerPath (shiftNoise W σ) ω) =
      pairKernel (shiftNoise W σ ω t) (K h) :=
  fourierPairKernel_eq (hW.isDistribution_shiftNoise σ ω t) (fun _ _ => rfl)

end Wiener

end YangMillsGlobal

end

/-! # Variable-time evaluation of a tested restart path

For one fixed test `φ` and projection `y`, the evaluation `(r, x) ↦ x (r, φ, y)` at a variable
time `r ≥ 0` is not measurable on all paths.  Dyadic approximation uses only countably many
coordinates `x (k / 2ⁿ, φ, y)`, and gives an all-path measurable extension that agrees with the
evaluation on every path continuous in time. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section SelectedCoordinate

variable {I J H : Type*} [MeasurableSpace H] [MeasurableSpace J]
  [Countable J] [MeasurableSingletonClass J]

/-- Pairing a countable label with a path and evaluating at the labelled index is measurable. -/
theorem measurable_selectedCoordinate_pair (i : J → I) :
    Measurable (fun q : J × (I → ℝ) => q.2 (i q.1)) := by
  intro s hs
  have h : (fun q : J × (I → ℝ) => q.2 (i q.1)) ⁻¹' s =
      ⋃ j : J, ({j} : Set J) ×ˢ ((fun x : I → ℝ => x (i j)) ⁻¹' s) := by
    ext ⟨j, x⟩
    simp
  rw [h]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_singleton j).prod ((measurable_pi_apply (i j)) hs)

/-- Joint measurability of `(b, path) ↦ path (i (c b))` for a measurable countable label `c`. -/
theorem measurable_selectedCoordinate (i : J → I) {c : H → J} (hc : Measurable c) :
    Measurable (fun p : H × (I → ℝ) => p.2 (i (c p.1))) :=
  (measurable_selectedCoordinate_pair i).comp
    ((hc.comp measurable_fst).prodMk measurable_snd)

end SelectedCoordinate

variable {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace H]

/-- The dyadic grid point of level `n` at or above `r`. -/
@[expose] noncomputable def dyadicCeil (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  ((⌈(2 : ℝ≥0) ^ n * r⌉₊ : ℕ) : ℝ≥0) / 2 ^ n

theorem measurable_dyadicCeil (n : ℕ) : Measurable (dyadicCeil n) := by
  have hc : Measurable fun r : ℝ≥0 => ⌈(2 : ℝ≥0) ^ n * r⌉₊ :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0) / 2 ^ n)).comp hc

theorem le_dyadicCeil (n : ℕ) (r : ℝ≥0) : r ≤ dyadicCeil n r := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  unfold dyadicCeil
  rw [le_div_iff₀ h2, mul_comm]
  exact Nat.le_ceil _

theorem dyadicCeil_le (n : ℕ) (r : ℝ≥0) : dyadicCeil n r ≤ r + 1 / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  unfold dyadicCeil
  rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm r]
  exact (Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ≥0) ^ n * r from zero_le)).le

theorem tendsto_dyadicCeil (r : ℝ≥0) : Tendsto (fun n => dyadicCeil n r) atTop (𝓝 r) := by
  have hg : Tendsto (fun n : ℕ => r + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 r) := by
    have h : Tendsto (fun n : ℕ => (1 / (2 : ℝ≥0) ^ n)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2⁻¹ : ℝ≥0) from zero_le)
          (by norm_num : (2⁻¹ : ℝ≥0) < 1)
    simpa using (tendsto_const_nhds (x := r)).add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun n => le_dyadicCeil n r) (fun n => dyadicCeil_le n r)

/-- The level-`n` evaluation at the dyadic time above `r`; measurable on all paths. -/
@[expose] noncomputable def dyadicTimeEval (φ : testFunctions) (y : Y) (n : ℕ)
    (p : ℝ≥0 × TestedWienerPath Y) : ℝ :=
  p.2 (dyadicCeil n p.1, φ, y)

theorem measurable_dyadicTimeEval (φ : testFunctions) (y : Y) (n : ℕ) :
    Measurable (dyadicTimeEval φ y n) := by
  exact measurable_selectedCoordinate
    (i := fun k : ℕ => (((k : ℝ≥0) / 2 ^ n, φ, y) : ℝ≥0 × testFunctions × Y)) (c := fun r =>
      ⌈(2 : ℝ≥0) ^ n * r⌉₊) (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))

/-- The all-path measurable extension of `(r, x) ↦ x (r, φ, y)`. -/
@[expose] noncomputable def timeEval (φ : testFunctions) (y : Y) :
    ℝ≥0 × TestedWienerPath Y → ℝ :=
  restartLimitKernel (H := ℝ≥0) (dyadicTimeEval φ y)

theorem measurable_timeEval (φ : testFunctions) (y : Y) : Measurable (timeEval φ y) :=
  measurable_restartLimitKernel (measurable_dyadicTimeEval φ y)

/-- On a path continuous in time at the query coordinate, `timeEval` is the evaluation. -/
theorem timeEval_eq_of_continuous (φ : testFunctions) (y : Y) (r : ℝ≥0)
    (x : TestedWienerPath Y) (hx : Continuous fun s : ℝ≥0 => x (s, φ, y)) :
    timeEval φ y (r, x) = x (r, φ, y) :=
  restartLimitKernel_eq_of_tendsto
    ((hx.tendsto r).comp (tendsto_dyadicCeil r))

/-- Variable-time evaluation at a measurable time `d` of the incoming data, paired with a fixed
background; this is the form used for a measured incoming duration. -/
theorem measurable_timeEval_comp {d : H → ℝ≥0} (hd : Measurable d)
    (φ : testFunctions) (y : Y) :
    Measurable fun z : H × TestedWienerPath Y => timeEval φ y (d z.1, z.2) :=
  (measurable_timeEval φ y).comp ((hd.comp measurable_fst).prodMk measurable_snd)

theorem timeEval_at_input_eq_of_continuous {d : H → ℝ≥0} (φ : testFunctions) (y : Y)
    (h : H) (x : TestedWienerPath Y) (hx : Continuous fun s : ℝ≥0 => x (s, φ, y)) :
    timeEval φ y (d h, x) = x (d h, φ, y) :=
  timeEval_eq_of_continuous φ y _ x hx

end YangMillsGlobal

end

/-! # Restart evaluation at a moving time and a moving test

Internal support for L13650–13668. The tested restart path is read at an incoming-data-dependent
time `d h` and test `φ h`. Each Fourier mode is read at the variable time through `timeEval`
(dyadic times only), so the kernel reads only the fixed countable coordinates
`(j / 2ⁿ, cos k or sin k, e)`. It is jointly measurable, and on paths continuous in time whose
time-`d h` slice is a distribution it is the actual evaluation. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- `∑_{k∈s} (2π)⁻² (a_k x(r, cos k, e) + b_k x(r, sin k, e))`, each mode read at the variable
time `r` through `timeEval`. -/
@[expose] noncomputable def fourierTimePartialEval (a b : (Fin 2 → ℤ) → ℝ)
    (s : Finset (Fin 2 → ℤ)) (r : ℝ≥0) (e : Y) (x : TestedWienerPath Y) : ℝ :=
  ∑ k ∈ s, (2 * Real.pi)⁻¹ ^ 2 *
    (a k * timeEval (trigCos k) e (r, x) + b k * timeEval (trigSin k) e (r, x))

theorem measurable_fourierTimePartialEval [MeasurableSpace H] {a b : H → (Fin 2 → ℤ) → ℝ}
    (ha : ∀ k, Measurable fun h => a h k) (hb : ∀ k, Measurable fun h => b h k)
    {d : H → ℝ≥0} (hd : Measurable d) (s : Finset (Fin 2 → ℤ)) (e : Y) :
    Measurable fun p : H × TestedWienerPath Y =>
      fourierTimePartialEval (a p.1) (b p.1) s (d p.1) e p.2 := by
  unfold fourierTimePartialEval
  refine Finset.measurable_sum s fun k _ => ?_
  exact measurable_const.mul
    ((((ha k).comp measurable_fst).mul (measurable_timeEval_comp hd (trigCos k) e)).add
      (((hb k).comp measurable_fst).mul (measurable_timeEval_comp hd (trigSin k) e)))

/-- On a path continuous in time, the variable-time sum is the fixed-time Fourier sum. -/
theorem fourierTimePartialEval_eq {a b : (Fin 2 → ℤ) → ℝ} {s : Finset (Fin 2 → ℤ)}
    {r : ℝ≥0} {e : Y} {x : TestedWienerPath Y}
    (hc : ∀ ψ : testFunctions, Continuous fun t : ℝ≥0 => x (t, ψ, e)) :
    fourierTimePartialEval a b s r e x = fourierPartialEval a b s r e x := by
  unfold fourierTimePartialEval fourierPartialEval
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [timeEval_eq_of_continuous _ e r x (hc _), timeEval_eq_of_continuous _ e r x (hc _)]

/-- Evaluation of a tested path at the moving time `d h` and moving test `φ h`. -/
@[expose] noncomputable def fourierTimeTestedEval (d : H → ℝ≥0) (φ : H → testFunctions)
    (e : Y) (p : H × TestedWienerPath Y) : ℝ :=
  limsup (fun n => fourierTimePartialEval (testCosCoeff (φ p.1)) (testSinCoeff (φ p.1))
    (fourierBox n) (d p.1) e p.2) atTop

theorem measurable_fourierTimeTestedEval [MeasurableSpace H] {d : H → ℝ≥0}
    (hd : Measurable d) {φ : H → testFunctions}
    (hcos : ∀ k, Measurable fun h => testCosCoeff (φ h) k)
    (hsin : ∀ k, Measurable fun h => testSinCoeff (φ h) k) (e : Y) :
    Measurable (fourierTimeTestedEval d φ e) := by
  unfold fourierTimeTestedEval
  exact Measurable.limsup fun n => measurable_fourierTimePartialEval
    (a := fun h => testCosCoeff (φ h)) (b := fun h => testSinCoeff (φ h))
    hcos hsin hd (fourierBox n) e

theorem fourierTimeTestedEval_eq {d : H → ℝ≥0} {φ : H → testFunctions} {e : Y} {h : H}
    {x : TestedWienerPath Y} {u : TestDual Y} (hu : IsDistribution u)
    (hx : ∀ ψ : testFunctions, x (d h, ψ, e) = inner ℝ (u ψ) e)
    (hc : ∀ ψ : testFunctions, Continuous fun t : ℝ≥0 => x (t, ψ, e)) :
    fourierTimeTestedEval d φ e (h, x) = x (d h, φ h, e) := by
  have he : (fun n => fourierTimePartialEval (testCosCoeff (φ h)) (testSinCoeff (φ h))
      (fourierBox n) (d h) e x) = fun n => fourierPartialEval (testCosCoeff (φ h))
      (testSinCoeff (φ h)) (fourierBox n) (d h) e x :=
    funext fun _ => fourierTimePartialEval_eq hc
  show limsup (fun n => fourierTimePartialEval (testCosCoeff (φ h)) (testSinCoeff (φ h))
      (fourierBox n) (d h) e x) atTop = x (d h, φ h, e)
  rw [he]
  exact ((tendsto_fourierPartialEval hu hx (φ h)).comp tendsto_fourierBox).limsup_eq

section Wiener

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y}

/-- Every coordinate of the restarted tested path is continuous in time (field `continuous`). -/
theorem IsCylindricalWiener.continuous_testedWienerPath_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (ψ : testFunctions)
    (e : Y) : Continuous fun t : ℝ≥0 => testedWienerPath (shiftNoise W σ) ω (t, ψ, e) := by
  rcases h : σ ω with _ | r
  · have h0 : ∀ t : ℝ, shiftNoise W σ ω t = 0 := fun t => by
      unfold shiftNoise
      rw [h]
    refine (continuous_const (y := (0 : ℝ))).congr fun t => ?_
    simp [testedWienerPath, h0]
  · have hc : Continuous fun t : ℝ≥0 =>
        inner ℝ (W ω ((r + t : ℝ≥0) : ℝ) ψ - W ω (r : ℝ) ψ) e :=
      (((hW.continuous ω ψ).comp
        (continuous_const.add continuous_id : Continuous (fun t : ℝ≥0 => r + t))).sub
          continuous_const).inner
        continuous_const
    refine hc.congr fun t => ?_
    simp [testedWienerPath, shiftNoise, h, NNReal.coe_add]

/-- The product-law kernel also reads the same coordinate on the fresh Wiener path. -/
theorem IsCylindricalWiener.fourierTimeTestedEval_testedWienerPath
    (hW : IsCylindricalWiener 𝓕 P W) (d : H → ℝ≥0) (φ : H → testFunctions)
    (e : Y) (h : H) (ω : Ω) :
    fourierTimeTestedEval d φ e (h, testedWienerPath W ω) = inner ℝ (W ω (d h) (φ h)) e :=
  fourierTimeTestedEval_eq (hW.isDistribution_apply ω (d h)) (fun _ => rfl)
    (fun ψ => (hW.continuous ω ψ).inner continuous_const)

theorem IsCylindricalWiener.fourierTimeTestedEval_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) (σ : Ω → WithTop ℝ≥0) (d : H → ℝ≥0)
    (φ : H → testFunctions) (e : Y) (h : H) (ω : Ω) :
    fourierTimeTestedEval d φ e (h, testedWienerPath (shiftNoise W σ) ω) =
      inner ℝ (shiftNoise W σ ω (d h) (φ h)) e :=
  fourierTimeTestedEval_eq (hW.isDistribution_shiftNoise σ ω (d h)) (fun _ => rfl)
    (fun ψ => hW.continuous_testedWienerPath_shiftNoise σ ω ψ e)

/-- Internal (not a source result): the stopped Wiener law for an evaluation of the restart
at a history-dependent time `d (θ ω)` and history-dependent test `φ (θ ω)`. -/
theorem IsCylindricalWiener.map_restrict_ordinaryRestart_movingTimeTest
    [MeasurableSpace H] {Z : Type*} [MeasurableSpace Z]
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    {θ : Ω → H} (hθ : Measurable[hσ.measurableSpace] θ)
    {d : H → ℝ≥0} (hd : Measurable d) {φ : H → testFunctions}
    (hcos : ∀ k, Measurable fun h => testCosCoeff (φ h) k)
    (hsin : ∀ k, Measurable fun h => testSinCoeff (φ h) k) (e : Y)
    {G : H × ℝ → Z} (hG : Measurable G)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (P.restrict A).map
        (fun ω => G (θ ω, inner ℝ (shiftNoise W σ ω (d (θ ω)) (φ (θ ω))) e)) =
      (((P.restrict A).map θ).prod (P.map (testedWienerPath W))).map
        (fun p => G (p.1, fourierTimeTestedEval d φ e p)) := by
  have hfun : (fun ω => G (θ ω, inner ℝ (shiftNoise W σ ω (d (θ ω)) (φ (θ ω))) e)) =
      fun ω => G (θ ω,
        fourierTimeTestedEval d φ e (θ ω, testedWienerPath (shiftNoise W σ) ω)) :=
    funext fun ω => by rw [hW.fourierTimeTestedEval_shiftNoise]
  rw [hfun]
  exact hW.map_restrict_ordinaryRestart hσ hfin hθ
    (K := fun p => G (p.1, fourierTimeTestedEval d φ e p))
    (hG.comp (measurable_fst.prodMk (measurable_fourierTimeTestedEval hd hcos hsin e))) hA

end Wiener

end YangMillsGlobal

end
