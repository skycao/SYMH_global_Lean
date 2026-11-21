module

public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-!
# Distributions and the Fourier heat flow on the two-torus

Internal proof support for the rough gauge actions (issue #99, source L1066–1075,
L15678–15682).

* `integralTestDual f hf`: the element of the frozen `TestDual E` given by Bochner
  integration against an integrable `f`, with `IsRepresentedBy` and the order-zero
  `IsDistribution` bound `‖u φ‖ ≤ (∫ ‖f‖) · cNorm 0 φ`.
* Uniqueness of continuous representatives (`IsRepresentedBy.eq_of_continuous`), via a
  smooth bump on the torus.
* The heat bound `‖heatFlow t u x‖ ≤ ‖f‖` and `negHolderNorm α u ≤ ‖f‖_∞` for `α < 0`,
  plus convergence in `negHolderNorm` under uniform convergence of representatives.
* Polynomial Fourier growth for finite-order distributions, summability of the heat
  series, and the triangle inequality for the negative norm.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Test functions as continuous functions -/

theorem continuous_testFunction (φ : testFunctions) : Continuous (φ : Torus2 → ℝ) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
  exact continuous_of_continuous_comp_torusProj hφ.continuous

/-- Pointwise values of a test function are bounded by its frozen `C⁰` norm. -/
theorem norm_testFunction_le_cNorm_zero (φ : testFunctions) (x : Torus2) :
    ‖(φ : Torus2 → ℝ) x‖ ≤ cNorm 0 φ := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hbdd : BddAbove (range fun z : Fin 2 → ℝ => ‖(φ : Torus2 → ℝ) (torusProj z)‖) := by
    refine (isCompact_range (continuous_testFunction φ).norm).bddAbove.mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨torusProj z, rfl⟩
  simp only [cNorm, zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero,
    Function.comp_apply]
  exact le_ciSup hbdd y

omit [NormedSpace ℝ E] in
theorem integrable_of_continuous_torus {f : Torus2 → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_testFunction_smul (φ : testFunctions) {f : Torus2 → E} (hf : Integrable f) :
    Integrable (fun x => (φ : Torus2 → ℝ) x • f x) :=
  (hf.norm.const_mul (cNorm 0 φ)).mono'
    ((continuous_testFunction φ).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_testFunction_le_cNorm_zero φ x) (norm_nonneg _))

/-! ### The functional of integration against a function -/

/-- Integration against an integrable function, as an element of the frozen `TestDual E`. -/
@[expose] noncomputable def integralTestDual (f : Torus2 → E) (hf : Integrable f) :
    TestDual E where
  toFun φ := ∫ x, (φ : Torus2 → ℝ) x • f x
  map_add' φ ψ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_smul]
    exact integral_add (integrable_testFunction_smul φ hf) (integrable_testFunction_smul ψ hf)
  map_smul' c φ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact integral_smul c _

theorem integralTestDual_apply (f : Torus2 → E) (hf : Integrable f) (φ : testFunctions) :
    integralTestDual f hf φ = ∫ x, (φ : Torus2 → ℝ) x • f x := rfl

theorem isRepresentedBy_integralTestDual (f : Torus2 → E) (hf : Integrable f) :
    IsRepresentedBy (integralTestDual f hf) f := fun _ => rfl

/-- A function represents at most one test functional. -/
theorem IsRepresentedBy.testDual_eq {u v : TestDual E} {f : Torus2 → E}
    (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v f) : u = v :=
  LinearMap.ext fun φ => (hu φ).trans (hv φ).symm

theorem IsRepresentedBy.sub {u v : TestDual E} {f g : Torus2 → E}
    (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v g) (hf : Integrable f)
    (hg : Integrable g) : IsRepresentedBy (u - v) (f - g) := fun φ => by
  rw [LinearMap.sub_apply, hu φ, hv φ,
    ← integral_sub (integrable_testFunction_smul φ hf) (integrable_testFunction_smul φ hg)]
  simp only [Pi.sub_apply, smul_sub]

/-- Order-zero bound for a represented functional. -/
theorem IsRepresentedBy.norm_apply_le {u : TestDual E} {f : Torus2 → E}
    (hu : IsRepresentedBy u f) (hf : Integrable f) (φ : testFunctions) :
    ‖u φ‖ ≤ (∫ x, ‖f x‖) * cNorm 0 φ := by
  rw [hu φ]
  calc
    ‖∫ x, (φ : Torus2 → ℝ) x • f x‖ ≤ ∫ x, ‖(φ : Torus2 → ℝ) x • f x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, cNorm 0 φ * ‖f x‖ :=
      integral_mono (integrable_testFunction_smul φ hf).norm (hf.norm.const_mul _) fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_testFunction_le_cNorm_zero φ x) (norm_nonneg _)
    _ = (∫ x, ‖f x‖) * cNorm 0 φ := by rw [integral_const_mul, mul_comm]

/-- A functional represented by an integrable function is a distribution of order zero. -/
theorem IsRepresentedBy.isDistribution {u : TestDual E} {f : Torus2 → E}
    (hu : IsRepresentedBy u f) (hf : Integrable f) : IsDistribution u :=
  ⟨0, ∫ x, ‖f x‖, hu.norm_apply_le hf⟩

theorem isDistribution_integralTestDual (f : Torus2 → E) (hf : Integrable f) :
    IsDistribution (integralTestDual f hf) :=
  (isRepresentedBy_integralTestDual f hf).isDistribution hf

/-! ### A smooth bump on the torus -/

/-- `Σᵢ (1 - cos(xᵢ - x₀ᵢ))`, a smooth proxy for the squared distance to `x₀`. -/
private noncomputable def angleDist (x₀ x : Torus2) : ℝ :=
  ∑ i : Fin 2, (1 - Real.Angle.cos (x i - x₀ i))

private theorem angleDist_torusProj (y₀ y : Fin 2 → ℝ) :
    angleDist (torusProj y₀) (torusProj y) =
      (1 - Real.cos (y 0 - y₀ 0)) + (1 - Real.cos (y 1 - y₀ 1)) := by
  unfold angleDist
  rw [Fin.sum_univ_two]
  simp only [torusProj]
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  change (1 - Real.Angle.cos ((y 0 - y₀ 0 : ℝ) : Real.Angle)) +
      (1 - Real.Angle.cos ((y 1 - y₀ 1 : ℝ) : Real.Angle)) = _
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe]

private theorem angleDist_torusProj_self (y₀ : Fin 2 → ℝ) :
    angleDist (torusProj y₀) (torusProj y₀) = 0 := by
  rw [angleDist_torusProj]
  simp

private theorem continuous_angleDist (y₀ : Fin 2 → ℝ) :
    Continuous (angleDist (torusProj y₀)) := by
  apply continuous_of_continuous_comp_torusProj
  have h : angleDist (torusProj y₀) ∘ torusProj =
      fun y => (1 - Real.cos (y 0 - y₀ 0)) + (1 - Real.cos (y 1 - y₀ 1)) := by
    funext y
    exact angleDist_torusProj y₀ y
  rw [h]
  fun_prop

private theorem angleDist_nonneg (y₀ : Fin 2 → ℝ) (x : Torus2) :
    0 ≤ angleDist (torusProj y₀) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [angleDist_torusProj]
  have h0 := Real.cos_le_one (y 0 - y₀ 0)
  have h1 := Real.cos_le_one (y 1 - y₀ 1)
  linarith

private theorem eq_of_angleDist_eq_zero (y₀ : Fin 2 → ℝ) {x : Torus2}
    (hx : angleDist (torusProj y₀) x = 0) : x = torusProj y₀ := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [angleDist_torusProj] at hx
  have h0 := Real.cos_le_one (y 0 - y₀ 0)
  have h1 := Real.cos_le_one (y 1 - y₀ 1)
  have hc : ∀ i : Fin 2, Real.cos (y i - y₀ i) = 1 :=
    Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  funext i
  obtain ⟨n, hn⟩ := Real.cos_eq_one_iff _ |>.1 (hc i)
  change ((y i : ℝ) : Real.Angle) = ((y₀ i : ℝ) : Real.Angle)
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨n, by rw [← hn]; ring⟩

/-- Every open neighbourhood of a point of the torus carries a nonnegative test function that
is positive at the point and vanishes off the neighbourhood. -/
theorem exists_testFunction_bump {U : Set Torus2} (hU : IsOpen U) {x₀ : Torus2}
    (hx₀ : x₀ ∈ U) :
    ∃ φ : testFunctions, (∀ x, 0 ≤ (φ : Torus2 → ℝ) x) ∧ 0 < (φ : Torus2 → ℝ) x₀ ∧
      ∀ x, (φ : Torus2 → ℝ) x ≠ 0 → x ∈ U := by
  obtain ⟨y₀, rfl⟩ := torusProj_surjective x₀
  obtain ⟨m, hm, hmU⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x, angleDist (torusProj y₀) x < m → x ∈ U := by
    by_cases hK : (Uᶜ).Nonempty
    · obtain ⟨xm, hxm, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hK
        (continuous_angleDist y₀).continuousOn
      have hmin' : ∀ x ∈ Uᶜ, angleDist (torusProj y₀) xm ≤ angleDist (torusProj y₀) x := hmin
      refine ⟨angleDist (torusProj y₀) xm,
        lt_of_le_of_ne (angleDist_nonneg y₀ xm) fun h => hxm ?_, fun x hx => ?_⟩
      · rw [eq_of_angleDist_eq_zero y₀ h.symm]
        exact hx₀
      · by_contra hxU
        exact absurd (hmin' x hxU) (not_le.2 hx)
    · refine ⟨1, one_pos, fun x _ => ?_⟩
      by_contra hxU
      exact hK ⟨x, hxU⟩
  let ψ : Torus2 → ℝ := fun x => Real.smoothTransition (m - angleDist (torusProj y₀) x)
  have hψ : ψ ∈ testFunctions := by
    have hlift : ψ ∘ torusProj = fun y => Real.smoothTransition
        (m - ((1 - Real.cos (y 0 - y₀ 0)) + (1 - Real.cos (y 1 - y₀ 1)))) := by
      funext y
      simp only [ψ, Function.comp_apply, angleDist_torusProj]
    change ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ torusProj)
    rw [hlift]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨⟨ψ, hψ⟩, fun x => ?_, ?_, fun x hx => hmU x ?_⟩
  · change 0 ≤ Real.smoothTransition _
    exact Real.smoothTransition.nonneg _
  · change 0 < Real.smoothTransition (m - angleDist (torusProj y₀) (torusProj y₀))
    rw [angleDist_torusProj_self, sub_zero]
    exact Real.smoothTransition.pos_of_pos hm
  · by_contra hge
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_lt.1 hge)))

/-! ### Uniqueness of continuous representatives -/

/-- A continuous function annihilating every test function vanishes. -/
theorem eq_zero_of_forall_integral_testFunction_smul_eq_zero [CompleteSpace E]
    {h : Torus2 → E} (hh : Continuous h)
    (h0 : ∀ φ : testFunctions, ∫ x, (φ : Torus2 → ℝ) x • h x = 0) : h = 0 := by
  funext x₀
  rw [Pi.zero_apply]
  by_contra hne
  have hvpos : 0 < ‖h x₀‖ := norm_pos_iff.2 hne
  obtain ⟨φ, hφ0, hφx₀, hφU⟩ := exists_testFunction_bump
    (isOpen_lt (hh.sub continuous_const).norm continuous_const :
      IsOpen {x | ‖h x - h x₀‖ < ‖h x₀‖ / 2})
    (show ‖h x₀ - h x₀‖ < ‖h x₀‖ / 2 by rw [sub_self, norm_zero]; exact half_pos hvpos)
  have hφc := continuous_testFunction φ
  have hIφ : 0 < ∫ x, (φ : Torus2 → ℝ) x :=
    hφc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun x => hφ0 x) hφx₀.ne'
  have hint1 : Integrable fun x => (φ : Torus2 → ℝ) x • h x₀ :=
    integrable_of_continuous_torus (hφc.smul continuous_const)
  have hint2 : Integrable fun x => (φ : Torus2 → ℝ) x • (h x - h x₀) :=
    integrable_of_continuous_torus (hφc.smul (hh.sub continuous_const))
  have hsum : (∫ x, (φ : Torus2 → ℝ) x • h x₀) +
      ∫ x, (φ : Torus2 → ℝ) x • (h x - h x₀) = 0 := by
    rw [← integral_add hint1 hint2, ← h0 φ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_sub]
    abel
  rw [integral_smul_const] at hsum
  have hbound : ‖∫ x, (φ : Torus2 → ℝ) x • (h x - h x₀)‖ ≤
      (∫ x, (φ : Torus2 → ℝ) x) * (‖h x₀‖ / 2) := by
    calc
      _ ≤ ∫ x, ‖(φ : Torus2 → ℝ) x • (h x - h x₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (φ : Torus2 → ℝ) x * (‖h x₀‖ / 2) :=
        integral_mono hint2.norm ((integrable_of_continuous_torus hφc).mul_const _) fun x => by
          rw [norm_smul, Real.norm_of_nonneg (hφ0 x)]
          by_cases hx : (φ : Torus2 → ℝ) x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left
              (show ‖h x - h x₀‖ < ‖h x₀‖ / 2 from hφU x hx).le (hφ0 x)
      _ = _ := integral_mul_const _ _
  have hnorm : ‖(∫ x, (φ : Torus2 → ℝ) x) • h x₀‖ = (∫ x, (φ : Torus2 → ℝ) x) * ‖h x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hIφ.le]
  have heq : (∫ x, (φ : Torus2 → ℝ) x) • h x₀ =
      -∫ x, (φ : Torus2 → ℝ) x • (h x - h x₀) :=
    eq_neg_of_add_eq_zero_left hsum
  rw [heq, norm_neg] at hnorm
  linarith [mul_pos hIφ hvpos]

/-- Continuous representatives of a test functional are unique. -/
theorem IsRepresentedBy.eq_of_continuous [CompleteSpace E] {u : TestDual E}
    {f g : Torus2 → E} (hf : IsRepresentedBy u f) (hg : IsRepresentedBy u g)
    (hfc : Continuous f) (hgc : Continuous g) : f = g := by
  have h := eq_zero_of_forall_integral_testFunction_smul_eq_zero (hfc.sub hgc) fun φ => by
    have hif := integrable_testFunction_smul φ (integrable_of_continuous_torus hfc)
    have hig := integrable_testFunction_smul φ (integrable_of_continuous_torus hgc)
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hif hig, ← hf φ, ← hg φ, sub_self]
  exact sub_eq_zero.1 h

/-! ### Heat flow of a represented distribution -/

/-- The frozen heat flow of a functional represented by a continuous function is bounded by
the sup norm of the function. -/
theorem IsRepresentedBy.norm_heatFlow_le [CompleteSpace E] {t : ℝ} (ht : 0 < t)
    (f : C(Torus2, E)) {u : TestDual E} (hu : IsRepresentedBy u f) (x : Torus2) :
    ‖heatFlow t u x‖ ≤ ‖f‖ := by
  rw [← flatHeatEvolution_eq_heatFlow ht f hu x]
  calc
    ‖flatHeatEvolution (Real.toNNReal t) f x‖ ≤ ‖flatHeatEvolution (Real.toNNReal t) f‖ :=
      (flatHeatEvolution (Real.toNNReal t) f).norm_coe_le_norm x
    _ ≤ ‖flatHeatEvolution (E := E) (Real.toNNReal t)‖ * ‖f‖ :=
      (flatHeatEvolution (Real.toNNReal t)).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one _) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- Uniform negative-regularity bound: `‖u‖_{𝒞^α} ≤ ‖f‖_∞` for `α < 0`. -/
theorem IsRepresentedBy.negHolderNorm_le [CompleteSpace E] {α : ℝ} (hα : α < 0)
    (f : C(Torus2, E)) {u : TestDual E} (hu : IsRepresentedBy u f) :
    negHolderNorm α u ≤ ENNReal.ofReal ‖f‖ := by
  have hdist : IsDistribution u := hu.isDistribution (integrable_of_continuous_torus f.continuous)
  rw [negHolderNorm, ite_eq_left ⟨hα, hdist⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have h1 : t ^ (-α / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
  calc
    ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ ≤ 1 * ENNReal.ofReal ‖f‖ :=
      mul_le_mul' (ENNReal.ofReal_le_one.2 h1) (by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hu.norm_heatFlow_le ht.1 f x))
    _ = ENNReal.ofReal ‖f‖ := one_mul _

theorem negHolderNorm_sub_le_of_isRepresentedBy [CompleteSpace E] {α : ℝ} (hα : α < 0)
    (f g : C(Torus2, E)) {u v : TestDual E} (hu : IsRepresentedBy u f)
    (hv : IsRepresentedBy v g) :
    negHolderNorm α (u - v) ≤ ENNReal.ofReal ‖f - g‖ := by
  have h := hu.sub hv (integrable_of_continuous_torus f.continuous)
    (integrable_of_continuous_torus g.continuous)
  rw [← ContinuousMap.coe_sub] at h
  exact h.negHolderNorm_le hα (f - g)

/-- Uniform convergence of continuous representatives gives convergence in every
negative Hölder norm. -/
theorem tendsto_negHolderNorm_sub_of_isRepresentedBy [CompleteSpace E] {α : ℝ} (hα : α < 0)
    {ι : Type*} {l : Filter ι} {F : ι → C(Torus2, E)} {f : C(Torus2, E)}
    (hF : Tendsto F l (𝓝 f)) {U : ι → TestDual E} {u : TestDual E}
    (hU : ∀ i, IsRepresentedBy (U i) (F i)) (hu : IsRepresentedBy u f) :
    Tendsto (fun i => negHolderNorm α (U i - u)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ENNReal.ofReal ‖F i - f‖) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hF)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun i => negHolderNorm_sub_le_of_isRepresentedBy hα (F i) f (hU i) hu

/-! ### Fourier growth and the negative norm -/

/-- Iterated derivatives of `cos` and `sin` are bounded by one. -/
private theorem abs_iteratedDeriv_cos_sin_le_one (n : ℕ) :
    ∀ x : ℝ, |iteratedDeriv n Real.cos x| ≤ 1 ∧ |iteratedDeriv n Real.sin x| ≤ 1 := by
  induction n with
  | zero =>
    intro x
    simp only [iteratedDeriv_zero]
    exact ⟨Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  | succ n ih =>
    intro x
    have hc : deriv Real.cos = -Real.sin := funext fun y => by simp
    have hs : deriv Real.sin = Real.cos := funext fun y => by simp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hc, hs, iteratedDeriv_neg, abs_neg]
    exact ⟨(ih x).2, (ih x).1⟩

/-- The linear form `y ↦ k₀ y₀ + k₁ y₁` on the covering space. -/
private noncomputable def freqCLM (k : Fin 2 → ℤ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (k 0 : ℝ) • ContinuousLinearMap.proj 0 + (k 1 : ℝ) • ContinuousLinearMap.proj 1

private theorem freqCLM_apply (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    freqCLM k y = (k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1 := by
  simp [freqCLM]

private theorem norm_freqCLM_le (k : Fin 2 → ℤ) :
    ‖freqCLM k‖ ≤ |(k 0 : ℝ)| + |(k 1 : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [freqCLM_apply, Real.norm_eq_abs]
  have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
  have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
  calc |(k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1|
      ≤ |(k 0 : ℝ) * y 0| + |(k 1 : ℝ) * y 1| := abs_add_le _ _
    _ = |(k 0 : ℝ)| * |y 0| + |(k 1 : ℝ)| * |y 1| := by rw [abs_mul, abs_mul]
    _ ≤ |(k 0 : ℝ)| * ‖y‖ + |(k 1 : ℝ)| * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = (|(k 0 : ℝ)| + |(k 1 : ℝ)|) * ‖y‖ := by ring

private theorem trigCos_comp_torusProj (k : Fin 2 → ℤ) :
    (trigCos k : Torus2 → ℝ) ∘ torusProj = Real.cos ∘ freqCLM k := by
  funext y
  change Real.Angle.cos (freqAngle k (torusProj y)) = Real.cos (freqCLM k y)
  rw [freqCLM_apply]
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change Real.Angle.cos ((k 0 • y 0 + k 1 • y 1 : ℝ) : Real.Angle) = _
  rw [Real.Angle.cos_coe]
  simp [zsmul_eq_mul]

private theorem trigSin_comp_torusProj (k : Fin 2 → ℤ) :
    (trigSin k : Torus2 → ℝ) ∘ torusProj = Real.sin ∘ freqCLM k := by
  funext y
  change Real.Angle.sin (freqAngle k (torusProj y)) = Real.sin (freqCLM k y)
  rw [freqCLM_apply]
  simp only [freqAngle, torusProj]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  change Real.Angle.sin ((k 0 • y 0 + k 1 • y 1 : ℝ) : Real.Angle) = _
  rw [Real.Angle.sin_coe]
  simp [zsmul_eq_mul]

/-- Derivative bound for the lifted cosine mode. -/
theorem norm_iteratedFDeriv_trigCos_comp_le (k : Fin 2 → ℤ) (j : ℕ) (y : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j ((trigCos k : Torus2 → ℝ) ∘ torusProj) y‖ ≤
      (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j := by
  rw [trigCos_comp_torusProj]
  calc ‖iteratedFDeriv ℝ j (Real.cos ∘ freqCLM k) y‖
      ≤ ‖iteratedFDeriv ℝ j Real.cos (freqCLM k y)‖ * ‖freqCLM k‖ ^ j :=
        by
          rw [(freqCLM k).iteratedFDeriv_comp_right Real.contDiff_cos y le_top]
          simpa using (iteratedFDeriv ℝ j Real.cos (freqCLM k y)).norm_compContinuousLinearMap_le
            (fun _ : Fin j => freqCLM k)
    _ ≤ 1 * (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j :=
        mul_le_mul
          (by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact (abs_iteratedDeriv_cos_sin_le_one j _).1)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_freqCLM_le k) j) (by positivity) zero_le_one
    _ = (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j := one_mul _

/-- Derivative bound for the lifted sine mode. -/
theorem norm_iteratedFDeriv_trigSin_comp_le (k : Fin 2 → ℤ) (j : ℕ) (y : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j ((trigSin k : Torus2 → ℝ) ∘ torusProj) y‖ ≤
      (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j := by
  rw [trigSin_comp_torusProj]
  calc ‖iteratedFDeriv ℝ j (Real.sin ∘ freqCLM k) y‖
      ≤ ‖iteratedFDeriv ℝ j Real.sin (freqCLM k y)‖ * ‖freqCLM k‖ ^ j :=
        by
          rw [(freqCLM k).iteratedFDeriv_comp_right Real.contDiff_sin y le_top]
          simpa using (iteratedFDeriv ℝ j Real.sin (freqCLM k y)).norm_compContinuousLinearMap_le
            (fun _ : Fin j => freqCLM k)
    _ ≤ 1 * (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j :=
        mul_le_mul
          (by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact (abs_iteratedDeriv_cos_sin_le_one j _).2)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_freqCLM_le k) j) (by positivity) zero_le_one
    _ = (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ j := one_mul _

theorem cNorm_nonneg (m : ℕ) (φ : Torus2 → ℝ) : 0 ≤ cNorm m φ :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

private theorem cNorm_le_of_iteratedFDeriv_le (m : ℕ) (φ : Torus2 → ℝ) (A : ℝ) (hA : 1 ≤ A)
    (h : ∀ j y, ‖iteratedFDeriv ℝ j (φ ∘ torusProj) y‖ ≤ (A - 1) ^ j) :
    cNorm m φ ≤ (m + 1) * A ^ m := by
  unfold cNorm
  refine (Finset.sum_le_sum (g := fun _ => A ^ m) fun j hj => ciSup_le fun y => ?_).trans
    (le_of_eq ?_)
  · have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc ‖iteratedFDeriv ℝ j (φ ∘ torusProj) y‖ ≤ (A - 1) ^ j := h j y
      _ ≤ A ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
      _ ≤ A ^ m := pow_le_pow_right₀ hA hjm
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

theorem cNorm_trigCos_le (m : ℕ) (k : Fin 2 → ℤ) :
    cNorm m (trigCos k) ≤ (m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m :=
  cNorm_le_of_iteratedFDeriv_le m _ _
    (by linarith [abs_nonneg (k 0 : ℝ), abs_nonneg (k 1 : ℝ)])
    fun j y => by
      rw [show 1 + |(k 0 : ℝ)| + |(k 1 : ℝ)| - 1 = |(k 0 : ℝ)| + |(k 1 : ℝ)| by ring]
      exact norm_iteratedFDeriv_trigCos_comp_le k j y

theorem cNorm_trigSin_le (m : ℕ) (k : Fin 2 → ℤ) :
    cNorm m (trigSin k) ≤ (m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m :=
  cNorm_le_of_iteratedFDeriv_le m _ _
    (by linarith [abs_nonneg (k 0 : ℝ), abs_nonneg (k 1 : ℝ)])
    fun j y => by
      rw [show 1 + |(k 0 : ℝ)| + |(k 1 : ℝ)| - 1 = |(k 0 : ℝ)| + |(k 1 : ℝ)| by ring]
      exact norm_iteratedFDeriv_trigSin_comp_le k j y

/-- Uniform polynomial bound on the frozen Fourier coefficients of a distribution. -/
theorem IsDistribution.exists_trig_bound {u : TestDual E} (hu : IsDistribution u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ k : Fin 2 → ℤ,
      ‖u (trigCos k)‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m ∧
      ‖u (trigSin k)‖ ≤ C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by
  obtain ⟨m, C, hC⟩ := hu
  refine ⟨max C 0 * (m + 1), by positivity, m, fun k => ⟨?_, ?_⟩⟩
  · calc ‖u (trigCos k)‖ ≤ C * cNorm m (trigCos k) := hC _
      _ ≤ max C 0 * cNorm m (trigCos k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _)
      _ ≤ max C 0 * ((m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :=
          mul_le_mul_of_nonneg_left (cNorm_trigCos_le m k) (le_max_right _ _)
      _ = max C 0 * (m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by ring
  · calc ‖u (trigSin k)‖ ≤ C * cNorm m (trigSin k) := hC _
      _ ≤ max C 0 * cNorm m (trigSin k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _)
      _ ≤ max C 0 * ((m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :=
          mul_le_mul_of_nonneg_left (cNorm_trigSin_le m k) (le_max_right _ _)
      _ = max C 0 * (m + 1) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by ring

/-! ### Absolute summability of the frozen heat-flow series -/

private theorem exp_neg_mul_sq_mul_le (m : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-t * (n : ℝ) ^ 2) * (1 + (n : ℝ)) ^ m ≤
      (1 + (n : ℝ)) ^ m * Real.exp (-t) ^ n := by
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hle : -t * (n : ℝ) ^ 2 ≤ (n : ℝ) * -t := by
    linarith [mul_le_mul_of_nonneg_left hn ht.le]
  calc Real.exp (-t * (n : ℝ) ^ 2) * (1 + (n : ℝ)) ^ m
      ≤ Real.exp ((n : ℝ) * -t) * (1 + (n : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hle) (by positivity)
    _ = (1 + (n : ℝ)) ^ m * Real.exp (-t) ^ n := by rw [Real.exp_nat_mul, mul_comm]

private theorem summable_one_add_pow_mul_geometric (m : ℕ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : ‖r‖ < 1) : Summable fun n : ℕ => (1 + (n : ℝ)) ^ m * r ^ n := by
  apply (summable_nat_add_iff 1).mp
  have hbase₀ : Summable fun n : ℕ => (n : ℝ) ^ m * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one m hr
  have hbase : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m * r ^ (n + 1) :=
    hbase₀.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
      fun _ _ h => Nat.add_right_cancel h)
  have hmajorant : Summable fun n : ℕ => ((2 : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ m * r ^ (n + 1) := by
    simpa only [mul_pow, mul_assoc] using hbase.mul_left ((2 : ℝ) ^ m)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmajorant
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀ _)
  apply pow_le_pow_left₀ (by positivity) _ m
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem summable_one_add_pow_mul_exp_neg (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => (1 + (n : ℝ)) ^ m * Real.exp (-t) ^ n := by
  have hr : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  exact summable_one_add_pow_mul_geometric m (Real.exp_nonneg _) hr

/-- A polynomial times the one-dimensional Gaussian weight is summable over ℤ. -/
theorem summable_exp_neg_mul_sq_mul_one_add_abs_pow (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2) * (1 + |(n : ℝ)|) ^ m := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_one_add_pow_mul_exp_neg m ht)
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact exp_neg_mul_sq_mul_le m ht n
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_one_add_pow_mul_exp_neg m ht)
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, neg_sq, Nat.abs_cast]
    exact exp_neg_mul_sq_mul_le m ht n

/-- A polynomial times the two-torus heat weight is summable over ℤ². -/
theorem summable_torusHeatFourierWeight_mul_pow (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : Fin 2 → ℤ => Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
      (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m := by
  have h1 := summable_exp_neg_mul_sq_mul_one_add_abs_pow m ht
  have hp := h1.mul_of_nonneg h1
    (fun n => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
    (fun n => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
  have hprod : Summable fun k : Fin 2 → ℤ =>
      (Real.exp (-t * (k 0 : ℝ) ^ 2) * (1 + |(k 0 : ℝ)|) ^ m) *
        (Real.exp (-t * (k 1 : ℝ) ^ 2) * (1 + |(k 1 : ℝ)|) ^ m) :=
    (hp.comp_injective (finTwoArrowEquiv ℤ).injective).congr fun k => rfl
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hprod
  have hw : (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m ≤
      (1 + |(k 0 : ℝ)|) ^ m * (1 + |(k 1 : ℝ)|) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [abs_nonneg (k 0 : ℝ), abs_nonneg (k 1 : ℝ)]) m
  have he : Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) =
      Real.exp (-t * (k 0 : ℝ) ^ 2) * Real.exp (-t * (k 1 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m
      ≤ Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          ((1 + |(k 0 : ℝ)|) ^ m * (1 + |(k 1 : ℝ)|) ^ m) :=
        mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    _ = _ := by rw [he]; ring

private theorem angle_abs_cos_le_one (θ : Real.Angle) : |θ.cos| ≤ 1 :=
  Real.Angle.induction_on θ fun x => by rw [Real.Angle.cos_coe]; exact Real.abs_cos_le_one x

private theorem angle_abs_sin_le_one (θ : Real.Angle) : |θ.sin| ≤ 1 :=
  Real.Angle.induction_on θ fun x => by rw [Real.Angle.sin_coe]; exact Real.abs_sin_le_one x

private theorem norm_angleCos_smul_add_angleSin_smul_le (θ : Real.Angle) (a b : E) :
    ‖θ.cos • a + θ.sin • b‖ ≤ ‖a‖ + ‖b‖ :=
  calc ‖θ.cos • a + θ.sin • b‖ ≤ ‖θ.cos • a‖ + ‖θ.sin • b‖ := norm_add_le _ _
    _ = |θ.cos| * ‖a‖ + |θ.sin| * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖a‖ + 1 * ‖b‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (angle_abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (angle_abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖a‖ + ‖b‖ := by ring

/-- Uniform majorant of the frozen heat-flow series. -/
theorem IsDistribution.summable_heatWeight_mul_norm_add {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) :
    Summable fun k : Fin 2 → ℤ => Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
      (‖u (trigCos k)‖ + ‖u (trigSin k)‖) := by
  obtain ⟨C, _, m, hC⟩ := hu.exists_trig_bound
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_torusHeatFourierWeight_mul_pow m ht).mul_left (2 * C))
  obtain ⟨ha, hb⟩ := hC k
  calc Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (‖u (trigCos k)‖ + ‖u (trigSin k)‖)
      ≤ Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          (C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m + C * (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hb) (Real.exp_pos _).le
    _ = 2 * C * (Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          (1 + |(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ m) := by ring

/-- The `k`-th term of the frozen heat-flow series, without the `(2π)⁻²` prefactor. -/
private noncomputable def heatTerm (t : ℝ) (u : TestDual E) (k : Fin 2 → ℤ) (x : Torus2) : E :=
  Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
    (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
      Real.Angle.sin (freqAngle k x) • u (trigSin k))

private theorem continuous_heatTerm (t : ℝ) (u : TestDual E) (k : Fin 2 → ℤ) :
    Continuous (heatTerm t u k) := by
  have hc : Continuous fun x => Real.Angle.cos (freqAngle k x) :=
    continuous_testFunction (trigCos k)
  have hs : Continuous fun x => Real.Angle.sin (freqAngle k x) :=
    continuous_testFunction (trigSin k)
  exact continuous_const.smul ((hc.smul continuous_const).add (hs.smul continuous_const))

private theorem norm_heatTerm_le (t : ℝ) (u : TestDual E) (k : Fin 2 → ℤ) (x : Torus2) :
    ‖heatTerm t u k x‖ ≤
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (‖u (trigCos k)‖ + ‖u (trigSin k)‖) := by
  rw [heatTerm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_angleCos_smul_add_angleSin_smul_le _ _ _)
    (Real.exp_pos _).le

/-- Absolute summability of the exact frozen heat-flow series at positive time. -/
theorem IsDistribution.summable_norm_heatFlow_term {u : TestDual E} (hu : IsDistribution u)
    {t : ℝ} (ht : 0 < t) (x : Torus2) :
    Summable fun k : Fin 2 → ℤ => ‖Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
      (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
        Real.Angle.sin (freqAngle k x) • u (trigSin k))‖ := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_heatTerm_le t u k x)
    (hu.summable_heatWeight_mul_norm_add ht)

/-- In a complete target, the exact frozen heat-flow series is summable at positive time. -/
theorem IsDistribution.summable_heatFlow_term [CompleteSpace E] {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) (x : Torus2) :
    Summable fun k : Fin 2 → ℤ => Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
      (Real.Angle.cos (freqAngle k x) • u (trigCos k) +
        Real.Angle.sin (freqAngle k x) • u (trigSin k)) :=
  (hu.summable_norm_heatFlow_term ht x).of_norm

/-- Increasing the number of derivatives can only increase the finite-order test bound. -/
theorem cNorm_mono {m n : ℕ} (hmn : m ≤ n) (φ : Torus2 → ℝ) : cNorm m φ ≤ cNorm n φ := by
  unfold cNorm
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hmn))
    (fun _ _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)

theorem IsDistribution.add {u v : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v) :
    IsDistribution (u + v) := by
  obtain ⟨k, C, hC⟩ := hu
  obtain ⟨l, D, hD⟩ := hv
  refine ⟨max k l, max C 0 + max D 0, fun φ => ?_⟩
  rw [LinearMap.add_apply, add_mul]
  have hu' : ‖u φ‖ ≤ max C 0 * cNorm (max k l) φ :=
    (hC φ).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (cNorm_mono (le_max_left _ _) φ) (le_max_right _ _)))
  have hv' : ‖v φ‖ ≤ max D 0 * cNorm (max k l) φ :=
    (hD φ).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (cNorm_mono (le_max_right _ _) φ) (le_max_right _ _)))
  exact (norm_add_le _ _).trans (add_le_add hu' hv')

theorem IsDistribution.neg {u : TestDual E} (hu : IsDistribution u) : IsDistribution (-u) := by
  obtain ⟨k, C, hC⟩ := hu
  exact ⟨k, C, fun φ => by simpa only [LinearMap.neg_apply, norm_neg] using hC φ⟩

theorem IsDistribution.sub {u v : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v) :
    IsDistribution (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- The frozen heat flow is additive on finite-order distributions at positive time. -/
theorem heatFlow_add_of_isDistribution [CompleteSpace E] {u v : TestDual E}
    (hu : IsDistribution u) (hv : IsDistribution v) {t : ℝ} (ht : 0 < t) (x : Torus2) :
    heatFlow t (u + v) x = heatFlow t u x + heatFlow t v x := by
  unfold heatFlow
  rw [← smul_add, ← (hu.summable_heatFlow_term ht x).tsum_add (hv.summable_heatFlow_term ht x)]
  congr 1
  apply tsum_congr
  intro k
  simp only [LinearMap.add_apply, smul_add]
  abel

/-- Every positive-time term is bounded by the negative Hölder norm. -/
theorem le_negHolderNorm_of_isDistribution {α : ℝ} (hα : α < 0) {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : Torus2) :
    ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ ≤ negHolderNorm α u := by
  rw [negHolderNorm, ite_eq_left ⟨hα, hu⟩]
  exact le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup (fun y : Torus2 => ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u y‖ₑ) x))

/-- Triangle inequality for the frozen negative norm on finite-order distributions. -/
theorem negHolderNorm_add_le_of_isDistribution [CompleteSpace E] {α : ℝ} (hα : α < 0)
    {u v : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v) :
    negHolderNorm α (u + v) ≤ negHolderNorm α u + negHolderNorm α v := by
  rw [negHolderNorm, ite_eq_left ⟨hα, hu.add hv⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  rw [heatFlow_add_of_isDistribution hu hv ht.1]
  calc
    _ ≤ ENNReal.ofReal (t ^ (-α / 2)) * (‖heatFlow t u x‖ₑ + ‖heatFlow t v x‖ₑ) :=
      mul_le_mul' le_rfl (enorm_add_le _ _)
    _ = ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ +
        ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t v x‖ₑ := mul_add _ _ _
    _ ≤ _ := add_le_add
      (le_negHolderNorm_of_isDistribution hα hu ht x)
      (le_negHolderNorm_of_isDistribution hα hv ht x)

/-- Negation commutes with the frozen Fourier heat flow. -/
theorem heatFlow_neg (u : TestDual E) (t : ℝ) (x : Torus2) :
    heatFlow t (-u) x = -heatFlow t u x := by
  simp only [heatFlow, LinearMap.neg_apply, smul_neg, ← neg_add, tsum_neg]

theorem negHolderNorm_neg (α : ℝ) (u : TestDual E) :
    negHolderNorm α (-u) = negHolderNorm α u := by
  have hd : IsDistribution (-u) ↔ IsDistribution u :=
    ⟨fun h => by simpa only [neg_neg] using h.neg, IsDistribution.neg⟩
  unfold negHolderNorm
  rw [hd]
  split
  · simp only [heatFlow_neg, enorm_neg]
  · rfl

/-- Zero negative norm forces all positive-time heat evaluations in the defining range
to vanish. -/
theorem heatFlow_eq_zero_of_negHolderNorm_eq_zero {α : ℝ} (hα : α < 0) {u : TestDual E}
    (hu : IsDistribution u) (hzero : negHolderNorm α u = 0)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : Torus2) : heatFlow t u x = 0 := by
  have hbound := le_negHolderNorm_of_isDistribution hα hu ht x
  rw [hzero] at hbound
  have hw : ENNReal.ofReal (t ^ (-α / 2)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht.1 _))
  have he : ‖heatFlow t u x‖ₑ = 0 :=
    (mul_eq_zero.mp (le_antisymm hbound bot_le)).resolve_left hw
  rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at he
  exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))


/-! ### Real Fourier orthogonality on the period-2π torus -/

private theorem integral_fourier_twoPi (n : ℤ) :
    (∫ y : AddCircle (2 * Real.pi), fourier n y) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hcoeff := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) n) 0
  change (∫ y : AddCircle (2 * Real.pi), fourier (-0) y * fourier n y
    ∂AddCircle.haarAddCircle) = (Pi.single n (1 : ℂ) : ℤ → ℂ) 0 at hcoeff
  simp only [neg_zero, fourier_zero, one_mul] at hcoeff
  calc
    _ = (2 * Real.pi) • ∫ y : AddCircle (2 * Real.pi), fourier n y
        ∂AddCircle.haarAddCircle := by
      rw [AddCircle.integral_haarAddCircle, smul_smul,
        mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]
    _ = _ := by
      rw [hcoeff]
      by_cases h : n = 0
      · subst h
        simp [Algebra.smul_def]
      · simp [h, Ne.symm h]

private theorem fourier_mul_fourier_eq_toCircle_freqAngle (k : Fin 2 → ℤ) (x : Torus2) :
    fourier (k 0) (x 0) * fourier (k 1) (x 1) = (Real.Angle.toCircle (freqAngle k x) : ℂ) := by
  have h (y : AddCircle (2 * Real.pi)) : AddCircle.toCircle y = Real.Angle.toCircle y := by
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      change AddCircle.toCircle (y : AddCircle (2 * Real.pi)) =
        Real.Angle.toCircle (y : Real.Angle)
      rw [AddCircle.toCircle_apply_mk, Real.Angle.toCircle_coe,
        div_self (by positivity : 2 * Real.pi ≠ 0), one_mul]
  let θ : AddCircle (2 * Real.pi) := k 0 • x 0 + k 1 • x 1
  have hθ : freqAngle k x = θ := rfl
  rw [hθ, ← h θ]
  dsimp only [θ]
  rw [AddCircle.toCircle_add, Circle.coe_mul, fourier_apply, fourier_apply]

/-- Complex Fourier orthogonality against the constant: `∫_{𝕋²} e^{i k·x} dx = (2π)² 1{k=0}`
for the product Haar (Lebesgue) volume of the frozen `Torus2`. -/
private theorem integral_toCircle_freqAngle (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (Real.Angle.toCircle (freqAngle k x) : ℂ)) =
      if k = 0 then (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0 := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let g : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ :=
    fun z => fourier (k 0) z.1 * fourier (k 1) z.2
  have hcomp : (fun x : Torus2 => (Real.Angle.toCircle (freqAngle k x) : ℂ)) = g ∘ e := by
    funext x
    exact (fourier_mul_fourier_eq_toCircle_freqAngle k x).symm
  rw [hcomp]
  change (∫ x : Torus2, g (e x)) = _
  rw [he.integral_comp' g]
  change (∫ z, fourier (k 0) z.1 * fourier (k 1) z.2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul (fun y => fourier (k 0) y) (fun y => fourier (k 1) y),
    integral_fourier_twoPi, integral_fourier_twoPi]
  have hk : k = 0 ↔ k 0 = 0 ∧ k 1 = 0 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;> simp [h0, h1]
  by_cases h0 : k 0 = 0 <;> by_cases h1 : k 1 = 0 <;> simp [hk, h0, h1, sq]

private theorem integrable_toCircle_freqAngle (k : Fin 2 → ℤ) :
    Integrable (fun x : Torus2 => (Real.Angle.toCircle (freqAngle k x) : ℂ)) := by
  have hc : Continuous (fun x : Torus2 => (Real.Angle.toCircle (freqAngle k x) : ℂ)) := by
    have hfun : (fun x : Torus2 => (Real.Angle.toCircle (freqAngle k x) : ℂ)) =
        fun x => fourier (k 0) (x 0) * fourier (k 1) (x 1) := by
      funext x
      exact (fourier_mul_fourier_eq_toCircle_freqAngle k x).symm
    rw [hfun]
    exact Continuous.mul ((fourier (k 0)).continuous.comp (continuous_apply 0))
      ((fourier (k 1)).continuous.comp (continuous_apply 1))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `∫_{𝕋²} cos(k·x) dx = (2π)² 1{k=0}`. -/
theorem integral_cos_freqAngle (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (freqAngle k x).cos) = if k = 0 then (2 * Real.pi) ^ 2 else 0 := by
  calc
    _ = ∫ x : Torus2, Complex.re (Real.Angle.toCircle (freqAngle k x) : ℂ) := by
      simp only [Real.Angle.coe_toCircle, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    _ = Complex.re (∫ x : Torus2, (Real.Angle.toCircle (freqAngle k x) : ℂ)) :=
      Complex.reCLM.integral_comp_comm (integrable_toCircle_freqAngle k)
    _ = _ := by
      rw [integral_toCircle_freqAngle]
      split_ifs <;> simp [pow_two, Complex.mul_re]

/-- `∫_{𝕋²} sin(k·x) dx = 0` for every `k`, including `k = 0`. -/
theorem integral_sin_freqAngle (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (freqAngle k x).sin) = 0 := by
  calc
    _ = ∫ x : Torus2, Complex.im (Real.Angle.toCircle (freqAngle k x) : ℂ) := by
      simp only [Real.Angle.coe_toCircle, Complex.add_im, Complex.ofReal_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_add]
    _ = Complex.im (∫ x : Torus2, (Real.Angle.toCircle (freqAngle k x) : ℂ)) :=
      Complex.imCLM.integral_comp_comm (integrable_toCircle_freqAngle k)
    _ = _ := by
      rw [integral_toCircle_freqAngle]
      split_ifs <;> simp [pow_two, Complex.mul_im, Complex.mul_re]

private theorem freqAngle_add_freq (k l : Fin 2 → ℤ) (x : Torus2) :
    freqAngle (k + l) x = freqAngle k x + freqAngle l x := by
  simp only [freqAngle, Pi.add_apply, add_zsmul]
  abel

private theorem freqAngle_sub_freq (k l : Fin 2 → ℤ) (x : Torus2) :
    freqAngle (k - l) x = freqAngle k x - freqAngle l x := by
  simp only [freqAngle, Pi.sub_apply, sub_zsmul]
  abel

private theorem angle_cos_mul_cos (θ φ : Real.Angle) :
    θ.cos * φ.cos = ((θ + φ).cos + (θ - φ).cos) / 2 :=
  Real.Angle.induction_on θ fun a => Real.Angle.induction_on φ fun b => by
    simp only [← Real.Angle.coe_add, ← Real.Angle.coe_sub, Real.Angle.cos_coe,
      Real.cos_add, Real.cos_sub]
    ring

private theorem angle_sin_mul_sin (θ φ : Real.Angle) :
    θ.sin * φ.sin = ((θ - φ).cos - (θ + φ).cos) / 2 :=
  Real.Angle.induction_on θ fun a => Real.Angle.induction_on φ fun b => by
    simp only [← Real.Angle.coe_add, ← Real.Angle.coe_sub, Real.Angle.cos_coe,
      Real.Angle.sin_coe, Real.cos_add, Real.cos_sub]
    ring

private theorem angle_sin_mul_cos (θ φ : Real.Angle) :
    θ.sin * φ.cos = ((θ + φ).sin + (θ - φ).sin) / 2 :=
  Real.Angle.induction_on θ fun a => Real.Angle.induction_on φ fun b => by
    simp only [← Real.Angle.coe_add, ← Real.Angle.coe_sub, Real.Angle.cos_coe,
      Real.Angle.sin_coe, Real.sin_add, Real.sin_sub]
    ring

private theorem integrable_cos_freqAngle (k : Fin 2 → ℤ) :
    Integrable (fun x : Torus2 => (freqAngle k x).cos) :=
  (continuous_testFunction (trigCos k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integrable_sin_freqAngle (k : Fin 2 → ℤ) :
    Integrable (fun x : Torus2 => (freqAngle k x).sin) :=
  (continuous_testFunction (trigSin k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem freq_add_eq_zero_iff (k l : Fin 2 → ℤ) : k + l = 0 ↔ k = -l :=
  eq_neg_iff_add_eq_zero.symm

/-- `∫ cos(k·x) cos(l·x) = (2π)²/2 · (1{k=l} + 1{k=-l})`. -/
theorem integral_cos_freqAngle_mul_cos_freqAngle (k l : Fin 2 → ℤ) :
    (∫ x : Torus2, (freqAngle k x).cos * (freqAngle l x).cos) =
      (2 * Real.pi) ^ 2 / 2 * ((if k = l then 1 else 0) + (if k = -l then 1 else 0)) := by
  simp_rw [angle_cos_mul_cos, ← freqAngle_add_freq, ← freqAngle_sub_freq]
  rw [integral_div, integral_add (integrable_cos_freqAngle (k + l))
    (integrable_cos_freqAngle (k - l)), integral_cos_freqAngle, integral_cos_freqAngle]
  simp only [freq_add_eq_zero_iff, sub_eq_zero]
  split_ifs <;> ring

/-- `∫ sin(k·x) sin(l·x) = (2π)²/2 · (1{k=l} − 1{k=-l})`. -/
theorem integral_sin_freqAngle_mul_sin_freqAngle (k l : Fin 2 → ℤ) :
    (∫ x : Torus2, (freqAngle k x).sin * (freqAngle l x).sin) =
      (2 * Real.pi) ^ 2 / 2 * ((if k = l then 1 else 0) - (if k = -l then 1 else 0)) := by
  simp_rw [angle_sin_mul_sin, ← freqAngle_add_freq, ← freqAngle_sub_freq]
  rw [integral_div, integral_sub (integrable_cos_freqAngle (k - l))
    (integrable_cos_freqAngle (k + l)), integral_cos_freqAngle, integral_cos_freqAngle]
  simp only [freq_add_eq_zero_iff, sub_eq_zero]
  split_ifs <;> ring

/-- `∫ sin(k·x) cos(l·x) = 0`. -/
theorem integral_sin_freqAngle_mul_cos_freqAngle (k l : Fin 2 → ℤ) :
    (∫ x : Torus2, (freqAngle k x).sin * (freqAngle l x).cos) = 0 := by
  simp_rw [angle_sin_mul_cos, ← freqAngle_add_freq, ← freqAngle_sub_freq]
  rw [integral_div, integral_add (integrable_sin_freqAngle (k + l))
    (integrable_sin_freqAngle (k - l)), integral_sin_freqAngle, integral_sin_freqAngle]
  norm_num

/-! ### Recovering the real Fourier coefficients from the heat flow -/

/-- Integrating the heat-flow series against a bounded continuous weight, term by term. -/
private theorem hasSum_integral_smul_heatTerm [CompleteSpace E] {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) {φ : Torus2 → ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) {g : (Fin 2 → ℤ) → E}
    (hg : ∀ k, ∫ x, φ x • heatTerm t u k x = g k) :
    HasSum g (∫ x, φ x • ∑' k, heatTerm t u k x) := by
  have hFi (k : Fin 2 → ℤ) : Integrable fun x => φ x • heatTerm t u k x :=
    integrable_of_continuous_torus (hφ.smul (continuous_heatTerm t u k))
  have hFb (k : Fin 2 → ℤ) (x : Torus2) : ‖φ x • heatTerm t u k x‖ ≤
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (‖u (trigCos k)‖ + ‖u (trigSin k)‖) := by
    rw [norm_smul]
    exact (mul_le_mul (hφ1 x) (norm_heatTerm_le t u k x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hFs : Summable fun k => ∫ x, ‖φ x • heatTerm t u k x‖ := by
    refine .of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      ((hu.summable_heatWeight_mul_norm_add ht).mul_left ((volume : Measure Torus2).real univ))
    calc _ ≤ ∫ _ : Torus2, Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) *
          (‖u (trigCos k)‖ + ‖u (trigSin k)‖) :=
          integral_mono (hFi k).norm (integrable_const _) (hFb k)
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hsumm : Summable fun k => ∫ x, φ x • heatTerm t u k x :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _) hFs)
  have heq : ∑' k, ∫ x, φ x • heatTerm t u k x = ∫ x, φ x • ∑' k, heatTerm t u k x := by
    rw [integral_tsum_of_summable_integral_norm hFi hFs]
    congr 1
    funext x
    exact ((hu.summable_heatFlow_term ht x).hasSum.const_smul (φ x)).tsum_eq
  obtain rfl : g = fun k => ∫ x, φ x • heatTerm t u k x := funext fun k => (hg k).symm
  rw [← heq]
  exact hsumm.hasSum

private theorem integral_smul_heatFlow_eq [CompleteSpace E] (t : ℝ) (u : TestDual E)
    (φ : Torus2 → ℝ) :
    ∫ x, φ x • heatFlow t u x = (2 * Real.pi)⁻¹ ^ 2 • ∫ x, φ x • ∑' k, heatTerm t u k x := by
  rw [← integral_smul]
  congr 1
  funext x
  exact smul_comm (φ x) ((2 * Real.pi)⁻¹ ^ 2) _

/-! Parity of the frozen modes and weights. -/

private theorem freqAngle_neg (k : Fin 2 → ℤ) (x : Torus2) :
    freqAngle (-k) x = -freqAngle k x := by
  simp only [freqAngle, Pi.neg_apply, neg_zsmul]
  abel

theorem trigCos_neg (k : Fin 2 → ℤ) : trigCos (-k) = trigCos k :=
  Subtype.ext <| funext fun x => by
    change Real.Angle.cos (freqAngle (-k) x) = Real.Angle.cos (freqAngle k x)
    rw [freqAngle_neg, Real.Angle.cos_neg]

theorem trigSin_neg (k : Fin 2 → ℤ) : trigSin (-k) = -trigSin k :=
  Subtype.ext <| funext fun x => by
    simp only [Submodule.coe_neg, Pi.neg_apply]
    change Real.Angle.sin (freqAngle (-k) x) = -Real.Angle.sin (freqAngle k x)
    rw [freqAngle_neg, Real.Angle.sin_neg]

private theorem heatWeight_neg (t : ℝ) (k : Fin 2 → ℤ) :
    Real.exp (-t * (((-k) 0 : ℝ) ^ 2 + ((-k) 1 : ℝ) ^ 2)) =
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
  simp only [Pi.neg_apply, Int.cast_neg, neg_sq]

private theorem two_pi_inv_sq_smul_half_smul_add (v : E) :
    (2 * Real.pi)⁻¹ ^ 2 • (((2 * Real.pi) ^ 2 / 2) • (v + v)) = v := by
  have hM : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [← two_smul ℝ v, smul_smul ((2 * Real.pi) ^ 2 / 2) (2 : ℝ) v, smul_smul, inv_pow,
    div_mul_cancel₀ _ two_ne_zero, inv_mul_cancel₀ hM, one_smul]

/-! Termwise integrals. -/

private theorem integral_cos_smul_heatTerm [CompleteSpace E] (t : ℝ) (u : TestDual E)
    (l k : Fin 2 → ℤ) :
    ∫ x, Real.Angle.cos (freqAngle l x) • heatTerm t u k x =
      ((2 * Real.pi) ^ 2 / 2) •
        ((if k = l then Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) • u (trigCos l)
            else 0) +
          (if k = -l then Real.exp (-t * (((-l) 0 : ℝ) ^ 2 + ((-l) 1 : ℝ) ^ 2)) •
            u (trigCos (-l)) else 0)) := by
  have hcl : Continuous fun x => Real.Angle.cos (freqAngle l x) :=
    continuous_testFunction (trigCos l)
  have hck : Continuous fun x => Real.Angle.cos (freqAngle k x) :=
    continuous_testFunction (trigCos k)
  have hsk : Continuous fun x => Real.Angle.sin (freqAngle k x) :=
    continuous_testFunction (trigSin k)
  have hpt : (fun x => Real.Angle.cos (freqAngle l x) • heatTerm t u k x) = fun x =>
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
        ((Real.Angle.cos (freqAngle k x) * Real.Angle.cos (freqAngle l x)) • u (trigCos k) +
          (Real.Angle.sin (freqAngle k x) * Real.Angle.cos (freqAngle l x)) •
            u (trigSin k)) := by
    funext x
    rw [heatTerm, smul_comm (Real.Angle.cos (freqAngle l x)), smul_add, smul_smul, smul_smul,
      mul_comm (Real.Angle.cos (freqAngle l x)) (Real.Angle.cos (freqAngle k x)),
      mul_comm (Real.Angle.cos (freqAngle l x)) (Real.Angle.sin (freqAngle k x))]
  have hcc : Integrable fun x => ((freqAngle k x).cos * (freqAngle l x).cos) • u (trigCos k) :=
    (integrable_of_continuous_torus (hck.mul hcl)).smul_const _
  have hsc : Integrable fun x => ((freqAngle k x).sin * (freqAngle l x).cos) • u (trigSin k) :=
    (integrable_of_continuous_torus (hsk.mul hcl)).smul_const _
  rw [hpt, integral_smul, integral_add hcc hsc,
    integral_smul_const, integral_smul_const, integral_cos_freqAngle_mul_cos_freqAngle k l,
    integral_sin_freqAngle_mul_cos_freqAngle k l, zero_smul, add_zero,
    smul_comm (Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))), mul_smul, add_smul]
  congr 2
  · split_ifs with h
    · subst h; exact one_smul ℝ _
    · exact zero_smul ℝ _
  · split_ifs with h
    · subst h; exact one_smul ℝ _
    · exact zero_smul ℝ _

private theorem integral_sin_smul_heatTerm [CompleteSpace E] (t : ℝ) (u : TestDual E)
    (l k : Fin 2 → ℤ) :
    ∫ x, Real.Angle.sin (freqAngle l x) • heatTerm t u k x =
      ((2 * Real.pi) ^ 2 / 2) •
        ((if k = l then Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) • u (trigSin l)
            else 0) -
          (if k = -l then Real.exp (-t * (((-l) 0 : ℝ) ^ 2 + ((-l) 1 : ℝ) ^ 2)) •
            u (trigSin (-l)) else 0)) := by
  have hsl : Continuous fun x => Real.Angle.sin (freqAngle l x) :=
    continuous_testFunction (trigSin l)
  have hck : Continuous fun x => Real.Angle.cos (freqAngle k x) :=
    continuous_testFunction (trigCos k)
  have hsk : Continuous fun x => Real.Angle.sin (freqAngle k x) :=
    continuous_testFunction (trigSin k)
  have hpt : (fun x => Real.Angle.sin (freqAngle l x) • heatTerm t u k x) = fun x =>
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
        ((Real.Angle.sin (freqAngle l x) * Real.Angle.cos (freqAngle k x)) • u (trigCos k) +
          (Real.Angle.sin (freqAngle k x) * Real.Angle.sin (freqAngle l x)) •
            u (trigSin k)) := by
    funext x
    rw [heatTerm, smul_comm (Real.Angle.sin (freqAngle l x)), smul_add, smul_smul, smul_smul,
      mul_comm (Real.Angle.sin (freqAngle l x)) (Real.Angle.sin (freqAngle k x))]
  have hsc : Integrable fun x => ((freqAngle l x).sin * (freqAngle k x).cos) • u (trigCos k) :=
    (integrable_of_continuous_torus (hsl.mul hck)).smul_const _
  have hss : Integrable fun x => ((freqAngle k x).sin * (freqAngle l x).sin) • u (trigSin k) :=
    (integrable_of_continuous_torus (hsk.mul hsl)).smul_const _
  rw [hpt, integral_smul, integral_add hsc hss,
    integral_smul_const, integral_smul_const, integral_sin_freqAngle_mul_cos_freqAngle l k,
    integral_sin_freqAngle_mul_sin_freqAngle k l, zero_smul, zero_add,
    smul_comm (Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))), mul_smul, sub_smul]
  congr 2
  · split_ifs with h
    · subst h; exact one_smul ℝ _
    · exact zero_smul ℝ _
  · split_ifs with h
    · subst h; exact one_smul ℝ _
    · exact zero_smul ℝ _

/-! The coefficient formulas. -/

/-- The cosine Fourier coefficient of a distribution is recovered from its positive-time
heat flow: `∫ cos(l·x) (e^{tΔ}u)(x) dx = e^{-t|l|²} u(cos(l·))`. -/
theorem IsDistribution.integral_cos_smul_heatFlow [CompleteSpace E] {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) (l : Fin 2 → ℤ) :
    ∫ x, Real.Angle.cos (freqAngle l x) • heatFlow t u x =
      Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) • u (trigCos l) := by
  have hcl : Continuous fun x => Real.Angle.cos (freqAngle l x) :=
    continuous_testFunction (trigCos l)
  have hS := hasSum_integral_smul_heatTerm hu ht hcl
    (fun x => by rw [Real.norm_eq_abs]; exact angle_abs_cos_le_one _)
    (integral_cos_smul_heatTerm t u l)
  have hsum := ((hasSum_ite_eq l (Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) •
      u (trigCos l))).add (hasSum_ite_eq (-l) (Real.exp (-t * (((-l) 0 : ℝ) ^ 2 +
        ((-l) 1 : ℝ) ^ 2)) • u (trigCos (-l))))).const_smul ((2 * Real.pi) ^ 2 / 2)
  rw [integral_smul_heatFlow_eq, hS.unique hsum, heatWeight_neg, trigCos_neg]
  exact two_pi_inv_sq_smul_half_smul_add _

/-- The sine Fourier coefficient of a distribution is recovered from its positive-time
heat flow: `∫ sin(l·x) (e^{tΔ}u)(x) dx = e^{-t|l|²} u(sin(l·))`. -/
theorem IsDistribution.integral_sin_smul_heatFlow [CompleteSpace E] {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) (l : Fin 2 → ℤ) :
    ∫ x, Real.Angle.sin (freqAngle l x) • heatFlow t u x =
      Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) • u (trigSin l) := by
  have hsl : Continuous fun x => Real.Angle.sin (freqAngle l x) :=
    continuous_testFunction (trigSin l)
  have hS := hasSum_integral_smul_heatTerm hu ht hsl
    (fun x => by rw [Real.norm_eq_abs]; exact angle_abs_sin_le_one _)
    (integral_sin_smul_heatTerm t u l)
  have hsum := ((hasSum_ite_eq l (Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) •
      u (trigSin l))).sub (hasSum_ite_eq (-l) (Real.exp (-t * (((-l) 0 : ℝ) ^ 2 +
        ((-l) 1 : ℝ) ^ 2)) • u (trigSin (-l))))).const_smul ((2 * Real.pi) ^ 2 / 2)
  rw [integral_smul_heatFlow_eq, hS.unique hsum, heatWeight_neg, trigSin_neg, map_neg,
    smul_neg, sub_neg_eq_add]
  exact two_pi_inv_sq_smul_half_smul_add _

/-- Frequency zero: the heat flow preserves the mass `u(1)`. -/
theorem IsDistribution.integral_heatFlow [CompleteSpace E] {u : TestDual E}
    (hu : IsDistribution u) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatFlow t u x = u (trigCos 0) := by
  have hzero (x : Torus2) : (freqAngle (0 : Fin 2 → ℤ) x).cos = 1 := by
    have hz : freqAngle (0 : Fin 2 → ℤ) x = (0 : Real.Angle) := by
      simp [freqAngle]
      rfl
    rw [hz, Real.Angle.cos_zero]
  simpa [hzero] using hu.integral_cos_smul_heatFlow ht 0

/-- If the heat flow of a distribution vanishes at one positive time, every real Fourier
coefficient vanishes. -/
theorem IsDistribution.trig_coeff_eq_zero_of_heatFlow_eq_zero [CompleteSpace E]
    {u : TestDual E} (hu : IsDistribution u) {t : ℝ} (ht : 0 < t)
    (h0 : ∀ x, heatFlow t u x = 0) (l : Fin 2 → ℤ) :
    u (trigCos l) = 0 ∧ u (trigSin l) = 0 := by
  have hw : Real.exp (-t * ((l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hc := hu.integral_cos_smul_heatFlow ht l
  have hs := hu.integral_sin_smul_heatFlow ht l
  simp only [h0, smul_zero, integral_zero] at hc hs
  exact ⟨(smul_eq_zero.1 hc.symm).resolve_left hw, (smul_eq_zero.1 hs.symm).resolve_left hw⟩

/-- A distribution of zero negative Hölder norm has zero pairing with every real Fourier mode. -/
theorem IsDistribution.trig_coeff_eq_zero_of_negHolderNorm_eq_zero [CompleteSpace E]
    {u : TestDual E} (hu : IsDistribution u) {α : ℝ} (hα : α < 0)
    (hzero : negHolderNorm α u = 0) (l : Fin 2 → ℤ) :
    u (trigCos l) = 0 ∧ u (trigSin l) = 0 :=
  hu.trig_coeff_eq_zero_of_heatFlow_eq_zero (t := 1) zero_lt_one
    (heatFlow_eq_zero_of_negHolderNorm_eq_zero hα hu hzero ⟨zero_lt_one, le_rfl⟩) l

end YangMillsGlobal

end
