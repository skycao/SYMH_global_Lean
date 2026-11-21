module

public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Represented distributions on the two-torus: order-zero bounds, uniqueness, heat bounds

Internal proof support for the rough gauge actions (issue #99, source L1066–1075,
L15678–15682). Nothing here is a provider of a frozen anchor.

* `integralTestDual f hf`: the element of the frozen `TestDual E` given by Bochner
  integration against an integrable `f`, with `IsRepresentedBy` and the order-zero
  `IsDistribution` bound `‖u φ‖ ≤ (∫ ‖f‖) · cNorm 0 φ`.
* Uniqueness of continuous representatives (`IsRepresentedBy.eq_of_continuous`), via a
  smooth bump on the torus.
* The heat bound `‖heatFlow t u x‖ ≤ ‖f‖` and `negHolderNorm α u ≤ ‖f‖_∞` for `α < 0`,
  plus convergence in `negHolderNorm` under uniform convergence of representatives.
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

end YangMillsGlobal

end
